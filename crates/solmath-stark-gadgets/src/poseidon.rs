//! Poseidon2-24 over M31: the permutation, the sponge hash and the
//! two-to-one compression of `solmath_fields::poseidon2`, built on the
//! [`Poseidon2Unit`].
//!
//! The constructions are those of solmath-fields 0.1.0:
//!
//! * `compress(domain, l, r) = permute(l || r || 0 || 0 || 0 || domain)[0..10]`;
//! * `hash(domain, m)`: the state starts as zero with lane 14 = `domain` and
//!   lane 15 = `len(m)`; each chunk of 14 elements is added into lanes 0..13
//!   and the state permuted (a final partial chunk adds only its elements;
//!   the empty input permutes once); the digest is lanes 0..9.
//!
//! Callers choose a distinct nonzero domain for each hashing role, as the
//! crate's documentation asks.

use crate::unit::Poseidon2Unit;
use crate::val::fadd;
use crate::wire::{Digest, Wire};
use solmath_stark_circuit::Circuit;

/// Sponge rate (elements absorbed per permutation).
pub const RATE: usize = 14;
/// Digest length.
pub const DIGEST: usize = 10;

/// `permute(inputs)`: one block of the unit.
///
/// Rows: one sixteen-row block. Columns: none beyond the unit's 27. Degree:
/// that of `POS2` (the unit's). Constraints: each constant input is one merged
/// constraint `lane = k` on the input row; each cell input is a copy link;
/// a free input is stored in the input row.
///
/// Soundness: `POS2` forces local row 11 to be the permutation of local row
/// 0 (AIR-FORMAT.md section 4.7), and the slots force local row 0 to hold
/// the inputs; the outputs are the cells of local row 11.
#[track_caller]
pub fn poseidon2_permute(c: &mut Circuit, u: &Poseidon2Unit, inputs: &[Wire; 24]) -> [Wire; 24] {
    let b = u.alloc_block();
    // Place inputs carried from the previous block's output first so they claim
    // their carry lanes before any linked inputs stage into the same prelude.
    let mut deferred = Vec::new();
    for (j, w) in inputs.iter().enumerate() {
        let is_prev_out = b > 0
            && w.cell_ref()
                .is_some_and(|cell| cell.row == 16 * (b - 1) + 11 && u.is_state_col(cell.col));
        if is_prev_out {
            u.place(c, j, 16 * b, w);
        } else {
            deferred.push((j, w));
        }
    }
    for (j, w) in deferred {
        u.place(c, j, 16 * b, w);
    }
    std::array::from_fn(|j| u.out(b, j))
}

/// `compress(domain, left, right)` of solmath-fields.
///
/// Rows: one block. Columns: none beyond the unit's. Constraints: lanes 20 to
/// 22 = 0 and lane 23 = `domain` on the input row (merged with every other
/// block that has the same constants), plus one slot per input as in
/// [`poseidon2_permute`].
///
/// Soundness: the input row is forced to `left || right || 0 0 0 || domain`,
/// `POS2` forces the output row to its permutation, and the digest is the
/// output row's lanes 0 to 9, which is the definition.
#[track_caller]
pub fn compress(c: &mut Circuit, u: &Poseidon2Unit, domain: u32, left: &Digest, right: &Digest) -> Digest {
    assert!(domain != 0, "compress: the domain must be nonzero");
    let zero = Wire::constant(0);
    let input: [Wire; 24] = std::array::from_fn(|j| match j {
        0..=9 => left[j].clone(),
        10..=19 => right[j - 10].clone(),
        20..=22 => zero.clone(),
        _ => Wire::constant(domain),
    });
    let out = poseidon2_permute(c, u, &input);
    std::array::from_fn(|j| out[j].clone())
}

/// `hash(domain, inputs)` of solmath-fields.
///
/// Calls [`hash_state`] and returns lanes 0 to 9 of the final state.
/// Rows: `max(1, ceil(n / 14))` blocks for `n` inputs. Columns: none beyond the
/// unit's. Degree: 1 for the absorption and carry relations (2 with the
/// row-set selector).
#[track_caller]
pub fn hash(c: &mut Circuit, u: &Poseidon2Unit, domain: u32, inputs: &[Wire]) -> Digest {
    let st = hash_state(c, u, domain, inputs);
    std::array::from_fn(|j| st[j].clone())
}

/// Full 24-lane final state of the solmath-fields sponge `hash(domain, inputs)`.
///
/// Rows: `max(1, ceil(n / 14))` blocks for `n` inputs. Columns: none beyond the
/// unit's. On the first block's input row: lanes `0..14` hold the first chunk
/// (stored, linked, or constants, padded with constants 0), lane 14 = `domain`,
/// lane 15 = `n`, lanes 16 to 23 = 0 (merged constants). For each later block
/// `k`, on local rows 11 to 15 of block `k - 1` (whose output is `o`, local row
/// 11) and the input row `i` of block `k`:
///
/// * a constant element `kv` adds the merged constraint `"absorb lane j + kv"`:
///   `s_j = o_j + kv` on local row 11, then holds `s_j` on local rows 12 to 15;
/// * a private element without a cell is absorbed directly on local row 12
///   (`s_j = o_j + m_j` as a free cell, then held to local row 15);
/// * a cell element (or a private element already stored elsewhere in the unit)
///   is linked into an auxiliary cell `a` on local row `11 + step` (`step < 5`,
///   at most three per row, up to all 14 rate lanes per chunk) with `"absorb
///   lane j from aux ..."`: `lane.next = lane + a`, holding `lane` unchanged on
///   the other local rows 11 to 15;
/// * lanes 14 to 23 are carried from `o` (`"carry lane j"`), and every input
///   lane not absorbed on the prelude row is passed from the prelude row
///   (`"pass lane j to j"`).
///
/// Degree: 1 for the relations (2 with the row-set selector).
///
/// Soundness: by induction on blocks, the input row of block `k` equals the
/// sponge state before permutation `k`. For `k = 0` the constants and slots
/// give `chunk_0 || domain || n || 0`. For `k > 0`, the carries, holds and
/// absorption relations make the input row equal to `o` in lanes 14 to 23 and
/// `o_j + m_j` in each lane `j < 14`, where `m_j` is the constant, the linked
/// cell, or (for a fresh private element) the value the prover chose, which is
/// the solmath-fields update `st[lane] += input[at]`. `POS2` forces each output
/// row to the permutation of its input row. A fresh private element of a later
/// chunk is not available as a cell afterwards; using it again panics at build
/// time.
#[track_caller]
pub fn hash_state(c: &mut Circuit, u: &Poseidon2Unit, domain: u32, inputs: &[Wire]) -> [Wire; 24] {
    assert!(domain != 0, "hash: the domain must be nonzero");
    let n = inputs.len();
    let nb = n.div_ceil(RATE).max(1);
    let zero = Wire::constant(0);
    let mut prev = usize::MAX;
    for k in 0..nb {
        let chunk: Vec<Wire> = (0..RATE).map(|j| inputs.get(RATE * k + j).cloned().unwrap_or_else(|| zero.clone())).collect();
        if k == 0 {
            let b = u.alloc_block();
            for (j, w) in chunk.iter().enumerate() {
                u.place(c, j, 16 * b, w);
            }
            u.place(c, 14, 16 * b, &Wire::constant(domain));
            u.place(c, 15, 16 * b, &Wire::constant(n as u32));
            for j in 16..24 {
                u.place(c, j, 16 * b, &zero);
            }
            prev = b;
            continue;
        }
        let r11 = 16 * prev + 11;
        let mut aux_used = 0usize;
        let mut step4_aux: [Option<usize>; RATE] = [None; RATE];
        for (j, w) in chunk.iter().enumerate() {
            let cj = u.col(j);
            if let Some(kv) = w.const_value() {
                u.set_calc(j, r11 + 1, move |get, _| fadd(get(j, r11), kv));
                u.constrain_on(&format!("absorb lane {j} + {kv}"), || cj.next().eq(cj.cur() + kv), r11);
                for r in 13..16 {
                    u.set_alias(j, 16 * prev + r, j, r11 + 1);
                }
                for r in 12..15 {
                    u.constrain_on(&format!("hold lane {j}"), || cj.next().eq(cj.cur()), 16 * prev + r);
                }
            } else if u.has_cell(w) {
                let step = aux_used / 3;
                let al = 24 + aux_used % 3;
                let ar = r11 + step;
                aux_used += 1;
                u.place(c, al, ar, w);
                if step == 4 {
                    u.carry(prev, j);
                    step4_aux[j] = Some(al);
                } else {
                    let ca = u.col(al);
                    for r in 12..=(11 + step) {
                        u.set_alias(j, 16 * prev + r, j, r11);
                    }
                    for r in 11..(11 + step) {
                        u.constrain_on(&format!("hold lane {j}"), || cj.next().eq(cj.cur()), 16 * prev + r);
                    }
                    u.set_calc(j, ar + 1, move |get, _| fadd(get(j, ar), get(al, ar)));
                    u.constrain_on(&format!("absorb lane {j} from aux {}", al - 24), || cj.next().eq(cj.cur() + ca.cur()), ar);
                    for r in (12 + step + 1)..16 {
                        u.set_alias(j, 16 * prev + r, j, ar + 1);
                    }
                    for r in (11 + step + 1)..15 {
                        u.constrain_on(&format!("hold lane {j}"), || cj.next().eq(cj.cur()), 16 * prev + r);
                    }
                }
            } else {
                u.mark_homeless(w, format!("block {}, lane {j}", prev + 1));
                let e = w.eval.clone();
                u.set_calc(j, r11 + 1, move |get, ctx| fadd(get(j, r11), e(ctx)));
                for r in 13..16 {
                    u.set_alias(j, 16 * prev + r, j, r11 + 1);
                }
                for r in 12..15 {
                    u.constrain_on(&format!("hold lane {j}"), || cj.next().eq(cj.cur()), 16 * prev + r);
                }
            }
        }
        for j in RATE..24 {
            u.carry(prev, j);
        }
        let b = u.alloc_block();
        assert_eq!(b, prev + 1, "hash: blocks of one sponge must be consecutive");
        for j in 0..24 {
            let cj = u.col(j);
            if j < RATE {
                if let Some(al) = step4_aux[j] {
                    let ca = u.col(al);
                    u.define_input(
                        b,
                        j,
                        &format!("absorb lane {j} from aux {}", al - 24),
                        || cj.next().eq(cj.cur() + ca.cur()),
                        move |get, p, _| fadd(get(j, p), get(al, p)),
                    );
                    continue;
                }
            }
            u.define_input(b, j, &format!("pass lane {j} to {j}"), || cj.next().eq(cj.cur()), move |get, p, _| get(j, p));
        }
        prev = b;
    }
    std::array::from_fn(|j| u.out(prev, j))
}

/// Native reference: full 24-lane final state of solmath-fields `hash`.
pub fn native_hash_state(domain: u32, inputs: &[u32]) -> [u32; 24] {
    use solmath_fields::M31;
    let mut st = [M31::ZERO; 24];
    st[RATE] = M31::reduce(domain as u64);
    st[RATE + 1] = M31::reduce(inputs.len() as u64);
    if inputs.is_empty() {
        solmath_fields::poseidon2::permute(&mut st);
    } else {
        for chunk in inputs.chunks(RATE) {
            for (j, &x) in chunk.iter().enumerate() {
                st[j] = st[j].add(M31::reduce(x as u64));
            }
            solmath_fields::poseidon2::permute(&mut st);
        }
    }
    st.map(|x| x.get())
}

/// Native reference: solmath-fields `hash` on `u32` values.
pub fn native_hash(domain: u32, inputs: &[u32]) -> [u32; 10] {
    use solmath_fields::M31;
    let m: Vec<M31> = inputs.iter().map(|&x| M31::reduce(x as u64)).collect();
    solmath_fields::poseidon2::hash(M31::reduce(domain as u64), &m).map(|x| x.get())
}

/// Native reference: solmath-fields `compress` on `u32` values.
pub fn native_compress(domain: u32, left: &[u32; 10], right: &[u32; 10]) -> [u32; 10] {
    use solmath_fields::M31;
    let l = left.map(|x| M31::reduce(x as u64));
    let r = right.map(|x| M31::reduce(x as u64));
    solmath_fields::poseidon2::compress(M31::reduce(domain as u64), &l, &r).map(|x| x.get())
}

/// Native reference: solmath-fields `permute` on `u32` values.
pub fn native_permute(state: &[u32; 24]) -> [u32; 24] {
    use solmath_fields::M31;
    let mut s = state.map(|x| M31::reduce(x as u64));
    solmath_fields::poseidon2::permute(&mut s);
    s.map(|x| x.get())
}
