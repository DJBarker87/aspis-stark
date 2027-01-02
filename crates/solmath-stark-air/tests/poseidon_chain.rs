//! AIR (b): a Poseidon2-24 hash chain built from the round macro.
//!
//! 256 rows, sixteen blocks of sixteen rows. Block `k` permutes the state on
//! its local row 0 (`POS2` with rate 0); local rows 11 to 15 copy the output
//! forward, so local row 0 of block `k + 1` holds the output of block `k`.
//! Public inputs: the initial state (24) and the final output (24).

mod common;
use solmath_stark_air::builder::*;
use solmath_stark_air::field::F;
use solmath_stark_air::poseidon::{external_linear, internal_linear, PoseidonParams};
use solmath_stark_air::{run, validate, view};
use common::p2::{EXTERNAL_FINAL_24, EXTERNAL_INITIAL_24, INTERNAL_24, INTERNAL_SHIFTS_24};
use common::*;
use solmath_fields::M31;

fn sbox(x: F) -> F {
    let x2 = x.square();
    x2.square().mul(x)
}

fn full_round(st: &mut [F; 24], rc: &[u32; 24]) {
    for i in 0..24 {
        st[i] = sbox(st[i].add(lift(rc[i])));
    }
    external_linear(st);
}

fn internal_round(st: &mut [F; 24], rc: u32, pp: &PoseidonParams) {
    st[0] = sbox(st[0].add(lift(rc)));
    internal_linear(st, pp);
}

/// The permutation with the V2 block trace: `rows[1..=11]` after each
/// transition and the quad-step witnesses `aux` (the layout of
/// `permute24_with_quad_trace` in the V2 trace builder).
fn permute_with_trace(st: &mut [F; 24], rows: &mut [[F; 24]; 12], aux: &mut [[F; 3]; 4], pp: &PoseidonParams) {
    external_linear(st);
    full_round(st, &EXTERNAL_INITIAL_24[0]);
    full_round(st, &EXTERNAL_INITIAL_24[1]);
    rows[1] = *st;
    full_round(st, &EXTERNAL_INITIAL_24[2]);
    full_round(st, &EXTERNAL_INITIAL_24[3]);
    rows[2] = *st;
    for q in 0..4 {
        for j in 0..3 {
            internal_round(st, INTERNAL_24[4 * q + j], pp);
            aux[q][j] = st[0];
        }
        internal_round(st, INTERNAL_24[4 * q + 3], pp);
        rows[3 + q] = *st;
    }
    for d in 0..3 {
        internal_round(st, INTERNAL_24[16 + 2 * d], pp);
        internal_round(st, INTERNAL_24[17 + 2 * d], pp);
        rows[7 + d] = *st;
    }
    full_round(st, &EXTERNAL_FINAL_24[0]);
    full_round(st, &EXTERNAL_FINAL_24[1]);
    rows[10] = *st;
    full_round(st, &EXTERNAL_FINAL_24[2]);
    full_round(st, &EXTERNAL_FINAL_24[3]);
    rows[11] = *st;
}

const N: u8 = 8;
const BLOCKS: usize = 16;

fn chain_air() -> Desc {
    let mut d = chain_air_uncounted();
    d.fill_counts();
    d
}

fn chain_air_uncounted() -> Desc {
    let mut p = Prog::new();
    let z = p.ldcols(0, 24, 0);
    let u = p.ldcols(24, 3, 0);
    let s = p.ldcols(0, 24, 1);
    let hi = p.selprod(0, 4);
    let lo = p.selprod(4, 4);
    let pos = p.pos2(z, s, z, u, ONE, lo, 0);
    for g in 0..7 {
        p.emit(pos + g);
    }
    // Copy rows: local rows 11..15, except the last row of the trace.
    let tail = p.sum(&[lo + 11, lo + 12, lo + 13, lo + 14, lo + 15]);
    let last = p.mul(hi + 15, lo + 15);
    let copy = p.sub(tail, last);
    let first = p.rowsel(0);
    let out_row = p.rowsel((16 * (BLOCKS as u32 - 1)) + 11);
    let mut init = [ZERO; 24];
    let mut fin = [ZERO; 24];
    let mut step = [ZERO; 24];
    for i in 0..24u16 {
        step[i as usize] = p.sub(s + i, z + i);
        let a = p.ldpub(i);
        init[i as usize] = p.sub(z + i, a);
        let b = p.ldpub(24 + i);
        fin[i as usize] = p.sub(z + i, b);
    }
    for (sel, v) in [(copy, step), (first, init), (out_row, fin)] {
        for g in 0..6 {
            let r = p.pma(ZERO, sel, [v[4 * g], v[4 * g + 1], v[4 * g + 2], v[4 * g + 3]]);
            p.emit(r);
        }
    }
    Desc {
        version: 1,
        masked: false,
        declared: None,
        active: vec![],
        runs: false,
        log_rows: N,
        n_base: 27,
        n_c2: 1,
        n_c1: 0,
        openings: vec![IDENTITY, SUCCESSOR],
        tau: (0..N / 2).collect(),
        protocol: plain_protocol(N, 27),
        pub_types: vec![0; 48],
        consts: vec![],
        poseidon: Some(Poseidon2Params {
            rc_initial: core::array::from_fn(|r| core::array::from_fn(|i| EXTERNAL_INITIAL_24[r][i])),
            rc_final: core::array::from_fn(|r| core::array::from_fn(|i| EXTERNAL_FINAL_24[r][i])),
            rc_internal: INTERNAL_24,
            shifts: INTERNAL_SHIFTS_24,
        }),
        rowsets: vec![],
        tables: vec![],
        n_regs: p.next,
        program: p.instrs,
    }
}

/// Trace columns (27 base + 1 unconstrained C2 column) and the chain output.
fn trace(init: [u32; 24]) -> (Vec<[F; 28]>, [u32; 24]) {
    let bytes = encode(&chain_air());
    let air = view(&bytes).unwrap();
    let pp = PoseidonParams { b: &bytes, at: air.poseidon_at };
    let mut rows = vec![[F::ZERO; 28]; 16 * BLOCKS];
    let mut st: [F; 24] = core::array::from_fn(|i| lift(init[i]));
    for k in 0..BLOCKS {
        let mut tr = [[F::ZERO; 24]; 12];
        let mut aux = [[F::ZERO; 3]; 4];
        tr[0] = st;
        permute_with_trace(&mut st, &mut tr, &mut aux, &pp);
        for l in 0..16 {
            let src = if l <= 11 { tr[l] } else { tr[11] };
            rows[16 * k + l][..24].copy_from_slice(&src);
        }
        for q in 0..4 {
            rows[16 * k + 2 + q][24..27].copy_from_slice(&aux[q]);
        }
    }
    (rows, core::array::from_fn(|i| st[i].0[0]))
}

fn claims_at(rows: &[[F; 28]], r: usize) -> Vec<F> {
    let s = (r + 1) % rows.len();
    rows[r].iter().chain(rows[s].iter()).copied().collect()
}

fn all_rows_vanish(air: &solmath_stark_air::Air, rows: &[[F; 28]], pubs: &[u8]) -> bool {
    let ch = vec![F::ONE; N as usize + 1];
    (0..rows.len()).all(|r| {
        let out = run(air, pubs, &claims_at(rows, r), &bits_point(r, N as usize), &ch).unwrap();
        out.constraints.iter().all(|c| *c == F::ZERO)
    })
}

#[test]
fn chain_air_valid() {
    let bytes = encode(&chain_air());
    let info = validate(&bytes).expect("valid");
    assert_eq!(info.n_emit, 25);
    assert!(info.degree <= 27, "degree {}", info.degree);
    assert_eq!(encode(&decode(&bytes).unwrap()), bytes);
    eprintln!("chain AIR: {} bytes, degree {}, ceiling {} CU", bytes.len(), info.degree, info.cu_ceiling);
}

#[test]
fn chain_trace_satisfies_and_output_is_sixteen_permutations() {
    let bytes = encode(&chain_air());
    validate(&bytes).unwrap();
    let air = view(&bytes).unwrap();
    let mut rng = Rng(11);
    let init: [u32; 24] = core::array::from_fn(|_| rng.m31());
    let (rows, out) = trace(init);
    // Independent reference: solmath-fields `poseidon2::permute` (Plonky3 M31, width 24).
    let mut st: [M31; 24] = core::array::from_fn(|i| M31::new(init[i]).unwrap());
    for _ in 0..BLOCKS {
        solmath_fields::poseidon2::permute(&mut st);
    }
    assert_eq!(out, core::array::from_fn(|i| st[i].get()));
    let mut pv = init.to_vec();
    pv.extend_from_slice(&out);
    assert!(all_rows_vanish(&air, &rows, &pub_bytes(&pv)));
    // A wrong claimed output is rejected.
    let mut bad = pv.clone();
    bad[30] = (bad[30] + 1) % P;
    assert!(!all_rows_vanish(&air, &rows, &pub_bytes(&bad)));
}

#[test]
fn chain_detects_every_tampered_cell_kind() {
    let bytes = encode(&chain_air());
    let air = view(&bytes).unwrap();
    let mut rng = Rng(12);
    let init: [u32; 24] = core::array::from_fn(|_| rng.m31());
    let (rows, out) = trace(init);
    let mut pv = init.to_vec();
    pv.extend_from_slice(&out);
    let pubs = pub_bytes(&pv);
    // One cell on each local row of a middle block, state and witness columns.
    for l in 0..16usize {
        for col in [0usize, 7, 23, 24, 26] {
            if col >= 24 && !(2..=5).contains(&l) {
                continue;
            }
            let mut t = rows.clone();
            t[16 * 7 + l][col] = t[16 * 7 + l][col].add(F::ONE);
            assert!(!all_rows_vanish(&air, &t, &pubs), "row {l} col {col} undetected");
        }
    }
}
