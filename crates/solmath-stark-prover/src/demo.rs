//! Demonstration circuits: the two-column Fibonacci AIR and the Poseidon2-24 hash chain AIR,
//! with trace builders.


pub use crate::mask::ZeroMask;

/// Little-endian `u32` public inputs.
pub fn pub_bytes(p: &[u32]) -> Vec<u8> {
    p.iter().flat_map(|v| v.to_le_bytes()).collect()
}

/// The Fibonacci trace from `(a0, b0)` and its public inputs `a0, b0, b[last]`.
pub fn fib_trace(n: u32, a0: u32, b0: u32) -> (Vec<Vec<u32>>, [u32; 3]) {
    let rows = 1usize << n;
    let p = 0x7fff_ffffu64;
    let mut a = vec![0u32; rows];
    let mut b = vec![0u32; rows];
    a[0] = a0;
    b[0] = b0;
    for r in 1..rows {
        a[r] = b[r - 1];
        b[r] = ((a[r - 1] as u64 + b[r - 1] as u64) % p) as u32;
    }
    let out = b[rows - 1];
    (vec![a, b], [a0, b0, out])
}


use solmath_stark_air::builder::{Desc, Prog, Protocol, IDENTITY, ONE, SUCCESSOR};

/// Transcript schedule of the demo AIRs. With a mask column it is the layout that
/// registration requires (AIR-FORMAT.md section 5.1, S1 and S3): four challenges before the
/// C2 root, theta at row 4, the zerocheck point from row 5, `post_c2 = n + 2`, the mask
/// column last (a C1 column). Without one: no challenge before the C2 root, theta at row
/// `n`, the zerocheck point from row 0.
pub fn schedule(n: u8, b: u8, queries: u8, degree: u8, mask_col: Option<u16>) -> Protocol {
    match mask_col {
        Some(m) => {
            let mut p = protocol(n, b, queries, degree, 4, n + 2, Some(m), 4);
            p.zc = 5;
            p
        }
        None => protocol(n, b, queries, degree, 0, n + 1, None, n as u16),
    }
}

pub fn protocol(n: u8, b: u8, queries: u8, degree: u8, pre: u8, post: u8, zk: Option<u16>, theta: u16) -> Protocol {
    let depth = (n + b - 2) as u16;
    Protocol {
        log_blowup: b,
        queries,
        query_blocks: 8,
        query_draws: 64,
        ood_points: 2,
        ood_max_attempts: 16,
        sumcheck_degree: degree,
        pre_c2: pre,
        post_c2: post,
        zk,
        zc: 0,
        theta,
        slot_nodes: [queries as u16 * depth; 3],
        fold_log_arity: [2, 2],
        magic: *b"ASPISAIR",
        variant: 1,
        lanes: 0,
        helpers: 0,
        links: 0,
        link_degree: 0,
        seed_domain: b"ASPIS-STARK:TEST:SEED".to_vec(),
        opening_domain: b"ASPIS-STARK:TEST:OPENING".to_vec(),
    }
}

/// The two-column Fibonacci AIR of `crates/solmath-stark-air/tests/fib.rs` with one
/// unconstrained C2 column (the core needs at least one).
pub fn fib_air(n: u8, b: u8, queries: u8, zk: bool) -> Desc {
    fibonacci(n, b, queries, zk, false)
}

/// The final public output is `b[2^(n-1)-1]`. Supply a full-length trace
/// with the unused rows zeroed.
pub fn masked_fib(n: u8, b: u8, queries: u8) -> Desc {
    fibonacci(n, b, queries, true, true)
}

fn fibonacci(n: u8, b: u8, queries: u8, zk: bool, masked: bool) -> Desc {
    let mut p = Prog::new();
    let a = p.ldcol(0, 0);
    let bb = p.ldcol(1, 0);
    let a1 = p.ldcol(0, 1);
    let b1 = p.ldcol(1, 1);
    let first = p.rowsel(0);
    let last = p.rowsel((1u32 << (n - masked as u8)) - 1);
    let not_last = p.sub(ONE, last);
    let t0 = p.sub(a1, bb);
    let c0 = p.mul(not_last, t0);
    let ab = p.add(a, bb);
    let t1 = p.sub(b1, ab);
    let c1 = p.mul(not_last, t1);
    let p0 = p.ldpub(0);
    let p1 = p.ldpub(1);
    let p2 = p.ldpub(2);
    let t2 = p.sub(a, p0);
    let c2 = p.mul(first, t2);
    let t3 = p.sub(bb, p1);
    let c3 = p.mul(first, t3);
    let t4 = p.sub(bb, p2);
    let c4 = p.mul(last, t4);
    for c in [c0, c1, c2, c3, c4] {
        p.emit(c);
    }
    let mut d = Desc {
        version: if masked { 2 } else { 1 },
        masked,
        declared: None,
        active: vec![],
        runs: false,
        log_rows: n,
        n_base: 2,
        n_c2: 1 + masked as u16,
        n_c1: zk as u16,
        openings: vec![IDENTITY, SUCCESSOR],
        tau: (0..n / 2).collect(),
        protocol: schedule(n, b, queries, n + 2, if zk { Some(3 + masked as u16) } else { None }),
        pub_types: vec![0, 0, 0],
        consts: vec![],
        poseidon: None,
        rowsets: vec![],
        tables: vec![],
        n_regs: p.next,
        program: p.instrs,
    };
    d.fill_counts();
    d
}

use solmath_stark_air::builder::{Poseidon2Params, ZERO};

/// The Poseidon2-24 hash chain AIR of `crates/solmath-stark-air/tests/poseidon_chain.rs`,
/// generalised to `2^n` rows (`2^(n-4)` blocks of sixteen rows).
pub fn chain_air(n: u8, b: u8, queries: u8, degree: u8, zk: bool) -> Desc {
    chain(n, b, queries, degree, zk, false)
}

/// The last active block is block 2^(n-5)-1. The prefix selector changes
/// the bound in the high coordinate, so derive the degree after gating.
pub fn masked_chain(n: u8, b: u8, queries: u8) -> Desc {
    let mut d = chain(n, b, queries, n + 20, true, true);
    d.protocol.sumcheck_degree = solmath_stark_air::validate(&solmath_stark_air::builder::encode(&d))
        .expect("valid masked chain").degree as u8;
    d
}

fn chain(n: u8, b: u8, queries: u8, degree: u8, zk: bool, masked: bool) -> Desc {
    use crate::poseidon24::{FINAL, INITIAL, INTERNAL, SHIFTS};
    let blocks = 1u32 << (n - 4 - masked as u8);
    let mut p = Prog::new();
    let z = p.ldcols(0, 24, 0);
    let u = p.ldcols(24, 3, 0);
    let s = p.ldcols(0, 24, 1);
    let lo = p.selprod(n - 4, 4);
    let pos = p.pos2(z, s, z, u, ONE, lo, 0);
    for g in 0..7 {
        p.emit(pos + g);
    }
    let tail = p.sum(&[lo + 11, lo + 12, lo + 13, lo + 14, lo + 15]);
    let last = p.rowsel((1u32 << (n - masked as u8)) - 1);
    let copy = p.sub(tail, last);
    let first = p.rowsel(0);
    let out_row = p.rowsel(16 * (blocks - 1) + 11);
    let mut init = [ZERO; 24];
    let mut fin = [ZERO; 24];
    let mut step = [ZERO; 24];
    for i in 0..24u16 {
        step[i as usize] = p.sub(s + i, z + i);
        let a = p.ldpub(i);
        init[i as usize] = p.sub(z + i, a);
        let bb = p.ldpub(24 + i);
        fin[i as usize] = p.sub(z + i, bb);
    }
    for (sel, v) in [(copy, step), (first, init), (out_row, fin)] {
        for g in 0..6 {
            let r = p.pma(ZERO, sel, [v[4 * g], v[4 * g + 1], v[4 * g + 2], v[4 * g + 3]]);
            p.emit(r);
        }
    }
    let mut d = Desc {
        version: if masked { 2 } else { 1 },
        masked,
        declared: None,
        active: vec![],
        runs: false,
        log_rows: n,
        n_base: 27,
        n_c2: 1 + masked as u16,
        n_c1: zk as u16,
        openings: vec![IDENTITY, SUCCESSOR],
        tau: (0..n / 2).collect(),
        protocol: schedule(n, b, queries, degree, if zk { Some(28 + masked as u16) } else { None }),
        pub_types: vec![0; 48],
        consts: vec![],
        poseidon: Some(Poseidon2Params {
            rc_initial: INITIAL,
            rc_final: FINAL,
            rc_internal: INTERNAL,
            shifts: SHIFTS,
        }),
        rowsets: vec![],
        tables: vec![],
        n_regs: p.next,
        program: p.instrs,
    };
    d.fill_counts();
    d
}

/// Base columns (24 state lanes, 3 partial-round witnesses) and public inputs (initial
/// state, final output) of the chain.
pub fn chain_trace(n: u8, init: [u32; 24]) -> (Vec<Vec<u32>>, Vec<u32>) {
    use crate::poseidon24::{permute_block, Params};
    let pp = Params::plonky3();
    let blocks = 1usize << (n - 4);
    let rows = 1usize << n;
    let mut cols = vec![vec![0u32; rows]; 27];
    let mut st = init;
    for k in 0..blocks {
        let (tr, aux) = permute_block(&st, &pp);
        for l in 0..16 {
            let src = if l <= 11 { tr[l] } else { tr[11] };
            for i in 0..24 {
                cols[i][16 * k + l] = src[i];
            }
        }
        for q in 0..4 {
            for j in 0..3 {
                cols[24 + j][16 * k + 2 + q] = aux[q][j];
            }
        }
        st = tr[11];
    }
    let mut pv = init.to_vec();
    pv.extend_from_slice(&st);
    (cols, pv)
}

/// `chain_air` with `sumcheck_degree` set to the validator's degree bound.
pub fn chain_air_tight(n: u8, b: u8, queries: u8, zk: bool) -> Desc {
    let d = solmath_stark_air::validate(&solmath_stark_air::builder::encode(&chain_air(n, b, queries, 60, zk))).expect("valid").degree;
    chain_air(n, b, queries, d as u8, zk)
}
