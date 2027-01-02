//! `POS2`: the V2 sixteen-row Poseidon2-24 round block over `F`, with the
//! round constants and internal shifts read from the description.
//!
//! The arithmetic follows `evaluate_poseidon24_quad_f` of the V2 payment
//! terminal (`crates/aspis-statement/src/pool_v1/f5w24_poseidon.rs`) over
//! solmath-fields; the constant tables are data.

use crate::field::*;
use crate::format::{rd_u32, POSEIDON_RC_EXT, POSEIDON_RC_INT};

/// Byte offsets of the Poseidon2 parameter tables inside the description.
#[derive(Clone, Copy)]
pub struct PoseidonParams<'a> {
    pub b: &'a [u8],
    pub at: usize,
}

#[inline(always)]
fn rc_internal(b: &[u8], at: usize, i: usize) -> u32 {
    rd_u32(b, at + 4 * (2 * POSEIDON_RC_EXT + i))
}

#[inline(never)]
pub fn external_linear(state: &mut [F; 24]) {
    // Each raw entry is at most 7 (P - 1) and each column sum at most 42 (P - 1).
    let mut tmp = [0u64; 24];
    let mut l = 0usize;
    while l < 5 {
        let (mut s0, mut s1, mut s2, mut s3) = (0u64, 0u64, 0u64, 0u64);
        let mut g = 0usize;
        while g < 6 {
            let s = 4 * g;
            let a = state[s].0[l] as u64;
            let b = state[s + 1].0[l] as u64;
            let c = state[s + 2].0[l] as u64;
            let d = state[s + 3].0[l] as u64;
            let t01 = a + b;
            let t23 = c + d;
            let t0123 = t01 + t23;
            let t01123 = t0123 + b;
            let t01233 = t0123 + d;
            let r0 = t01123 + t01;
            let r1 = t01123 + 2 * c;
            let r2 = t01233 + t23;
            let r3 = t01233 + 2 * a;
            tmp[s] = r0;
            tmp[s + 1] = r1;
            tmp[s + 2] = r2;
            tmp[s + 3] = r3;
            s0 += r0;
            s1 += r1;
            s2 += r2;
            s3 += r3;
            g += 1;
        }
        let mut g = 0usize;
        while g < 6 {
            let s = 4 * g;
            state[s].0[l] = red1(tmp[s] + s0);
            state[s + 1].0[l] = red1(tmp[s + 1] + s1);
            state[s + 2].0[l] = red1(tmp[s + 2] + s2);
            state[s + 3].0[l] = red1(tmp[s + 3] + s3);
            g += 1;
        }
        l += 1;
    }
}

#[inline(never)]
fn internal_linear_raw(state: &mut [F; 24], b: &[u8], at: usize) {
    let (mut s0, mut s1, mut s2, mut s3, mut s4) = (0u64, 0u64, 0u64, 0u64, 0u64);
    let mut lane = 0usize;
    while lane < 24 {
        let x = state[lane].0;
        s0 += x[0] as u64;
        s1 += x[1] as u64;
        s2 += x[2] as u64;
        s3 += x[3] as u64;
        s4 += x[4] as u64;
        lane += 1;
    }
    let st0 = state[0].0;
    state[0] = Quintic([
        red1(s0 + 2 * P_U64 - 2 * (st0[0] as u64)),
        red1(s1 + 2 * P_U64 - 2 * (st0[1] as u64)),
        red1(s2 + 2 * P_U64 - 2 * (st0[2] as u64)),
        red1(s3 + 2 * P_U64 - 2 * (st0[3] as u64)),
        red1(s4 + 2 * P_U64 - 2 * (st0[4] as u64)),
    ]);
    // A shift of at most 32 keeps sums + (cur << sh) below 24 (P - 1) + (P - 1) 2^32 < 2^64.
    let shift_off = at + 4 * (2 * POSEIDON_RC_EXT + POSEIDON_RC_INT);
    let shifts = &b[shift_off..shift_off + 23];
    let mut lane = 1usize;
    while lane < 24 {
        let sh = shifts[lane - 1] as u32;
        let cur = state[lane].0;
        state[lane] = Quintic([
            red1(s0 + ((cur[0] as u64) << sh)),
            red1(s1 + ((cur[1] as u64) << sh)),
            red1(s2 + ((cur[2] as u64) << sh)),
            red1(s3 + ((cur[3] as u64) << sh)),
            red1(s4 + ((cur[4] as u64) << sh)),
        ]);
        lane += 1;
    }
}

#[inline(always)]
pub fn internal_linear(state: &mut [F; 24], pp: &PoseidonParams) {
    internal_linear_raw(state, pp.b, pp.at);
}

#[inline(never)]
fn packed6(st: &[F; 24]) -> [F; 6] {
    [
        pack_base4(&st[0..4]),
        pack_base4(&st[4..8]),
        pack_base4(&st[8..12]),
        pack_base4(&st[12..16]),
        pack_base4(&st[16..20]),
        pack_base4(&st[20..24]),
    ]
}

#[inline(never)]
fn eval_leading(z: &[F; 24], x: &[F; 24], rate: usize, b: &[u8], at: usize) -> [F; 6] {
    let mut st = *z;
    let mut lane = 0usize;
    while lane < rate {
        st[lane] = st[lane].add(x[lane]);
        lane += 1;
    }
    external_linear(&mut st);
    let mut rc0 = &b[at..at + 96];
    let mut lane = 0usize;
    while lane < 24 {
        let (w, next) = rc0.split_at(4);
        rc0 = next;
        let c = u32::from_le_bytes([w[0], w[1], w[2], w[3]]);
        st[lane] = st[lane].add_m31(c).pow5();
        lane += 1;
    }
    external_linear(&mut st);
    let mut rc1 = &b[at + 96..at + 192];
    let mut lane = 0usize;
    while lane < 24 {
        let (w, next) = rc1.split_at(4);
        rc1 = next;
        let c = u32::from_le_bytes([w[0], w[1], w[2], w[3]]);
        st[lane] = st[lane].add_m31(c).pow5();
        lane += 1;
    }
    external_linear(&mut st);
    packed6(&st)
}

#[inline(always)]
fn add_dot3(base: F, w: &[F; 3], c0: u32, c1: u32, c2: u32) -> F {
    let (m0, m1, m2) = (c0 as u64, c1 as u64, c2 as u64);
    let mut out = [0u32; 5];
    let mut l = 0usize;
    while l < 5 {
        out[l] = red_u64(
            base.0[l] as u64 + w[0].0[l] as u64 * m0 + w[1].0[l] as u64 * m1 + w[2].0[l] as u64 * m2,
        );
        l += 1;
    }
    Quintic(out)
}

#[inline(never)]
fn eval_full(z: &[F; 24], w: [F; 3], b: &[u8], at: usize) -> [F; 6] {
    let mut st = *z;
    let fin_base = at + 4 * POSEIDON_RC_EXT;
    let mut r0 = &b[at + 192..at + 288];
    let mut r1 = &b[fin_base..fin_base + 96];
    let mut r2 = &b[fin_base + 192..fin_base + 288];
    let mut lane = 0usize;
    while lane < 24 {
        let (w0, n0) = r0.split_at(4);
        let (w1, n1) = r1.split_at(4);
        let (w2, n2) = r2.split_at(4);
        r0 = n0;
        r1 = n1;
        r2 = n2;
        let c0 = u32::from_le_bytes([w0[0], w0[1], w0[2], w0[3]]);
        let c1 = u32::from_le_bytes([w1[0], w1[1], w1[2], w1[3]]);
        let c2 = u32::from_le_bytes([w2[0], w2[1], w2[2], w2[3]]);
        st[lane] = add_dot3(st[lane], &w, c0, c1, c2).pow5();
        lane += 1;
    }
    external_linear(&mut st);
    let mut r0 = &b[at + 288..at + 384];
    let mut r1 = &b[fin_base + 96..fin_base + 192];
    let mut r2 = &b[fin_base + 288..fin_base + 384];
    let mut lane = 0usize;
    while lane < 24 {
        let (w0, n0) = r0.split_at(4);
        let (w1, n1) = r1.split_at(4);
        let (w2, n2) = r2.split_at(4);
        r0 = n0;
        r1 = n1;
        r2 = n2;
        let c0 = u32::from_le_bytes([w0[0], w0[1], w0[2], w0[3]]);
        let c1 = u32::from_le_bytes([w1[0], w1[1], w1[2], w1[3]]);
        let c2 = u32::from_le_bytes([w2[0], w2[1], w2[2], w2[3]]);
        st[lane] = add_dot3(st[lane], &w, c0, c1, c2).pow5();
        lane += 1;
    }
    external_linear(&mut st);
    packed6(&st)
}

/// `sum_m w[m] * c[m]` with M31 constants, one reduction per limb.
#[inline(always)]
fn dot_const(w: &[F], c: &[u32]) -> F {
    let mut acc = [0u64; 5];
    let mut m = 0usize;
    while m < w.len() {
        let k = c[m] as u64;
        let mut l = 0usize;
        while l < 5 {
            acc[l] += w[m].0[l] as u64 * k;
            l += 1;
        }
        m += 1;
    }
    reduce5(&acc)
}

#[inline(never)]
fn add_pow5(a: F, b: F) -> F {
    a.add(b).pow5()
}

#[inline(never)]
fn eval_quad(z: &[F; 24], u: &[F; 3], w: &[F; 4], b: &[u8], at: usize) -> ([F; 6], F) {
    let q0 = dot_const(w, &[rc_internal(b, at, 0), rc_internal(b, at, 4), rc_internal(b, at, 8), rc_internal(b, at, 12)]);
    let q1 = dot_const(w, &[rc_internal(b, at, 1), rc_internal(b, at, 5), rc_internal(b, at, 9), rc_internal(b, at, 13)]);
    let q2 = dot_const(w, &[rc_internal(b, at, 2), rc_internal(b, at, 6), rc_internal(b, at, 10), rc_internal(b, at, 14)]);
    let q3 = dot_const(w, &[rc_internal(b, at, 3), rc_internal(b, at, 7), rc_internal(b, at, 11), rc_internal(b, at, 15)]);
    let mut st = *z;
    st[0] = add_pow5(st[0], q0);
    internal_linear_raw(&mut st, b, at);
    let r1 = u[0].sub(st[0]);
    st[0] = add_pow5(u[0], q1);
    internal_linear_raw(&mut st, b, at);
    let r2 = u[1].sub(st[0]);
    st[0] = add_pow5(u[1], q2);
    internal_linear_raw(&mut st, b, at);
    let r3 = u[2].sub(st[0]);
    st[0] = add_pow5(u[2], q3);
    internal_linear_raw(&mut st, b, at);
    (packed6(&st), pack_base4(&[r1, r2, r3, F::ZERO]))
}

#[inline(never)]
fn eval_double(z: &[F; 24], w: &[F; 3], b: &[u8], at: usize) -> [F; 6] {
    let e = dot_const(w, &[rc_internal(b, at, 16), rc_internal(b, at, 18), rc_internal(b, at, 20)]);
    let o = dot_const(w, &[rc_internal(b, at, 17), rc_internal(b, at, 19), rc_internal(b, at, 21)]);
    let mut st = *z;
    st[0] = add_pow5(st[0], e);
    internal_linear_raw(&mut st, b, at);
    st[0] = add_pow5(st[0], o);
    internal_linear_raw(&mut st, b, at);
    packed6(&st)
}

/// Inputs of one `POS2` evaluation, copied out of the register file.
pub struct Pos2In {
    pub z: [F; 24],
    pub s: [F; 24],
    pub x: [F; 24],
    pub u: [F; 3],
    pub blk: F,
    pub loc: [F; 16],
}

#[inline(never)]
fn pos2_raw(inp: &Pos2In, rate: usize, b: &[u8], at: usize) -> [F; 7] {
    let loc = &inp.loc;
    let w_lead = loc[0];
    let w_full = loc[1].add(loc[9]).add(loc[10]);
    let w_quad = loc[2].add(loc[3]).add(loc[4]).add(loc[5]);
    let w_dbl = loc[6].add(loc[7]).add(loc[8]);

    let leading = eval_leading(&inp.z, &inp.x, rate, b, at);
    let full = eval_full(&inp.z, [loc[1], loc[9], loc[10]], b, at);
    let (quad, quad_aux) = eval_quad(&inp.z, &inp.u, &[loc[2], loc[3], loc[4], loc[5]], b, at);
    let dbl = eval_double(&inp.z, &[loc[6], loc[7], loc[8]], b, at);

    let p_lead = Prepared::new(w_lead);
    let p_full = Prepared::new(w_full);
    let p_quad = Prepared::new(w_quad);
    let p_dbl = Prepared::new(w_dbl);
    let blk = Prepared::new(inp.blk);
    let mut out = [F::ZERO; 7];
    let mut g = 0usize;
    while g < 6 {
        let s = 4 * g;
        let target = pack_base4(&inp.s[s..s + 4]);
        let acc = p_dbl.mul(target.sub(dbl[g]));
        let acc = p_quad.mul_add(target.sub(quad[g]), acc);
        let acc = p_full.mul_add(target.sub(full[g]), acc);
        let acc = p_lead.mul_add(target.sub(leading[g]), acc);
        out[g] = blk.mul(acc);
        g += 1;
    }
    out[6] = blk.mul(w_quad.mul(quad_aux));
    out
}

#[inline(always)]
pub fn pos2(inp: &Pos2In, rate: usize, pp: &PoseidonParams) -> [F; 7] {
    pos2_raw(inp, rate, pp.b, pp.at)
}
