//! `POS2`: the V2 sixteen-row Poseidon2-24 round block over `F`, with the
//! round constants and internal shifts read from the description.
//!
//! The arithmetic follows `evaluate_poseidon24_quad_f` of the V2 payment
//! terminal (`crates/aspis-statement/src/pool_v1/f5w24_poseidon.rs`) over
//! solmath-fields; the constant tables are data.

use crate::field::*;
use crate::format::{rd_u32, rd_u8, POSEIDON_RC_EXT, POSEIDON_RC_INT};

/// Byte offsets of the Poseidon2 parameter tables inside the description.
#[derive(Clone, Copy)]
pub struct PoseidonParams<'a> {
    pub b: &'a [u8],
    pub at: usize,
}

impl<'a> PoseidonParams<'a> {
    #[inline(always)]
    fn initial(&self, round: usize, lane: usize) -> u32 {
        rd_u32(self.b, self.at + 4 * (24 * round + lane))
    }
    #[inline(always)]
    fn fin(&self, round: usize, lane: usize) -> u32 {
        rd_u32(self.b, self.at + 4 * (POSEIDON_RC_EXT + 24 * round + lane))
    }
    #[inline(always)]
    fn internal(&self, i: usize) -> u32 {
        rd_u32(self.b, self.at + 4 * (2 * POSEIDON_RC_EXT + i))
    }
    #[inline(always)]
    fn shift(&self, i: usize) -> u32 {
        rd_u8(self.b, self.at + 4 * (2 * POSEIDON_RC_EXT + POSEIDON_RC_INT) + i) as u32
    }
}

#[inline(never)]
pub fn external_linear(state: &mut [F; 24]) {
    // Each raw entry is at most 7 (P - 1) and each column sum at most 42 (P - 1).
    let mut raw = [[0u64; 5]; 24];
    let mut sums = [[0u64; 5]; 4];
    let mut g = 0usize;
    while g < 6 {
        let s = 4 * g;
        let i0 = state[s].0;
        let i1 = state[s + 1].0;
        let i2 = state[s + 2].0;
        let i3 = state[s + 3].0;
        let mut l = 0usize;
        while l < 5 {
            let a = i0[l] as u64;
            let b = i1[l] as u64;
            let c = i2[l] as u64;
            let d = i3[l] as u64;
            let t01 = a + b;
            let t23 = c + d;
            let t0123 = t01 + t23;
            let t01123 = t0123 + b;
            let t01233 = t0123 + d;
            let r0 = t01123 + t01;
            let r1 = t01123 + 2 * c;
            let r2 = t01233 + t23;
            let r3 = t01233 + 2 * a;
            raw[s][l] = r0;
            raw[s + 1][l] = r1;
            raw[s + 2][l] = r2;
            raw[s + 3][l] = r3;
            sums[0][l] += r0;
            sums[1][l] += r1;
            sums[2][l] += r2;
            sums[3][l] += r3;
            l += 1;
        }
        g += 1;
    }
    let mut idx = 0usize;
    while idx < 24 {
        let c = idx & 3;
        let r = raw[idx];
        let sc = sums[c];
        state[idx] = Quintic([
            red1(r[0] + sc[0]),
            red1(r[1] + sc[1]),
            red1(r[2] + sc[2]),
            red1(r[3] + sc[3]),
            red1(r[4] + sc[4]),
        ]);
        idx += 1;
    }
}

#[inline(never)]
pub fn internal_linear(state: &mut [F; 24], pp: &PoseidonParams) {
    let mut sums = [0u64; 5];
    let mut lane = 0usize;
    while lane < 24 {
        let x = state[lane].0;
        sums[0] += x[0] as u64;
        sums[1] += x[1] as u64;
        sums[2] += x[2] as u64;
        sums[3] += x[3] as u64;
        sums[4] += x[4] as u64;
        lane += 1;
    }
    let s0 = state[0].0;
    state[0] = Quintic([
        red1(sums[0] + 2 * P_U64 - 2 * (s0[0] as u64)),
        red1(sums[1] + 2 * P_U64 - 2 * (s0[1] as u64)),
        red1(sums[2] + 2 * P_U64 - 2 * (s0[2] as u64)),
        red1(sums[3] + 2 * P_U64 - 2 * (s0[3] as u64)),
        red1(sums[4] + 2 * P_U64 - 2 * (s0[4] as u64)),
    ]);
    // A shift of at most 32 keeps sums + (cur << sh) below 24 (P - 1) + (P - 1) 2^32 < 2^64.
    let mut lane = 1usize;
    while lane < 24 {
        let sh = pp.shift(lane - 1);
        let cur = state[lane].0;
        state[lane] = Quintic([
            red1(sums[0] + ((cur[0] as u64) << sh)),
            red1(sums[1] + ((cur[1] as u64) << sh)),
            red1(sums[2] + ((cur[2] as u64) << sh)),
            red1(sums[3] + ((cur[3] as u64) << sh)),
            red1(sums[4] + ((cur[4] as u64) << sh)),
        ]);
        lane += 1;
    }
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
fn eval_leading(z: &[F; 24], x: &[F; 24], rate: usize, pp: &PoseidonParams) -> [F; 6] {
    let mut st = *z;
    let mut lane = 0usize;
    while lane < rate {
        st[lane] = st[lane].add(x[lane]);
        lane += 1;
    }
    external_linear(&mut st);
    let mut lane = 0usize;
    while lane < 24 {
        st[lane] = st[lane].add_m31(pp.initial(0, lane)).pow5();
        lane += 1;
    }
    external_linear(&mut st);
    let mut lane = 0usize;
    while lane < 24 {
        st[lane] = st[lane].add_m31(pp.initial(1, lane)).pow5();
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
fn eval_full(z: &[F; 24], w: [F; 3], pp: &PoseidonParams) -> [F; 6] {
    let mut st = *z;
    let mut lane = 0usize;
    while lane < 24 {
        st[lane] = add_dot3(st[lane], &w, pp.initial(2, lane), pp.fin(0, lane), pp.fin(2, lane)).pow5();
        lane += 1;
    }
    external_linear(&mut st);
    let mut lane = 0usize;
    while lane < 24 {
        st[lane] = add_dot3(st[lane], &w, pp.initial(3, lane), pp.fin(1, lane), pp.fin(3, lane)).pow5();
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
fn eval_quad(z: &[F; 24], u: &[F; 3], w: &[F; 4], pp: &PoseidonParams) -> ([F; 6], F) {
    let q0 = dot_const(w, &[pp.internal(0), pp.internal(4), pp.internal(8), pp.internal(12)]);
    let q1 = dot_const(w, &[pp.internal(1), pp.internal(5), pp.internal(9), pp.internal(13)]);
    let q2 = dot_const(w, &[pp.internal(2), pp.internal(6), pp.internal(10), pp.internal(14)]);
    let q3 = dot_const(w, &[pp.internal(3), pp.internal(7), pp.internal(11), pp.internal(15)]);
    let mut st = *z;
    st[0] = st[0].add(q0).pow5();
    internal_linear(&mut st, pp);
    let r1 = u[0].sub(st[0]);
    st[0] = u[0].add(q1).pow5();
    internal_linear(&mut st, pp);
    let r2 = u[1].sub(st[0]);
    st[0] = u[1].add(q2).pow5();
    internal_linear(&mut st, pp);
    let r3 = u[2].sub(st[0]);
    st[0] = u[2].add(q3).pow5();
    internal_linear(&mut st, pp);
    (packed6(&st), pack_base4(&[r1, r2, r3, F::ZERO]))
}

#[inline(never)]
fn eval_double(z: &[F; 24], w: &[F; 3], pp: &PoseidonParams) -> [F; 6] {
    let e = dot_const(w, &[pp.internal(16), pp.internal(18), pp.internal(20)]);
    let o = dot_const(w, &[pp.internal(17), pp.internal(19), pp.internal(21)]);
    let mut st = *z;
    st[0] = st[0].add(e).pow5();
    internal_linear(&mut st, pp);
    st[0] = st[0].add(o).pow5();
    internal_linear(&mut st, pp);
    packed6(&st)
}

/// Sum of four products with one reduction per limb.
#[inline(always)]
fn sum_products4(x: [F; 4], y: [F; 4]) -> F {
    let mut d = DenseDot::new();
    d.push(x[0], y[0]);
    d.push(x[1], y[1]);
    d.push(x[2], y[2]);
    d.push(x[3], y[3]);
    d.finish()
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
pub fn pos2(inp: &Pos2In, rate: usize, pp: &PoseidonParams) -> [F; 7] {
    let loc = &inp.loc;
    let w_lead = loc[0];
    let w_full = loc[1].add(loc[9]).add(loc[10]);
    let w_quad = loc[2].add(loc[3]).add(loc[4]).add(loc[5]);
    let w_dbl = loc[6].add(loc[7]).add(loc[8]);

    let leading = eval_leading(&inp.z, &inp.x, rate, pp);
    let full = eval_full(&inp.z, [loc[1], loc[9], loc[10]], pp);
    let (quad, quad_aux) = eval_quad(&inp.z, &inp.u, &[loc[2], loc[3], loc[4], loc[5]], pp);
    let dbl = eval_double(&inp.z, &[loc[6], loc[7], loc[8]], pp);

    let weights = [w_lead, w_full, w_quad, w_dbl];
    let blk = Prepared::new(inp.blk);
    let mut out = [F::ZERO; 7];
    let mut g = 0usize;
    while g < 6 {
        let s = 4 * g;
        let target = pack_base4(&inp.s[s..s + 4]);
        out[g] = blk.mul(sum_products4(
            weights,
            [target.sub(leading[g]), target.sub(full[g]), target.sub(quad[g]), target.sub(dbl[g])],
        ));
        g += 1;
    }
    out[6] = blk.mul(w_quad.mul(quad_aux));
    out
}
