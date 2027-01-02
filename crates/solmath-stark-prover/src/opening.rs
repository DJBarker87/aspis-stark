//! Batched opening: the weight vector in coefficient order, the two four-to-one fold rounds,
//! and the final-sumcheck certificate.

use crate::poly::{eq_table, ood_basis, row_of_raw};
use crate::prove::ProverZk;
use crate::{F, G, M31};
use solmath_stark::config::MAX_DIGITS;
use solmath_stark::field::QuinticCirclePoint;
use solmath_stark::points::opening_point;
use solmath_stark::{Config, RowOffset};

pub const QUARTER: u32 = 536_870_912;
pub const PERM: [usize; 4] = [0, 3, 2, 1];

#[inline(always)]
pub fn quarter() -> M31 {
    M31::new(QUARTER).unwrap()
}

/// Batching exponents: boundary `kappa^0`, claim set `p` `kappa^(1+p)`, OOD point `k`
/// `kappa^(1 + claim_sets + k)` (the convention of `solmath_stark::verify::batch_claim`;
/// see INTERFACE-QUESTIONS.md Q1).
pub const SET_EXPONENT_OFFSET: usize = 1;

pub fn kappa_powers(kappa: F, count: usize) -> Vec<F> {
    let mut out = Vec::with_capacity(count);
    let mut p = F::ONE;
    let mut i = 0usize;
    while i < count {
        out.push(p);
        p = p.mul(kappa);
        i += 1;
    }
    out
}

#[derive(Clone, Copy)]
struct PointsSnap {
    num_points: usize,
    p0: RowOffset,
    p1: RowOffset,
    p2: RowOffset,
    p3: RowOffset,
}

impl PointsSnap {
    fn from_config(cfg: &Config) -> PointsSnap {
        PointsSnap {
            num_points: cfg.num_points,
            p0: cfg.points[0],
            p1: cfg.points[1],
            p2: cfg.points[2],
            p3: cfg.points[3],
        }
    }

    fn at(&self, p: usize) -> RowOffset {
        match p {
            0 => self.p0,
            1 => self.p1,
            2 => self.p2,
            _ => self.p3,
        }
    }
}

fn build_row_map(size: usize, digits: usize, tau: &[u8; MAX_DIGITS]) -> Vec<usize> {
    let mut rows = Vec::with_capacity(size);
    let mut j = 0usize;
    while j < size {
        rows.push(row_of_raw(digits, tau, j));
        j += 1;
    }
    rows
}

fn add_point_weights(w: &mut [F], eq: &[F], rows: &[usize], k: F) {
    let mut j = 0usize;
    while j < w.len() {
        w[j] = w[j].add(eq[rows[j]].mul(k));
        j += 1;
    }
}

fn add_opening_weights(
    w: &mut [F],
    pts: PointsSnap,
    n: usize,
    alpha: &[F],
    rows: &[usize],
    kp: &[F],
) {
    let mut q = vec![F::ZERO; n];
    let mut p = 0usize;
    while p < pts.num_points {
        opening_point(pts.at(p), alpha, &mut q);
        let eq = eq_table(&q);
        let k = kp[SET_EXPONENT_OFFSET + p];
        add_point_weights(w, &eq, rows, k);
        p += 1;
    }
}

fn add_scaled_slice(w: &mut [F], src: &[F], k: F) {
    let mut j = 0usize;
    while j < w.len() {
        w[j] = w[j].add(src[j].mul(k));
        j += 1;
    }
}

fn add_slice(w: &mut [F], src: &[F]) {
    let mut j = 0usize;
    while j < w.len() {
        w[j] = w[j].add(src[j]);
        j += 1;
    }
}

fn add_ood_basis_weights(w: &mut [F], basis: &[F], c: F, cy: F) {
    let mut i = 0usize;
    while i < basis.len() {
        let b = basis[i];
        w[2 * i] = w[2 * i].add(b.mul(c));
        w[2 * i + 1] = w[2 * i + 1].add(b.mul(cy));
        i += 1;
    }
}

fn add_ood_weights(
    w: &mut [F],
    n: usize,
    claim_sets: usize,
    z: &[QuinticCirclePoint],
    kp: &[F],
) {
    let mut k = 0usize;
    while k < z.len() {
        let pt = z[k];
        let basis = ood_basis(pt.x, n);
        let c = kp[SET_EXPONENT_OFFSET + claim_sets + k];
        let cy = c.mul(pt.y);
        add_ood_basis_weights(w, &basis, c, cy);
        k += 1;
    }
}

fn materialize_weights_from_parts(
    n: usize,
    digits: usize,
    tau: &[u8; MAX_DIGITS],
    pts: PointsSnap,
    claim_sets: usize,
    ood_points: usize,
    alpha: &[F],
    z: &[QuinticCirclePoint],
    kappa: F,
    zk_parts: Option<(&[F], &[F])>,
) -> Vec<F> {
    let size = 1usize << n;
    let kinds = SET_EXPONENT_OFFSET + claim_sets + ood_points;
    let kp = kappa_powers(kappa, kinds);
    let mut w = vec![F::ZERO; size];
    let rows = build_row_map(size, digits, tau);
    add_opening_weights(&mut w, pts, n, alpha, &rows, &kp);
    if let Some((mw, bw)) = zk_parts {
        let k = kp[SET_EXPONENT_OFFSET + pts.num_points];
        add_scaled_slice(&mut w, mw, k);
        add_slice(&mut w, bw);
    }
    add_ood_weights(&mut w, n, claim_sets, z, &kp);
    w
}

/// Static-generic version of [`materialize_weights`] without `dyn` trait objects.
pub fn materialize_weights_typed<Z: ProverZk>(
    cfg: &Config,
    alpha: &[F],
    z: &[QuinticCirclePoint],
    kappa: F,
    zk: Option<&Z>,
) -> Vec<F> {
    let n = cfg.log_rows as usize;
    let digits = cfg.digits();
    let tau = cfg.tau;
    let pts = PointsSnap::from_config(cfg);
    let claim_sets = cfg.claim_sets();
    let ood_points = cfg.ood_points;
    match zk {
        Some(zref) => {
            let mw = zref.mask_weights(alpha);
            let bw = zref.boundary_weights();
            materialize_weights_from_parts(
                n,
                digits,
                &tau,
                pts,
                claim_sets,
                ood_points,
                alpha,
                z,
                kappa,
                Some((&mw, &bw)),
            )
        }
        None => materialize_weights_from_parts(
            n,
            digits,
            &tau,
            pts,
            claim_sets,
            ood_points,
            alpha,
            z,
            kappa,
            None,
        ),
    }
}

/// The combined weight vector `W` (coefficient order, `2^n` entries) whose inner product with
/// the batched coefficient vector equals the batched claim.
pub fn materialize_weights(
    cfg: &Config,
    alpha: &[F],
    z: &[QuinticCirclePoint],
    kappa: F,
    zk: Option<&(dyn ProverZk + Sync)>,
) -> Vec<F> {
    let n = cfg.log_rows as usize;
    let digits = cfg.digits();
    let tau = cfg.tau;
    let pts = PointsSnap::from_config(cfg);
    let claim_sets = cfg.claim_sets();
    let ood_points = cfg.ood_points;
    match zk {
        Some(zref) => {
            let mw = zref.mask_weights(alpha);
            let bw = zref.boundary_weights();
            materialize_weights_from_parts(
                n,
                digits,
                &tau,
                pts,
                claim_sets,
                ood_points,
                alpha,
                z,
                kappa,
                Some((&mw, &bw)),
            )
        }
        None => materialize_weights_from_parts(
            n,
            digits,
            &tau,
            pts,
            claim_sets,
            ood_points,
            alpha,
            z,
            kappa,
            None,
        ),
    }
}

fn accum_round_gf_cell(c: &mut [G; 7], q: &[G], w: &[F], base: usize) {
    let mut s = 0usize;
    while s < 4 {
        let qs = q[base + s];
        let mut t = 0usize;
        while t < 4 {
            let idx = s + PERM[t];
            c[idx] = c[idx].add(qs.mul_f(w[base + t]));
            t += 1;
        }
        s += 1;
    }
}

fn accum_round_gg_cell(c: &mut [G; 7], q: &[G], w: &[G], base: usize) {
    let mut s = 0usize;
    while s < 4 {
        let qs = q[base + s];
        let mut t = 0usize;
        while t < 4 {
            let idx = s + PERM[t];
            c[idx] = c[idx].add(qs.mul(w[base + t]));
            t += 1;
        }
        s += 1;
    }
}

fn scale_round_poly(c: &mut [G; 7]) {
    let qtr = quarter();
    let mut i = 0usize;
    while i < 7 {
        c[i] = c[i].mul_m31(qtr);
        i += 1;
    }
}

pub fn round_poly_gf(q: &[G], w: &[F]) -> [G; 7] {
    let mut c = [G::ZERO; 7];
    let n = q.len() / 4;
    let mut d = 0usize;
    while d < n {
        accum_round_gf_cell(&mut c, q, w, 4 * d);
        d += 1;
    }
    scale_round_poly(&mut c);
    c
}

pub fn round_poly_gg(q: &[G], w: &[G]) -> [G; 7] {
    let mut c = [G::ZERO; 7];
    let n = q.len() / 4;
    let mut d = 0usize;
    while d < n {
        accum_round_gg_cell(&mut c, q, w, 4 * d);
        d += 1;
    }
    scale_round_poly(&mut c);
    c
}

pub fn fold_g(q: &[G], a: G) -> Vec<G> {
    let n = q.len() / 4;
    let mut out = Vec::with_capacity(n);
    let mut i = 0usize;
    while i < n {
        let at = 4 * i;
        out.push(q[at].add(a.mul(q[at + 1].add(a.mul(q[at + 2].add(a.mul(q[at + 3])))))));
        i += 1;
    }
    out
}

pub fn fold_g_dual(q: &[G], a: G) -> Vec<G> {
    let qtr = quarter();
    let n = q.len() / 4;
    let mut out = Vec::with_capacity(n);
    let mut i = 0usize;
    while i < n {
        let at = 4 * i;
        out.push(
            q[at]
                .add(a.mul(q[at + 3].add(a.mul(q[at + 2].add(a.mul(q[at + 1]))))))
                .mul_m31(qtr),
        );
        i += 1;
    }
    out
}

pub fn fold_f_to_g_dual(q: &[F], a: G) -> Vec<G> {
    let qtr = quarter();
    let n = q.len() / 4;
    let mut out = Vec::with_capacity(n);
    let mut i = 0usize;
    while i < n {
        let at = 4 * i;
        let t1 = a.mul_f(q[at + 1]).add_f(q[at + 2]);
        let t2 = a.mul(t1).add_f(q[at + 3]);
        out.push(a.mul(t2).add_f(q[at]).mul_m31(qtr));
        i += 1;
    }
    out
}

pub fn encode_g(vals: &[G]) -> Vec<u8> {
    let mut out = Vec::with_capacity(40 * vals.len());
    let mut i = 0usize;
    while i < vals.len() {
        out.extend_from_slice(&vals[i].to_le_bytes());
        i += 1;
    }
    out
}

/// Wire form of a fold round: `c0, c1, c2, c3, c5, c6` (`c4` is implied by the claim).
pub fn round_bytes(c: &[G; 7]) -> Vec<u8> {
    encode_g(&[c[0], c[1], c[2], c[3], c[5], c[6]])
}
