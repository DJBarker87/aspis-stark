//! Batched opening: the weight vector in coefficient order, the two four-to-one fold rounds,
//! and the final-sumcheck certificate.

use crate::poly::{eq_table, ood_basis, row_of};
use crate::prove::ProverZk;
use crate::{F, G, M31};
use aspis_stark::field::QuinticCirclePoint;
use aspis_stark::points::opening_point;
use aspis_stark::Config;

pub const QUARTER: u32 = 536_870_912;
pub const PERM: [usize; 4] = [0, 3, 2, 1];

#[inline(always)]
pub fn quarter() -> M31 {
    M31::new(QUARTER).unwrap()
}

/// Batching exponents: boundary `kappa^0`, claim set `p` `kappa^(1+p)`, OOD point `k`
/// `kappa^(1 + claim_sets + k)` (the convention of `aspis_stark::verify::batch_claim`;
/// see INTERFACE-QUESTIONS.md Q1).
pub const SET_EXPONENT_OFFSET: usize = 1;

pub fn kappa_powers(kappa: F, count: usize) -> Vec<F> {
    let mut out = Vec::with_capacity(count);
    let mut p = F::ONE;
    for _ in 0..count {
        out.push(p);
        p = p.mul(kappa);
    }
    out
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
    let size = 1usize << n;
    let kinds = SET_EXPONENT_OFFSET + cfg.claim_sets() + cfg.ood_points;
    let kp = kappa_powers(kappa, kinds);
    let mut w = vec![F::ZERO; size];
    let rows: Vec<usize> = (0..size).map(|j| row_of(cfg, j)).collect();
    let mut q = vec![F::ZERO; n];
    for p in 0..cfg.num_points {
        opening_point(cfg.points[p], alpha, &mut q);
        let eq = eq_table(&q);
        let k = kp[SET_EXPONENT_OFFSET + p];
        for j in 0..size {
            w[j] = w[j].add(eq[rows[j]].mul(k));
        }
    }
    if let Some(zk) = zk {
        let mw = zk.mask_weights(alpha);
        let k = kp[SET_EXPONENT_OFFSET + cfg.num_points];
        for j in 0..size {
            w[j] = w[j].add(mw[j].mul(k));
        }
        let bw = zk.boundary_weights();
        for j in 0..size {
            w[j] = w[j].add(bw[j]);
        }
    }
    for (k, pt) in z.iter().enumerate() {
        let basis = ood_basis(pt.x, n);
        let c = kp[SET_EXPONENT_OFFSET + cfg.claim_sets() + k];
        let cy = c.mul(pt.y);
        for (i, b) in basis.iter().enumerate() {
            w[2 * i] = w[2 * i].add(b.mul(c));
            w[2 * i + 1] = w[2 * i + 1].add(b.mul(cy));
        }
    }
    w
}

pub fn round_poly_gf(q: &[G], w: &[F]) -> [G; 7] {
    let mut c = [G::ZERO; 7];
    for d in 0..q.len() / 4 {
        for s in 0..4 {
            for t in 0..4 {
                c[s + PERM[t]] = c[s + PERM[t]].add(q[4 * d + s].mul_f(w[4 * d + t]));
            }
        }
    }
    c.map(|x| x.mul_m31(quarter()))
}

pub fn round_poly_gg(q: &[G], w: &[G]) -> [G; 7] {
    let mut c = [G::ZERO; 7];
    for d in 0..q.len() / 4 {
        for s in 0..4 {
            for t in 0..4 {
                c[s + PERM[t]] = c[s + PERM[t]].add(q[4 * d + s].mul(w[4 * d + t]));
            }
        }
    }
    c.map(|x| x.mul_m31(quarter()))
}

pub fn fold_g(q: &[G], a: G) -> Vec<G> {
    (0..q.len() / 4)
        .map(|i| {
            let at = 4 * i;
            q[at].add(a.mul(q[at + 1].add(a.mul(q[at + 2].add(a.mul(q[at + 3]))))))
        })
        .collect()
}

pub fn fold_g_dual(q: &[G], a: G) -> Vec<G> {
    (0..q.len() / 4)
        .map(|i| {
            let at = 4 * i;
            q[at].add(a.mul(q[at + 3].add(a.mul(q[at + 2].add(a.mul(q[at + 1])))))).mul_m31(quarter())
        })
        .collect()
}

pub fn fold_f_to_g_dual(q: &[F], a: G) -> Vec<G> {
    (0..q.len() / 4)
        .map(|i| {
            let at = 4 * i;
            let t1 = a.mul_f(q[at + 1]).add_f(q[at + 2]);
            let t2 = a.mul(t1).add_f(q[at + 3]);
            a.mul(t2).add_f(q[at]).mul_m31(quarter())
        })
        .collect()
}

pub fn encode_g(vals: &[G]) -> Vec<u8> {
    let mut out = Vec::with_capacity(40 * vals.len());
    for v in vals {
        out.extend_from_slice(&v.to_le_bytes());
    }
    out
}

/// Wire form of a fold round: `c0, c1, c2, c3, c5, c6` (`c4` is implied by the claim).
pub fn round_bytes(c: &[G; 7]) -> Vec<u8> {
    encode_g(&[c[0], c[1], c[2], c[3], c[5], c[6]])
}
