//! Final opening weights (V2 `PointWeightsF5W24::at_table_g`), generic in the
//! opening points, the OOD points, `log_rows` and the digit permutation `tau`.

use crate::config::{Config, ConfigMeta, RowOffset, MAX_LOG_ROWS, MAX_OOD, MAX_POINTS};
use crate::error::Error;
use crate::evaluator::{ZkWeights, ZkWeightsMeta};
use crate::field::{double_x_f, DenseDot, DenseDotGF, QuinticCirclePoint, F, G, M31};
use crate::heap::filled;
use crate::points::opening_point;
use alloc::vec::Vec;

/// `1/4` in M31.
pub const QUARTER: u32 = 536_870_912;
/// Fold-position permutation of the powers of a fold challenge.
pub const PERM: [usize; 4] = [0, 3, 2, 1];

#[inline(always)]
pub fn m31(x: u32) -> M31 {
    match M31::new(x) {
        Some(v) => v,
        None => M31::ZERO,
    }
}

#[inline(always)]
pub fn powers_g4(x: G) -> [G; 4] {
    let x2 = x.mul(x);
    [G::ONE, x, x2, x2.mul(x)]
}

/// `kpow[k] = kappa^k` for `k < count`.
pub fn powers_f(x: F, count: usize) -> Result<Vec<F>, Error> {
    let mut out = filled(count, F::ZERO)?;
    let mut p = F::ONE;
    let mut i = 0;
    while i < count {
        out[i] = p;
        i += 1;
        if i == count {
            break;
        }
        p = if i == 1 { x } else { p.mul(x) };
    }
    Ok(out)
}

/// Per-OOD-point circle factors: `levels = log_rows / 2` groups of four,
/// level 0 `[1, y, x, xy]`, level `d >= 1` `[1, x_d, y_d, x_d y_d]` along the doubling chain.
pub struct PointWeights {
    pub wide_factors: Vec<F>,
    levels: usize,
}

#[inline(never)]
fn accumulate_ood_weights(
    wf: &[F],
    levels: usize,
    ood_points: usize,
    pairs: usize,
    kpow_ood: &[F],
    digits: &[[F; 4]],
    m: &mut [[F; 4]; 4],
) {
    let mut k = 0usize;
    while k < ood_points {
        let base = 4 * levels * k;
        let mut prod_f = F::ONE;
        let mut d = 0usize;
        while d < pairs {
            let off = base + 4 * (d + 2);
            let mut dd = DenseDot::new();
            dd.push(digits[d][1], wf[off + 1]);
            dd.push(digits[d][2], wf[off + 2]);
            dd.push(digits[d][3], wf[off + 3]);
            let dot = digits[d][0].add(dd.finish());
            prod_f = if d == 0 { dot } else { prod_f.mul(dot) };
            d += 1;
        }
        let sc = prod_f.mul(kpow_ood[k]);
        let u1 = wf[base + 1];
        let u2 = wf[base + 2];
        let u3 = wf[base + 3];
        let sv = [sc, sc.mul(wf[base + 5]), sc.mul(wf[base + 6]), sc.mul(wf[base + 7])];
        let mut v = 0usize;
        while v < 4 {
            let t = sv[v];
            m[0][v] = m[0][v].add(t);
            m[1][v] = m[1][v].add(u1.mul(t));
            m[2][v] = m[2][v].add(u2.mul(t));
            m[3][v] = m[3][v].add(u3.mul(t));
            v += 1;
        }
        k += 1;
    }
}

#[inline(never)]
fn combine_fold_matrix(m: &[[F; 4]; 4], a: &[G; 4], b: &[G; 4]) -> G {
    let a1 = a[PERM[1]];
    let a2 = a[PERM[2]];
    let a3 = a[PERM[3]];
    let mut r_row = [G::ZERO; 4];
    let mut v = 0usize;
    while v < 4 {
        let mut dg = DenseDotGF::new();
        dg.push(a1, m[1][v]);
        dg.push(a2, m[2][v]);
        dg.push(a3, m[3][v]);
        r_row[v] = dg.finish().add_f(m[0][v]);
        v += 1;
    }
    r_row[0]
        .add(r_row[1].mul(b[PERM[1]]))
        .add(r_row[2].mul(b[PERM[2]]))
        .add(r_row[3].mul(b[PERM[3]]))
}

#[inline(never)]
fn accumulate_opening_points(
    meta: &ConfigMeta,
    alpha: &[F],
    r: &[F],
    kpow_pts: &[F],
    a: &[G; 4],
    b: &[G; 4],
    mut total: G,
) -> G {
    let n = meta.log_rows as usize;
    let nr = meta.final_rounds();
    let fold_bits: u32 = (3u32 << (2 * meta.tau[0] as u32)) | (3u32 << (2 * meta.tau[1] as u32));
    let mut w0 = [F::ZERO; MAX_LOG_ROWS as usize];
    let mut prefix0 = [F::ZERO; MAX_LOG_ROWS as usize];
    let mut sc0 = F::ZERO;
    let mut q = [F::ZERO; MAX_LOG_ROWS as usize];
    let mut p = 0usize;
    while p < meta.num_points {
        let offset = meta.point(p);
        opening_point(offset, alpha, &mut q[..n]);
        let kp = kpow_pts[p];
        let shared = match offset {
            RowOffset::Xor(mask) => p > 0 && (mask & fold_bits) == 0,
            RowOffset::Current | RowOffset::Next => false,
        };
        if shared {
            let mask = match offset {
                RowOffset::Xor(mask) => mask,
                RowOffset::Current | RowOffset::Next => 0,
            };
            let mut product = F::ONE;
            let mut started = false;
            let mut i = 0usize;
            while i < nr {
                let bit = 2 * meta.tau[2 + i / 2] as u32 + (i % 2) as u32;
                let flipped = (mask >> bit) & 1 != 0;
                if !started {
                    if flipped {
                        product = if i == 0 {
                            F::ONE.sub(w0[0])
                        } else {
                            prefix0[i - 1].mul(F::ONE.sub(w0[i]))
                        };
                        started = true;
                    }
                } else {
                    product = product.mul(if flipped { F::ONE.sub(w0[i]) } else { w0[i] });
                }
                i += 1;
            }
            if !started {
                product = prefix0[nr - 1];
            }
            sc0 = sc0.add(product.mul(kp));
        } else {
            let mut product = F::ONE;
            let mut i = 0usize;
            while i < nr {
                let x = q[n - 1 - 2 * meta.tau[2 + i / 2] as usize - i % 2];
                let weight = F::ONE.sub(r[i]).add(x.mul(r[i].add(r[i]).sub(F::ONE)));
                if p == 0 {
                    w0[i] = weight;
                }
                product = if i == 0 { weight } else { product.mul(weight) };
                if p == 0 {
                    prefix0[i] = product;
                }
                i += 1;
            }
            if p == 0 {
                sc0 = product.mul(kp);
            } else {
                let s0 = scale_g(&q[..n], meta.tau[0] as usize, a);
                let s1 = scale_g(&q[..n], meta.tau[1] as usize, b);
                total = total.add(s0.mul(s1).mul_f(product.mul(kp)));
            }
        }
        p += 1;
    }
    // The Current point (and every point sharing its fold factors).
    opening_point(RowOffset::Current, alpha, &mut q[..n]);
    let s0 = scale_g(&q[..n], meta.tau[0] as usize, a);
    let s1 = scale_g(&q[..n], meta.tau[1] as usize, b);
    total.add(s0.mul(s1).mul_f(sc0))
}

impl PointWeights {
    #[inline(never)]
    pub fn new_raw(levels: usize, npts: usize, z: &[QuinticCirclePoint]) -> Result<Self, Error> {
        let mut wf = filled(npts * 4 * levels, F::ZERO)?;
        let mut k = 0;
        while k < npts {
            let base = 4 * levels * k;
            wf[base] = F::ONE;
            wf[base + 1] = z[k].y;
            wf[base + 2] = z[k].x;
            wf[base + 3] = z[k].x.mul(z[k].y);
            let mut x = double_x_f(z[k].x);
            let mut d = 1;
            while d < levels {
                let y = double_x_f(x);
                let off = base + 4 * d;
                wf[off] = F::ONE;
                wf[off + 1] = x;
                wf[off + 2] = y;
                wf[off + 3] = x.mul(y);
                x = double_x_f(y);
                d += 1;
            }
            k += 1;
        }
        Ok(Self { wide_factors: wf, levels })
    }

    #[inline(never)]
    pub fn new(cfg: &Config, z: &[QuinticCirclePoint]) -> Result<Self, Error> {
        Self::new_raw(cfg.digits(), cfg.ood_points, z)
    }

    /// The combined weight of every batching kind at the final point `(fold, r)` (borrow-free).
    #[inline(never)]
    pub fn at_table_g_meta<Z: ZkWeightsMeta>(
        &self,
        meta: &ConfigMeta,
        zk: &Z,
        alpha: &[F],
        fold: [G; 2],
        kappa: F,
        r: &[F],
        eq: &[F],
        digits: &[[F; 4]],
    ) -> Result<G, Error> {
        let zk_off = 1usize;
        let kpow = powers_f(kappa, meta.kinds())?;
        let mut m = [[F::ZERO; 4]; 4];
        if meta.zk.is_some() {
            zk.accumulate_meta(meta, &mut m, alpha, eq, kpow[1 + meta.num_points]);
        }
        let ood_start = zk_off + meta.claim_sets();
        accumulate_ood_weights(
            &self.wide_factors,
            self.levels,
            meta.ood_points,
            meta.digits() - 2,
            &kpow[ood_start..ood_start + meta.ood_points],
            digits,
            &mut m,
        );
        let a = powers_g4(fold[0]);
        let b = powers_g4(fold[1]);
        let total = combine_fold_matrix(&m, &a, &b);
        let total = accumulate_opening_points(
            meta,
            alpha,
            r,
            &kpow[zk_off..zk_off + meta.num_points],
            &a,
            &b,
            total,
        );
        let q2 = m31(crate::domain::mulm(QUARTER, QUARTER));
        let _ = MAX_OOD + MAX_POINTS;
        Ok(total.mul_m31(q2))
    }

    /// The combined weight of every batching kind at the final point `(fold, r)`.
    #[inline(never)]
    pub fn at_table_g<Z: ZkWeights>(
        &self,
        cfg: &Config,
        zk: &Z,
        alpha: &[F],
        fold: [G; 2],
        kappa: F,
        r: &[F],
        eq: &[F],
        digits: &[[F; 4]],
    ) -> Result<G, Error> {
        let meta = cfg.meta();
        let zk_off = 1usize;
        let kpow = powers_f(kappa, meta.kinds())?;
        let mut m = [[F::ZERO; 4]; 4];
        if meta.zk.is_some() {
            zk.accumulate(cfg, &mut m, alpha, eq, kpow[1 + meta.num_points]);
        }
        let ood_start = zk_off + meta.claim_sets();
        accumulate_ood_weights(
            &self.wide_factors,
            self.levels,
            meta.ood_points,
            meta.digits() - 2,
            &kpow[ood_start..ood_start + meta.ood_points],
            digits,
            &mut m,
        );
        let a = powers_g4(fold[0]);
        let b = powers_g4(fold[1]);
        let total = combine_fold_matrix(&m, &a, &b);
        let total = accumulate_opening_points(
            &meta,
            alpha,
            r,
            &kpow[zk_off..zk_off + meta.num_points],
            &a,
            &b,
            total,
        );
        let q2 = m31(crate::domain::mulm(QUARTER, QUARTER));
        let _ = MAX_OOD + MAX_POINTS;
        Ok(total.mul_m31(q2))
    }
}

#[inline(always)]
fn scale_g(q: &[F], tau_d: usize, p: &[G; 4]) -> G {
    let n = q.len();
    let x = q[n - 1 - 2 * tau_d];
    let y = q[n - 2 - 2 * tau_d];
    let lo = p[3].sub_f(F::ONE).mul_f_add(x, G::ONE);
    let hi = p[1].sub(p[2]).mul_f_add(x, p[2]);
    hi.sub(lo).mul_f_add(y, lo)
}
