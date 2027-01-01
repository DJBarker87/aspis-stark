//! Final opening weights (V2 `PointWeightsF5W24::at_table_g`), generic in the
//! opening points, the OOD points, `log_rows` and the digit permutation `tau`.

use crate::config::{Config, RowOffset, MAX_LOG_ROWS, MAX_OOD, MAX_POINTS};
use crate::error::Error;
use crate::evaluator::ZkWeights;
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

impl PointWeights {
    #[inline(never)]
    pub fn new(cfg: &Config, z: &[QuinticCirclePoint]) -> Result<Self, Error> {
        let levels = cfg.digits();
        let npts = cfg.ood_points;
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
        let n = cfg.log_rows as usize;
        // Batching exponents (the protocol, as in `verify::batch_claim`, in both modes):
        // boundary kappa^0, claim set p kappa^(1+p), OOD point k kappa^(1+claim_sets+k).
        let zk_off = 1;
        let kpow = powers_f(kappa, cfg.kinds())?;
        let mut m = [[F::ZERO; 4]; 4];
        if cfg.zk.is_some() {
            zk.accumulate(cfg, &mut m, alpha, eq, kpow[1 + cfg.num_points]);
        }

        // Out-of-domain points.
        let pairs = cfg.digits() - 2;
        let levels = self.levels;
        let wf = &self.wide_factors;
        let mut k = 0;
        while k < cfg.ood_points {
            let base = 4 * levels * k;
            let mut prod_f = F::ONE;
            let mut d = 0;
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
            let sc = prod_f.mul(kpow[zk_off + cfg.claim_sets() + k]);
            let u1 = wf[base + 1];
            let u2 = wf[base + 2];
            let u3 = wf[base + 3];
            let sv = [sc, sc.mul(wf[base + 5]), sc.mul(wf[base + 6]), sc.mul(wf[base + 7])];
            let mut v = 0;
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

        let a = powers_g4(fold[0]);
        let b = powers_g4(fold[1]);
        let a1 = a[PERM[1]];
        let a2 = a[PERM[2]];
        let a3 = a[PERM[3]];
        let mut r_row = [G::ZERO; 4];
        let mut v = 0;
        while v < 4 {
            let mut dg = DenseDotGF::new();
            dg.push(a1, m[1][v]);
            dg.push(a2, m[2][v]);
            dg.push(a3, m[3][v]);
            r_row[v] = dg.finish().add_f(m[0][v]);
            v += 1;
        }
        let mut total = r_row[0]
            .add(r_row[1].mul(b[PERM[1]]))
            .add(r_row[2].mul(b[PERM[2]]))
            .add(r_row[3].mul(b[PERM[3]]));

        // Opening points: eq(q, row) in the fold basis. A point `Xor(m)` whose mask avoids the
        // fold digits shares the fold factors of `points[0] = Current` and the prefix of its
        // r-weight product.
        let nr = cfg.final_rounds();
        let fold_bits: u32 = (3u32 << (2 * cfg.tau[0] as u32)) | (3u32 << (2 * cfg.tau[1] as u32));
        let mut w0 = [F::ZERO; MAX_LOG_ROWS as usize];
        let mut prefix0 = [F::ZERO; MAX_LOG_ROWS as usize];
        let mut sc0 = F::ZERO;
        let mut q = [F::ZERO; MAX_LOG_ROWS as usize];
        let mut p = 0;
        while p < cfg.num_points {
            let offset = cfg.points[p];
            opening_point(offset, alpha, &mut q[..n]);
            let kp = kpow[zk_off + p];
            let shared = match offset {
                RowOffset::Xor(mask) => p > 0 && mask & fold_bits == 0,
                _ => false,
            };
            if shared {
                let mask = match offset {
                    RowOffset::Xor(mask) => mask,
                    _ => 0,
                };
                let mut product = F::ONE;
                let mut started = false;
                let mut i = 0;
                while i < nr {
                    let bit = 2 * cfg.tau[2 + i / 2] as u32 + (i % 2) as u32;
                    let flipped = (mask >> bit) & 1 != 0;
                    if !started {
                        if flipped {
                            product = if i == 0 { F::ONE.sub(w0[0]) } else { prefix0[i - 1].mul(F::ONE.sub(w0[i])) };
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
                let mut i = 0;
                while i < nr {
                    let x = q[n - 1 - 2 * cfg.tau[2 + i / 2] as usize - i % 2];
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
                    let s0 = scale_g(&q[..n], cfg.tau[0] as usize, &a);
                    let s1 = scale_g(&q[..n], cfg.tau[1] as usize, &b);
                    total = total.add(s0.mul(s1).mul_f(product.mul(kp)));
                }
            }
            p += 1;
        }
        // The Current point (and every point sharing its fold factors).
        opening_point(RowOffset::Current, alpha, &mut q[..n]);
        let s0 = scale_g(&q[..n], cfg.tau[0] as usize, &a);
        let s1 = scale_g(&q[..n], cfg.tau[1] as usize, &b);
        total = total.add(s0.mul(s1).mul_f(sc0));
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
