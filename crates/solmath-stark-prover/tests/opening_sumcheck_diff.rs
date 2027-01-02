//! Verbatim-oracle differential tests for `opening.rs` and `sumcheck.rs`.

mod common;

#[cfg(test)]
#[allow(dead_code, clippy::all)]
mod oracle {
    use solmath_stark::field::QuinticCirclePoint;
    use solmath_stark::points::opening_point;
    use solmath_stark::{Config, ConstraintEvaluator, Digest32, RowOffset};
    use solmath_stark_prover::opening::{kappa_powers, quarter, PERM, SET_EXPONENT_OFFSET};
    use solmath_stark_prover::poly::{eq_table, eval_poly, interpolate, mle_at, ood_basis, par_ranges, row_of};
    use solmath_stark_prover::prove::{ProveError, ProverZk};
    use solmath_stark_prover::sumcheck::SemanticWriter;
    use solmath_stark_prover::{F, G};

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
                q[at]
                    .add(a.mul(q[at + 3].add(a.mul(q[at + 2].add(a.mul(q[at + 1]))))))
                    .mul_m31(quarter())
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

    pub fn claims_at(cfg: &Config, cols: &[Vec<F>], x: &[F]) -> Vec<F> {
        let mut out = Vec::with_capacity(cfg.num_points * cols.len());
        let mut q = vec![F::ZERO; x.len()];
        for p in 0..cfg.num_points {
            opening_point(cfg.points[p], x, &mut q);
            let eq = eq_table(&q);
            for c in cols {
                out.push(mle_at(c, &eq));
            }
        }
        out
    }

    fn xor_mask(o: RowOffset) -> u32 {
        match o {
            RowOffset::Xor(m) => m,
            _ => 0,
        }
    }

    pub fn prove_rounds<H: Digest32, E: ConstraintEvaluator + Sync>(
        cfg: &Config,
        public: &[&[u8]],
        eval: &E,
        challenges: &[F],
        cols: &[Vec<F>],
        zk: Option<&(dyn ProverZk + Sync)>,
        initial: F,
        w: &mut SemanticWriter<H>,
        first_row: usize,
        unchecked: bool,
    ) -> Result<(Vec<F>, F), ProveError> {
        let n = cfg.log_rows as usize;
        let deg = cfg.sumcheck_degree;
        let ncols = cols.len();
        let zeta = *challenges.last().unwrap_or(&F::ZERO);
        let mut masks: Vec<u32> = vec![0];
        for p in 0..cfg.num_points {
            if let RowOffset::Xor(m) = cfg.points[p] {
                if !masks.contains(&m) {
                    masks.push(m);
                }
            }
        }
        let mut tables: Vec<Vec<Vec<F>>> = masks.iter().map(|_| cols.to_vec()).collect();
        let mut prefix: Vec<F> = Vec::with_capacity(n);
        let mut running = initial;
        for round in 0..n {
            let remaining = n - 1 - round;
            let half = 1usize << remaining;
            let bit = n - 1 - round;
            let mut values = vec![F::ZERO; deg + 1];
            let flips: Vec<bool> = masks.iter().map(|&m| (m >> bit) & 1 == 1).collect();
            let mask_pos: Vec<usize> = (0..cfg.num_points)
                .map(|p| match cfg.points[p] {
                    RowOffset::Next => usize::MAX,
                    o => masks.iter().position(|&v| v == xor_mask(o)).unwrap(),
                })
                .collect();
            for t in 0..=deg {
                let tf = F([t as u32, 0, 0, 0, 0]);
                let carried: Vec<F> = {
                    let mut xlast: Vec<F> = prefix.clone();
                    xlast.push(tf);
                    xlast.extend(core::iter::repeat(F::ONE).take(remaining));
                    let mut q = vec![F::ZERO; n];
                    opening_point(RowOffset::Next, &xlast, &mut q);
                    let eq = eq_table(&q[..round + 1]);
                    let parts = par_ranges(ncols, |lo, hi| {
                        (lo..hi)
                            .map(|c| {
                                let col = &cols[c];
                                let mut acc = F::ZERO;
                                for (k, e) in eq.iter().enumerate() {
                                    acc = acc.add(e.mul(col[k << remaining]));
                                }
                                acc
                            })
                            .collect::<Vec<F>>()
                    });
                    parts.into_iter().flatten().collect()
                };
                let tables = &tables;
                let flips = &flips;
                let carried = &carried;
                let mask_pos = &mask_pos;
                let prefix = &prefix;
                let parts = par_ranges(half, |lo, hi| -> Result<F, ProveError> {
                    let mut sum = F::ZERO;
                    let mut claims = vec![F::ZERO; cfg.num_points * ncols];
                    let mut x = vec![F::ZERO; n];
                    x[..round].copy_from_slice(prefix);
                    x[round] = tf;
                    for b in lo..hi {
                        for j in 0..remaining {
                            x[round + 1 + j] =
                                if (b >> (remaining - 1 - j)) & 1 == 1 { F::ONE } else { F::ZERO };
                        }
                        for p in 0..cfg.num_points {
                            let dst = &mut claims[p * ncols..(p + 1) * ncols];
                            let (mi, bb) = match cfg.points[p] {
                                RowOffset::Next => {
                                    if b + 1 < half {
                                        (0, b + 1)
                                    } else {
                                        dst.copy_from_slice(carried);
                                        continue;
                                    }
                                }
                                o => (mask_pos[p], b ^ (xor_mask(o) as usize & (half - 1))),
                            };
                            let (lo_i, hi_i) = if flips[mi] { (half + bb, bb) } else { (bb, half + bb) };
                            for c in 0..ncols {
                                let tab = &tables[mi][c];
                                dst[c] = tab[lo_i].add(tf.mul(tab[hi_i].sub(tab[lo_i])));
                            }
                        }
                        let c = eval
                            .evaluate(cfg, public, &claims, &x, challenges)
                            .map_err(|_| ProveError::Evaluator)?;
                        let v = match zk {
                            Some(z) => z.mask_at(&x).add(zeta.mul(c)),
                            None => c,
                        };
                        sum = sum.add(v);
                    }
                    Ok(sum)
                });
                let mut sum = F::ZERO;
                for p in parts {
                    sum = sum.add(p?);
                }
                values[t] = sum;
            }
            let poly = interpolate(&values);
            let mut boundary = poly[0];
            for c in &poly {
                boundary = boundary.add(*c);
            }
            if boundary != running && !unchecked {
                return Err(ProveError::Unsatisfied { round });
            }
            let mut payload = Vec::with_capacity(deg * 20);
            payload.extend_from_slice(&poly[0].to_le_bytes());
            for c in &poly[2..] {
                payload.extend_from_slice(&c.to_le_bytes());
            }
            let r = w.row(first_row + round, 2, &payload);
            running = eval_poly(&poly, r);
            prefix.push(r);
            if round + 1 < n {
                for (mi, &m) in masks.iter().enumerate() {
                    let flip = (m >> bit) & 1 == 1;
                    let rr = if flip { F::ONE.sub(r) } else { r };
                    for tab in tables[mi].iter_mut() {
                        let folded: Vec<F> =
                            (0..half).map(|b| tab[b].add(rr.mul(tab[half + b].sub(tab[b])))).collect();
                        *tab = folded;
                    }
                }
            }
        }
        Ok((prefix, running))
    }
}

use solmath_stark::field::QuinticCirclePoint;
use solmath_stark_prover::demo::{fib_trace, pub_bytes};
use solmath_stark_prover::opening::{
    fold_f_to_g_dual, fold_g, fold_g_dual, materialize_weights, materialize_weights_typed,
    round_poly_gf, round_poly_gg,
};
use solmath_stark_prover::poly::lift;
use solmath_stark_prover::prove::ProverZk;
use solmath_stark_prover::sumcheck::{claims_at, prove_rounds, SemanticWriter};
use solmath_stark_prover::{Sha256, F, G};
use common::{fib_config, FibEval, NullZk};

fn rand_f(rng: &mut u64) -> F {
    let mut limbs = [0u32; 5];
    for l in &mut limbs {
        *rng ^= *rng << 13;
        *rng ^= *rng >> 7;
        *rng ^= *rng << 17;
        *l = (*rng as u32) % 0x7fff_ffff;
    }
    F(limbs)
}

fn rand_g(rng: &mut u64) -> G {
    G::new(rand_f(rng), rand_f(rng))
}

#[test]
fn opening_and_sumcheck_differential_oracle() {
    let mut rng = 0xf00d_cafe_dead_beefu64;

    // 1. opening: round_poly_gf, round_poly_gg, fold_g, fold_g_dual, fold_f_to_g_dual
    for len in [4usize, 16, 64] {
        let qg: Vec<G> = (0..len).map(|_| rand_g(&mut rng)).collect();
        let wf: Vec<F> = (0..len).map(|_| rand_f(&mut rng)).collect();
        let wg: Vec<G> = (0..len).map(|_| rand_g(&mut rng)).collect();
        let a = rand_g(&mut rng);
        assert_eq!(round_poly_gf(&qg, &wf), oracle::round_poly_gf(&qg, &wf));
        assert_eq!(round_poly_gg(&qg, &wg), oracle::round_poly_gg(&qg, &wg));
        assert_eq!(fold_g(&qg, a), oracle::fold_g(&qg, a));
        assert_eq!(fold_g_dual(&qg, a), oracle::fold_g_dual(&qg, a));
        assert_eq!(fold_f_to_g_dual(&wf, a), oracle::fold_f_to_g_dual(&wf, a));
    }

    // 2. materialize_weights (dyn + typed) and claims_at
    for zk in [false, true] {
        let cfg = fib_config(6, 2, 8, zk);
        let n = cfg.log_rows as usize;
        let alpha: Vec<F> = (0..n).map(|_| rand_f(&mut rng)).collect();
        let z: Vec<QuinticCirclePoint> = (0..cfg.ood_points)
            .map(|_| QuinticCirclePoint {
                x: rand_f(&mut rng),
                y: rand_f(&mut rng),
            })
            .collect();
        let kappa = rand_f(&mut rng);
        let nz = NullZk(n);
        let zk_opt: Option<&(dyn ProverZk + Sync)> = if zk { Some(&nz) } else { None };
        let w_got = materialize_weights(&cfg, &alpha, &z, kappa, zk_opt);
        let w_want = oracle::materialize_weights(&cfg, &alpha, &z, kappa, zk_opt);
        assert_eq!(w_got, w_want);
        let w_typed = materialize_weights_typed(&cfg, &alpha, &z, kappa, if zk { Some(&nz) } else { None });
        assert_eq!(w_typed, w_want);

        let cols: Vec<Vec<F>> = (0..3)
            .map(|_| (0..1usize << n).map(|_| rand_f(&mut rng)).collect())
            .collect();
        assert_eq!(claims_at(&cfg, &cols, &alpha), oracle::claims_at(&cfg, &cols, &alpha));
    }

    // 3. prove_rounds: valid + tampered trace (Unsatisfied error) with and without ZK
    for zk in [false, true] {
        let cfg = fib_config(6, 2, 8, zk);
        let (trace, pv) = fib_trace(6, 1, 1);
        let pb = pub_bytes(&pv);
        let public: [&[u8]; 1] = [&pb];
        let mut cols: Vec<Vec<F>> = trace
            .iter()
            .map(|c| c.iter().map(|&v| lift(v)).collect())
            .collect();
        cols.push(vec![F::ZERO; 64]);
        let ch: Vec<F> = (0..cfg.pre_c2_challenges + cfg.post_c2_challenges)
            .map(|_| rand_f(&mut rng))
            .collect();
        let nz = NullZk(6);
        let zk_opt: Option<&(dyn ProverZk + Sync)> = if zk { Some(&nz) } else { None };

        for tamper in [false, true] {
            let mut c2 = cols.clone();
            if tamper {
                c2[0][13] = c2[0][13].add(F::ONE);
            }
            let mut w_got = SemanticWriter {
                hash: Sha256,
                state: [0x11u8; 32],
                bytes: Vec::new(),
            };
            let mut w_want = SemanticWriter {
                hash: Sha256,
                state: [0x11u8; 32],
                bytes: Vec::new(),
            };
            let r_got = prove_rounds(&cfg, &public, &FibEval, &ch, &c2, zk_opt, F::ZERO, &mut w_got, 6, false);
            let r_want = oracle::prove_rounds(&cfg, &public, &FibEval, &ch, &c2, zk_opt, F::ZERO, &mut w_want, 6, false);
            assert_eq!(r_got, r_want, "zk={zk} tamper={tamper}");
            assert_eq!(w_got.state, w_want.state);
            assert_eq!(w_got.bytes, w_want.bytes);
        }
    }
}
