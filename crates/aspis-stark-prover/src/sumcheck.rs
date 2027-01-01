//! The semantic transcript rows and the zerocheck sumcheck prover.
//!
//! The summand is the verifier's own constraint value `C(x)`: at every point `x` the prover
//! gathers the multilinear column evaluations at the opening points of `x` and calls the
//! same [`ConstraintEvaluator`] the verifier calls at `alpha`. With ZK the summand is
//! `mask(x) + zeta C(x)`.

use crate::poly::{eq_table, eval_poly, interpolate, mle_at, par_ranges};
use crate::prove::{ProveError, ProverZk};
use crate::F;
use aspis_stark::Digest32;
use aspis_stark::field::ordinary_sample_f;
use aspis_stark::points::opening_point;
use aspis_stark::{Config, ConstraintEvaluator, RowOffset};

/// Frames a semantic record `tag || u32le(size) || payload`.
pub fn record(tag: u8, payload: &[u8]) -> Vec<u8> {
    let mut out = Vec::with_capacity(5 + payload.len());
    out.push(tag);
    out.extend_from_slice(&(payload.len() as u32).to_le_bytes());
    out.extend_from_slice(payload);
    out
}

/// Semantic transcript writer (V2 `absorb_sample`).
pub struct SemanticWriter<H: Digest32> {
    pub hash: H,
    pub state: [u8; 32],
    pub bytes: Vec<u8>,
}

impl<H: Digest32> SemanticWriter<H> {
    /// Absorbs the record of `row`, appends it, and returns the row sample.
    pub fn row(&mut self, row: usize, tag: u8, payload: &[u8]) -> F {
        let framed = record(tag, payload);
        let absorbed = self.hash.digest(&[&self.state, &[0, 0xa0 + row as u8], &framed]);
        let block = self.hash.digest(&[&absorbed, &[1]]);
        self.state = self.hash.digest(&[&absorbed, &[2]]);
        self.bytes.extend_from_slice(&framed);
        ordinary_sample_f(&block)
    }
}

/// Claims of every column at every opening point of `x`, point-major.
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

/// Runs the `n` sumcheck rounds. Returns `(alpha, final running value)`.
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
    // One folded table set per distinct xor mask (Current has mask 0).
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
        let bit = n - 1 - round; // row bit of this coordinate
        let mut values = vec![F::ZERO; deg + 1];
        // Line value of a table at `t`: `tab[b] + t * (tab[half + b] - tab[b])`, or with the
        // halves exchanged for a flipped coordinate (xor masks).
        let flips: Vec<bool> = masks.iter().map(|&m| (m >> bit) & 1 == 1).collect();
        let mask_pos: Vec<usize> = (0..cfg.num_points)
            .map(|p| match cfg.points[p] {
                RowOffset::Next => usize::MAX,
                o => masks.iter().position(|&v| v == xor_mask(o)).unwrap(),
            })
            .collect();
        for t in 0..=deg {
            let tf = F([t as u32, 0, 0, 0, 0]);
            // The successor of (prefix, t, 1..1) is (prefix', 1 - t, 0..0): only the rows whose
            // low `remaining` bits are zero carry weight.
            let carried: Vec<F> = {
                let mut xlast: Vec<F> = prefix.clone();
                xlast.push(tf);
                xlast.extend(core::iter::repeat(F::ONE).take(remaining));
                let mut q = vec![F::ZERO; n];
                opening_point(RowOffset::Next, &xlast, &mut q);
                debug_assert!(q[round + 1..].iter().all(|v| *v == F::ZERO));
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
                        x[round + 1 + j] = if (b >> (remaining - 1 - j)) & 1 == 1 { F::ONE } else { F::ZERO };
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
                    let c = eval.evaluate(cfg, public, &claims, &x, challenges).map_err(|_| ProveError::Evaluator)?;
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
        // g(0) + g(1) must equal the running claim.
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
                    let folded: Vec<F> = (0..half).map(|b| tab[b].add(rr.mul(tab[half + b].sub(tab[b])))).collect();
                    *tab = folded;
                }
            }
        }
    }
    Ok((prefix, running))
}
