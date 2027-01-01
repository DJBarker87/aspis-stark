//! Seeded version-2 prefix masking. The guard is for the fixed-tape
//! experiment in aspis-stark/ZK-DESIGN.md.
use crate::air::{build_helpers, concat, AirEvaluator, AirProveError, AirRandomness};
use crate::poly::{eq_table, eval_poly, lift, ood_basis, row_of, to_coeffs};
use crate::{Config, GuardInput, ProveError, ProveInput, ProverZk, SaltSeeds, F};
use aspis_stark::domain::{correction, doublem, line_node, mulm};
use aspis_stark::points::opening_point;
use aspis_stark::{field::ordinary_sample_f, Digest32};
use aspis_stark_air::{builder::Desc, Air};

// Each column has its own stream, including U,V and D. Base cells use
// coordinate zero of an exactly sampled quintic. Fail on counter exhaustion.
fn draw<H: Digest32>(hash: H, seed: &[u8; 32], col: usize, row: usize) -> Result<F, ProveError> {
    for i in 0..=u8::MAX {
        let b = hash.digest(&[
            b"ASPIS-STARK:PREFIX:2",
            seed,
            &[col as u8],
            &(row as u32).to_le_bytes(),
            &[i],
        ]);
        if crate::mask::below_limit(&b) {
            return Ok(ordinary_sample_f(&b));
        }
    }
    Err(ProveError::Rejected)
}

struct Mask {
    rows: usize,
    width: usize,
    coefficients: Vec<F>,
}

impl ProverZk for Mask {
    fn mask_sum(&self) -> F {
        let mut sum = F::ZERO;
        for p in self.coefficients.chunks_exact(self.width) {
            sum = sum.add(p[0]).add(eval_poly(p, F::ONE));
        }
        sum.mul(lift((self.rows / 2) as u32))
    }

    fn mask_at(&self, x: &[F]) -> F {
        self.coefficients
            .chunks_exact(self.width)
            .zip(x)
            .fold(F::ZERO, |s, (p, &v)| s.add(eval_poly(p, v)))
    }

    fn mask_weights(&self, alpha: &[F]) -> Vec<F> {
        let mut w = vec![F::ZERO; self.rows - self.coefficients.len()];
        for &x in alpha {
            let mut p = F::ONE;
            for _ in 0..self.width {
                w.push(p);
                p = p.mul(x);
            }
        }
        w
    }

    fn boundary_weights(&self) -> Vec<F> {
        vec![F::ZERO; self.rows]
    }

    fn guard(&self, inp: &GuardInput<'_>) -> Result<bool, ProveError> {
        let i = inp.cfg.base_cols + inp.cfg.c2_ext_cols - 2;
        let (u, v) = (inp.g[i], inp.g[i + 1]);
        if u.lo.mul(v.hi) == u.hi.mul(v.lo) {
            return Ok(false);
        }
        let r = ranks(inp, &self.mask_weights(inp.alpha), self.rows / 2 + 1);
        Ok(r.base == r.base_required && r.spare == r.spare_required)
    }
}

// Insert columns until the output space is spanned. For the M31 matrix
// all entries are embedded in F. Elimination stays in the prime subfield.
fn rank(cols: impl Iterator<Item = Vec<F>>, height: usize) -> usize {
    let mut basis = vec![Vec::<F>::new(); height];
    let mut rank = 0;
    for mut v in cols {
        for (i, pivot) in basis.iter_mut().enumerate() {
            let a = v[i];
            if a == F::ZERO {
                continue;
            }
            if pivot.is_empty() {
                let inv = a.try_inv().expect("nonzero pivot");
                for x in &mut v[i..] {
                    *x = x.mul(inv);
                }
                *pivot = v;
                rank += 1;
                if rank == height {
                    return rank;
                }
                break;
            }
            for (x, &p) in v[i..].iter_mut().zip(&pivot[i..]) {
                *x = x.sub(a.mul(p));
            }
        }
    }
    rank
}

#[derive(Debug)]
struct Ranks {
    base: usize,
    base_required: usize,
    spare: usize,
    spare_required: usize,
}

fn ranks(inp: &GuardInput<'_>, mask: &[F], free_start: usize) -> Ranks {
    let cfg = inp.cfg;
    let n = cfg.log_rows as usize;
    let rows = 1 << n;
    let spare_end = rows - n * (cfg.sumcheck_degree + 1);
    let mut ordinary = Vec::new();
    for &point in &cfg.points[..cfg.num_points] {
        let mut x = vec![F::ZERO; n];
        opening_point(point, inp.alpha, &mut x);
        ordinary.push(eq_table(&x));
    }
    let ood: Vec<_> = inp.ood.iter().map(|z| (ood_basis(z.x, n), z.y)).collect();
    let corr = correction(cfg.log_rows + cfg.log_blowup);
    let nodes: Vec<_> = inp
        .queries
        .iter()
        .map(|&u| {
            let mut t = line_node(u as usize, corr);
            let mut factors = Vec::with_capacity(n - 2);
            for _ in 2..n {
                factors.push(t);
                t = doublem(t);
            }
            factors
        })
        .collect();
    let s = ordinary.len() + ood.len();
    let base_required = 5 * (s + 1) + 4 * nodes.len();
    let spare_required = s + 4 * nodes.len();
    let column = |j: usize, base: bool| {
        let mut v = Vec::with_capacity(if base { base_required } else { spare_required });
        let mut push = |x: F| {
            if base {
                v.extend(x.0.map(lift));
            } else {
                v.push(x);
            }
        };
        let r = row_of(cfg, j);
        for a in &ordinary {
            push(a[r]);
        }
        for (b, y) in &ood {
            let x = b[j / 2];
            push(if j & 1 == 0 { x } else { x.mul(*y) });
        }
        if base {
            push(mask[j]);
        }
        // Before phi_inverse the fibre consists of four residue classes.
        for factors in &nodes {
            let mut term = 1;
            for (i, &t) in factors.iter().enumerate() {
                if (j >> (2 + i)) & 1 != 0 {
                    term = mulm(term, t);
                }
            }
            let mut block = [F::ZERO; 4];
            block[j & 3] = lift(term);
            v.extend(block);
        }
        v
    };
    // Start from the selected end so a full-rank run sees the mask row early.
    let free = (0..rows).rev().filter(|&j| row_of(cfg, j) >= free_start);
    let base = rank(free.map(|j| column(j, true)), base_required);
    let spare = rank((0..spare_end).map(|j| column(j, false)), spare_required);
    Ranks {
        base,
        base_required,
        spare,
        spare_required,
    }
}

#[allow(clippy::too_many_arguments)]
pub(crate) fn prove<H: Digest32 + Sync>(
    air: Air<'_>,
    desc: &Desc,
    cfg: &Config,
    public: &[&[u8]],
    base: &[Vec<u32>],
    c1_ext: &[Vec<F>],
    rnd: &AirRandomness<'_>,
    hash: H,
) -> Result<(Vec<u8>, crate::prove::Timings), AirProveError> {
    use AirProveError::{Description, Prove};
    let start = crate::portable::Instant::now();
    let AirRandomness::Seed(seed) = rnd else {
        return Err(Prove(ProveError::Config));
    };
    // The guard and the gate are defined only for the declared configuration.
    aspis_stark_air::validate(air.bytes).map_err(Description)?;
    let checked = aspis_stark_air::view(air.bytes).map_err(Description)?;
    aspis_stark_air::register::scope(&checked).map_err(Description)?;
    aspis_stark_air::register::scope_lanes(&checked).map_err(Description)?;
    let expected = crate::air::config_from_air(&checked, hash.digest(&[air.bytes]));
    if !checked.masked
        || *cfg != expected
        || *desc != aspis_stark_air::builder::decode(air.bytes).map_err(Description)?
    {
        return Err(Prove(ProveError::Config));
    }
    let air = checked;
    let pubs = concat(public);
    aspis_stark_air::eval::check_publics(&air, &pubs).map_err(Description)?;
    let rows = 1usize << cfg.log_rows;
    if !c1_ext.is_empty() || base.len() != cfg.base_cols || base.iter().any(|v| v.len() != rows) {
        return Err(Prove(ProveError::Shape));
    }
    if base.iter().flatten().any(|&v| v >= 0x7fff_ffff) {
        return Err(Prove(ProveError::NonCanonical));
    }
    let free = air.active_rows() + 1;
    let mut padded = base.to_vec();
    for (i, col) in padded.iter_mut().enumerate() {
        for (r, x) in col.iter_mut().enumerate().skip(free) {
            *x = draw(hash, seed, i, r).map_err(Prove)?.0[0];
        }
    }
    let d = (0..rows)
        .map(|r| draw(hash, seed, cfg.cols() - 1, r))
        .collect::<Result<Vec<_>, _>>()
        .map_err(Prove)?;
    let width = cfg.sumcheck_degree + 1;
    let mask = Mask {
        rows,
        width,
        coefficients: to_coeffs(cfg, &d)[rows - width * cfg.log_rows as usize..].to_vec(),
    };
    let c1 = [d];
    let builder = |pre: &[F]| {
        let mut ch = pre.to_vec();
        ch.resize(cfg.num_challenges(), F::ZERO);
        let mut c2 = if air.n_tables == 0 {
            vec![vec![F::ZERO; rows]; cfg.c2_ext_cols]
        } else {
            let base_f: Vec<_> = padded
                .iter()
                .map(|c| c.iter().copied().map(lift).collect())
                .collect();
            build_helpers(desc, air, &pubs, &base_f, &c1, cfg.c2_ext_cols, &ch)
        };
        for (i, col) in c2.iter_mut().enumerate() {
            let first = if i >= cfg.c2_ext_cols - 2 { 0 } else { free };
            for (r, x) in col.iter_mut().enumerate().skip(first) {
                *x = draw(hash, seed, cfg.base_cols + i, r)?;
            }
        }
        Ok(c2)
    };
    let input = ProveInput {
        cfg,
        public,
        eval: &AirEvaluator { air },
        base: &padded,
        c1_ext: &c1,
        c2: &builder,
        zk: Some(&mask),
        salts: SaltSeeds::from_seed(hash, seed),
        unchecked: false,
    };
    let (proof, mut timing) = crate::prove::prove_timed(&input, hash).map_err(Prove)?;
    timing.total = start.elapsed().as_secs_f64();
    Ok((proof, timing))
}

#[cfg(test)]
#[path = "prefix_tests.rs"]
mod tests;
