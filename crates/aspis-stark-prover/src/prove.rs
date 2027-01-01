//! The prover pipeline.

use crate::commit::{commit_fibres, commit_folded, fibre_leaf, folded_leaf, salt_at, ChannelLanes, Tree, C1_TAG, C2_TAG};
use crate::opening::{
    encode_g, fold_f_to_g_dual, fold_g, fold_g_dual, materialize_weights, round_bytes, round_poly_gf, round_poly_gg,
};
use crate::poly::{lift, mulm, ood_basis, ood_eval, par_ranges, to_coeffs, Domain};
use crate::sumcheck::{claims_at, prove_rounds, record, SemanticWriter};
use crate::{F, G, M31};
use aspis_stark::Digest32;
use aspis_stark::domain::{correction, doublem, fibre_point, line_node};
use aspis_stark::field::QuinticCirclePoint;
use aspis_stark::fold::{checked_geometry, finish_relation_round_g, joint_base_g, line_sums_and_cubic_g, projected, ROW_CLAIMS, ROW_ROUND};
use aspis_stark::layout::Layout;
use aspis_stark::transcript::{sample_ood, Transcript};
use aspis_stark::weights::powers_f;
use aspis_stark::{Config, ConstraintEvaluator};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ProveError {
    /// The configuration fails `Config::validate`.
    Config,
    /// A trace column has the wrong number of rows, or there are too few or too many columns.
    Shape,
    /// A base-column value is not a canonical M31 element.
    NonCanonical,
    /// The constraint evaluator returned an error at some point.
    Evaluator,
    /// The summand does not sum to the initial claim over the Boolean cube: the trace does
    /// not satisfy the constraints (reported at the first round whose boundary sum fails).
    Unsatisfied { round: usize },
    /// The final sumcheck value differs from the constraint value at `alpha`.
    FinalCheck,
    /// The query sampler ran out of draws, or a transcript value is out of range.
    Transcript,
    /// Terminal publication error. Includes prefix guard and sampler failures.
    Guard,
    /// A multiproof does not fit its slot.
    Slot,
    /// Building the C2 columns failed.
    Helpers,
    /// This attempt cannot be published: the OOD sampler found no admissible points within
    /// `ood_max_attempts`, or the circuit's guard (`ProverZk::guard`) fired. A caller retries
    /// with fresh randomness ([`prove_retrying`]).
    Rejected,
}

/// What a circuit's publication guard sees: the transcript values of the attempt once the
/// queries are drawn.
pub struct GuardInput<'a> {
    pub cfg: &'a Config<'a>,
    /// Sumcheck point.
    pub alpha: &'a [F],
    /// Out-of-domain points.
    pub ood: &'a [QuinticCirclePoint],
    /// Batched relation weights (coefficient order, `kappa` applied).
    pub weights: &'a [F],
    /// Column batching coefficients.
    pub g: &'a [G],
    /// The two fold challenges.
    pub fold: [G; 2],
    pub queries: &'a [u32],
}

/// Runs `attempt` with the seed of attempt 0, 1, ... until it does not return
/// [`ProveError::Rejected`], at most `max_attempts` times. Attempt 0 uses `master`; attempt
/// `k > 0` uses `H(retry_domain || master || [k])` (the V2 schedule with
/// `retry_domain = "UNPROVED:V2:F5W24:RETRY"`, eight attempts). The proof carries no attempt
/// index: a retried proof is an ordinary proof made from other randomness. Returns the
/// result and the attempt index.
pub fn prove_retrying<H: Digest32, R>(
    hash: H,
    master: &[u8; 32],
    retry_domain: &[u8],
    max_attempts: u8,
    mut attempt: impl FnMut(&[u8; 32]) -> Result<R, ProveError>,
) -> Result<(R, u8), ProveError> {
    for k in 0..max_attempts {
        let seed = if k == 0 { *master } else { hash.digest(&[retry_domain, master, &[k]]) };
        match attempt(&seed) {
            Err(ProveError::Rejected) => continue,
            r => return r.map(|v| (v, k)),
        }
    }
    Err(ProveError::Rejected)
}

/// Prover mask and boundary functionals paired with the verifier weights.
pub trait ProverZk {
    /// The sum of the mask polynomial over the Boolean cube (the initial sumcheck claim).
    fn mask_sum(&self) -> F;
    /// The mask polynomial at `x`.
    fn mask_at(&self, x: &[F]) -> F;
    /// The mask claim as a linear functional of the coefficients (coefficient order).
    fn mask_weights(&self, alpha: &[F]) -> Vec<F>;
    /// The boundary (inactive-row) functional, coefficient order.
    fn boundary_weights(&self) -> Vec<F>;
    /// Publication guard, checked after the queries are drawn: `Ok(false)` makes the prover
    /// return [`ProveError::Rejected`] (configuration 1 runs the V2 rank guard here).
    fn guard(&self, _inp: &GuardInput<'_>) -> Result<bool, ProveError> {
        Ok(true)
    }
}

/// Seeds of the per-leaf salts of the three trees.
#[derive(Clone, Copy, Debug)]
pub struct SaltSeeds {
    pub c1: [u8; 32],
    pub c2: [u8; 32],
    pub folded: [u8; 32],
}

impl SaltSeeds {
    /// Salt seeds derived from a 32-byte prover seed.
    pub fn from_seed<H: Digest32>(hash: H, seed: &[u8; 32]) -> SaltSeeds {
        let d = |tag: u8| hash.digest(&[b"ASPIS-STARK:PROVER:LEAF-SALTS", seed, &[tag]]);
        SaltSeeds { c1: d(C1_TAG), c2: d(C2_TAG), folded: d(crate::commit::FOLDED_TAG) }
    }
}

/// Builds the C2 (extension) columns from the challenges drawn before the C2 root.
pub type C2Builder<'a> = dyn Fn(&[F]) -> Result<Vec<Vec<F>>, ProveError> + Sync + 'a;

pub struct ProveInput<'a, E: ConstraintEvaluator + Sync> {
    pub cfg: &'a Config<'a>,
    pub public: &'a [&'a [u8]],
    pub eval: &'a E,
    /// `cfg.base_cols` columns of `2^n` canonical M31 values (row order).
    pub base: &'a [Vec<u32>],
    /// `cfg.c1_ext_cols` extension columns committed in C1 (row order).
    pub c1_ext: &'a [Vec<F>],
    /// Produces `cfg.c2_ext_cols` extension columns (row order).
    pub c2: &'a C2Builder<'a>,
    pub zk: Option<&'a (dyn ProverZk + Sync)>,
    pub salts: SaltSeeds,
    /// Skip the prover's own satisfaction checks and write a proof regardless (negative tests).
    pub unchecked: bool,
}

/// Timing of the prover phases (seconds), for the performance report.
#[derive(Clone, Debug, Default)]
pub struct Timings {
    pub commit_c1: f64,
    pub commit_c2: f64,
    pub sumcheck: f64,
    pub opening: f64,
    pub total: f64,
}

fn f_lanes(cols: &[Vec<F>]) -> Vec<Vec<u32>> {
    let mut out = Vec::new();
    for c in cols {
        for l in 0..5 {
            out.push(c.iter().map(|v| v.0[l]).collect());
        }
    }
    out
}

fn inv(x: u32) -> u32 {
    M31::new(x).and_then(|v| v.try_inv()).map(|v| v.get()).unwrap_or(0)
}

/// Geometry hints: inverses of the fibre point coordinates, the two line nodes and `z`.
pub fn geometry_hints(cfg: &Config, queries: &[u32]) -> Vec<u8> {
    let corr = correction(cfg.log_rows + cfg.log_blowup);
    let mut out = Vec::with_capacity(20 * queries.len());
    for &q in queries {
        let u = q as usize;
        let (cx, cy) = fibre_point(u, corr);
        let lx = line_node(u / 4 * 4, corr);
        let ly = line_node(u / 4 * 4 + 3, corr);
        let z = doublem(lx);
        for v in [cx, cy, lx, ly, z] {
            out.extend_from_slice(&inv(v).to_le_bytes());
        }
    }
    out
}

fn distinct_sorted(v: impl Iterator<Item = u32>) -> Vec<u32> {
    let mut out: Vec<u32> = v.collect();
    out.sort_unstable();
    out.dedup();
    out
}

/// Produces one proof with the given salts.
pub fn prove<H: Digest32 + Sync, E: ConstraintEvaluator + Sync>(inp: &ProveInput<'_, E>, hash: H) -> Result<Vec<u8>, ProveError> {
    prove_timed(inp, hash).map(|(p, _)| p)
}

pub fn prove_timed<H: Digest32 + Sync, E: ConstraintEvaluator + Sync>(
    inp: &ProveInput<'_, E>,
    hash: H,
) -> Result<(Vec<u8>, Timings), ProveError> {
    inp.cfg.validate().map_err(|_| ProveError::Config)?;
    prove_inner(inp, hash)
}

/// [`prove_timed`] without `Config::validate`, for measuring the prover at sizes the
/// verifier core does not admit (`log_rows + log_blowup > 23`). The core rejects such
/// proofs at its own `validate`.
pub fn prove_timed_beyond_limits<H: Digest32 + Sync, E: ConstraintEvaluator + Sync>(
    inp: &ProveInput<'_, E>,
    hash: H,
) -> Result<(Vec<u8>, Timings), ProveError> {
    prove_inner(inp, hash)
}

fn prove_inner<H: Digest32 + Sync, E: ConstraintEvaluator + Sync>(
    inp: &ProveInput<'_, E>,
    hash: H,
) -> Result<(Vec<u8>, Timings), ProveError> {
    let t_all = crate::portable::Instant::now();
    let mut tm = Timings::default();
    let cfg = inp.cfg;
    if cfg.zk.is_some() != inp.zk.is_some() {
        return Err(ProveError::Config);
    }
    let n = cfg.log_rows as usize;
    let rows = 1usize << n;
    let lay = Layout::new(cfg);
    let ncols = cfg.cols();
    if inp.base.len() != cfg.base_cols || inp.c1_ext.len() != cfg.c1_ext_cols {
        return Err(ProveError::Shape);
    }
    for c in inp.base {
        if c.len() != rows {
            return Err(ProveError::Shape);
        }
        if c.iter().any(|&v| v >= 0x7fff_ffff) {
            return Err(ProveError::NonCanonical);
        }
    }
    for c in inp.c1_ext {
        if c.len() != rows {
            return Err(ProveError::Shape);
        }
    }

    // C1: base columns then the C1 extension columns.
    let t0 = crate::portable::Instant::now();
    let dom = Domain::new(cfg);
    let base_coeffs: Vec<Vec<u32>> = inp.base.iter().map(|c| to_coeffs(cfg, c)).collect();
    let c1e_coeffs: Vec<Vec<F>> = inp.c1_ext.iter().map(|c| to_coeffs(cfg, c)).collect();
    let mut c1_lane_coeffs = base_coeffs.clone();
    c1_lane_coeffs.extend(f_lanes(&c1e_coeffs));
    let c1_lanes = ChannelLanes::new(&c1_lane_coeffs);
    drop(c1_lane_coeffs);
    let c1_tree = commit_fibres(hash, &dom, &c1_lanes, C1_TAG, &inp.salts.c1);
    let c1_root = c1_tree.root();
    tm.commit_c1 = t0.elapsed().as_secs_f64();

    // Semantic rows up to and including the C2 root.
    let state = aspis_stark::semantic::seed(cfg, inp.public, &c1_root, hash).map_err(|_| ProveError::Config)?;
    let mut w = SemanticWriter { hash, state, bytes: Vec::with_capacity(lay.semantic_bytes) };
    w.bytes.extend_from_slice(&c1_root);
    let nch = cfg.num_challenges();
    let mut challenges = Vec::with_capacity(nch);
    for row in 0..cfg.pre_c2_challenges {
        challenges.push(w.row(row, 0, &[]));
    }
    let t0 = crate::portable::Instant::now();
    let c2_cols = (inp.c2)(&challenges)?;
    if c2_cols.len() != cfg.c2_ext_cols || c2_cols.iter().any(|c| c.len() != rows) {
        return Err(ProveError::Shape);
    }
    let c2_coeffs: Vec<Vec<F>> = c2_cols.iter().map(|c| to_coeffs(cfg, c)).collect();
    let c2_lanes = ChannelLanes::new(&f_lanes(&c2_coeffs));
    let c2_tree = commit_fibres(hash, &dom, &c2_lanes, C2_TAG, &inp.salts.c2);
    let c2_root = c2_tree.root();
    tm.commit_c2 = t0.elapsed().as_secs_f64();
    challenges.push(w.row(cfg.pre_c2_challenges, 1, &c2_root));
    for row in cfg.pre_c2_challenges + 1..lay.first_round_row {
        let s = if cfg.zk.is_some() && row + 1 == lay.first_round_row {
            w.row(row, 2, &inp.zk.unwrap().mask_sum().to_le_bytes())
        } else {
            w.row(row, 0, &[])
        };
        challenges.push(s);
    }

    // Columns in claim order as rows over F.
    let mut cols: Vec<Vec<F>> = inp.base.iter().map(|c| c.iter().map(|&v| lift(v)).collect()).collect();
    cols.extend(c2_cols.iter().cloned());
    cols.extend(inp.c1_ext.iter().cloned());
    let mut coeffs: Vec<Vec<F>> = base_coeffs.iter().map(|c| c.iter().map(|&v| lift(v)).collect()).collect();
    coeffs.extend(c2_coeffs.iter().cloned());
    coeffs.extend(c1e_coeffs.iter().cloned());

    let t0 = crate::portable::Instant::now();
    let initial = match inp.zk {
        Some(z) => z.mask_sum(),
        None => F::ZERO,
    };
    let (alpha, fin) = prove_rounds(cfg, inp.public, inp.eval, &challenges, &cols, inp.zk, initial, &mut w, lay.first_round_row, inp.unchecked)?;
    let mut values = claims_at(cfg, &cols, &alpha);
    let c = inp.eval.evaluate(cfg, inp.public, &values, &alpha, &challenges).map_err(|_| ProveError::Evaluator)?;
    let mut mask_claims = Vec::new();
    if let Some(zk) = inp.zk {
        let mw = zk.mask_weights(&alpha);
        for col in &coeffs {
            let mut acc = F::ZERO;
            for (a, b) in col.iter().zip(&mw) {
                acc = acc.add(a.mul(*b));
            }
            mask_claims.push(acc);
        }
    }
    let expected = match cfg.zk {
        Some(z) => mask_claims[z.mask_col].add(challenges[nch - 1].mul(c)),
        None => c,
    };
    if fin != expected && !inp.unchecked {
        return Err(ProveError::FinalCheck);
    }
    values.extend(mask_claims);
    drop(cols);
    tm.sumcheck = t0.elapsed().as_secs_f64();

    let t0 = crate::portable::Instant::now();
    let mut payload = Vec::with_capacity(values.len() * 20);
    for v in &values {
        payload.extend_from_slice(&v.to_le_bytes());
    }
    let rec = record(3, &payload);
    let mut z = vec![QuinticCirclePoint { x: F::ZERO, y: F::ZERO }; aspis_stark::config::MAX_OOD];
    let state3 = sample_ood(cfg, w.state, lay.claims_row as u8, &rec, hash, &mut z).ok_or(ProveError::Rejected)?;
    z.truncate(cfg.ood_points);
    w.bytes.extend_from_slice(&rec);
    debug_assert_eq!(w.bytes.len(), lay.semantic_bytes);

    // OOD evaluations, point-major.
    let mut ood_bytes = Vec::with_capacity(cfg.ood_points * ncols * 20);
    for pt in &z {
        let basis = ood_basis(pt.x, n);
        let vals = par_ranges(ncols, |lo, hi| (lo..hi).map(|c| ood_eval(&coeffs[c], &basis, pt.y)).collect::<Vec<_>>());
        for v in vals.into_iter().flatten() {
            ood_bytes.extend_from_slice(&v.to_le_bytes());
        }
    }

    let mut t = Transcript::new(hash, state3, cfg.opening_domain, cfg.variant);
    let g = t.sample_affine_g(30, &ood_bytes, ncols).map_err(|_| ProveError::Transcript)?;
    // Batched coefficient vector.
    let q: Vec<G> = {
        let parts = par_ranges(rows, |lo, hi| {
            (lo..hi)
                .map(|j| {
                    let mut acc = G::new(coeffs[0][j], F::ZERO);
                    for c in 1..ncols {
                        acc = acc.add(g[c].mul_f(coeffs[c][j]));
                    }
                    acc
                })
                .collect::<Vec<_>>()
        });
        parts.into_iter().flatten().collect()
    };
    drop(coeffs);
    let boundary_bytes: Vec<u8> = match inp.zk {
        Some(zk) => {
            let bw = zk.boundary_weights();
            let mut acc = G::ZERO;
            for (a, b) in q.iter().zip(&bw) {
                acc = acc.add(a.mul_f(*b));
            }
            acc.to_le_bytes().to_vec()
        }
        None => Vec::new(),
    };
    let kappa = t.scalar_f(31, &boundary_bytes, false);
    let weights = materialize_weights(cfg, &alpha, &z, kappa, inp.zk);
    let claim = {
        let mut acc = G::ZERO;
        for (a, b) in q.iter().zip(&weights) {
            acc = acc.add(a.mul_f(*b));
        }
        acc
    };
    let r0 = round_poly_gf(&q, &weights);
    let r0_bytes = round_bytes(&r0);
    let a0 = t.scalar_g(32, &r0_bytes, false);
    let q1 = fold_g(&q, a0);
    let w1 = fold_f_to_g_dual(&weights, a0);
    drop(q);
    let q1_lanes: Vec<Vec<u32>> = (0..10)
        .map(|li| q1.iter().map(|v| if li < 5 { v.lo.0[li] } else { v.hi.0[li - 5] }).collect())
        .collect();
    let folded_tree = commit_folded(hash, &dom, &q1_lanes, &inp.salts.folded);
    let folded_root = folded_tree.root();
    let r1 = round_poly_gg(&q1, &w1);
    let mut p33 = folded_root.to_vec();
    p33.extend_from_slice(&round_bytes(&r1));
    let a1 = t.scalar_g(33, &p33, false);
    let fin_msg = fold_g(&q1, a1);
    let relation0 = fold_g_dual(&w1, a1);
    let final_bytes = encode_g(&fin_msg);
    let queries = t.queries(cfg, 34, &final_bytes).map_err(|_| ProveError::Transcript)?;
    let rho = t.scalar_f(35, &[], false);
    if let Some(zk) = inp.zk {
        let gi = GuardInput { cfg, alpha: &alpha, ood: &z, weights: &weights, g: &g, fold: [a0, a1], queries: &queries };
        if !zk.guard(&gi)? {
            return Err(ProveError::Rejected);
        }
    }
    drop(weights);

    // Proof prefix through the openings.
    let mut proof = Vec::with_capacity(lay.proof_bytes);
    proof.extend_from_slice(&cfg.magic);
    proof.push(cfg.variant);
    proof.extend_from_slice(&[0u8; 7]);
    proof.extend_from_slice(&w.bytes);
    proof.extend_from_slice(&ood_bytes);
    proof.extend_from_slice(&boundary_bytes);
    proof.extend_from_slice(&r0_bytes);
    proof.extend_from_slice(&p33);
    proof.extend_from_slice(&final_bytes);
    debug_assert_eq!(proof.len(), lay.off_openings);
    for &qu in &queries {
        let u = qu as usize;
        proof.extend_from_slice(&fibre_leaf(&dom, &c1_lanes, u));
        proof.extend_from_slice(&fibre_leaf(&dom, &c2_lanes, u));
        proof.extend_from_slice(&salt_at(hash, &inp.salts.c1, u));
        proof.extend_from_slice(&salt_at(hash, &inp.salts.c2, u));
        proof.extend_from_slice(&folded_leaf(&dom, &q1_lanes, u / 4));
        proof.extend_from_slice(&salt_at(hash, &inp.salts.folded, u / 4));
    }
    debug_assert_eq!(proof.len(), lay.off_nodes);
    let ci = distinct_sorted(queries.iter().copied());
    let fi = distinct_sorted(queries.iter().map(|&u| u >> 2));
    let slots: [(&Tree, &Vec<u32>); 3] = [(&c1_tree, &ci), (&c2_tree, &ci), (&folded_tree, &fi)];
    for (i, (tree, ix)) in slots.iter().enumerate() {
        let mp = tree.multiproof(ix);
        let cap = 32 * cfg.slot_nodes[i];
        if mp.len() > cap {
            return Err(ProveError::Slot);
        }
        proof.extend_from_slice(&mp);
        proof.resize(proof.len() + cap - mp.len(), 0);
    }
    debug_assert_eq!(proof.len(), lay.off_certificate);
    let cert_at = proof.len();
    proof.resize(lay.proof_bytes, 0);
    let hints = geometry_hints(cfg, &queries);
    proof[lay.off_geometry..].copy_from_slice(&hints);

    // Final sumcheck certificate (the verifier's replay of the folds gives claim1 and rhs2).
    let geo = checked_geometry(cfg, &queries, &hints).map_err(|_| ProveError::Transcript)?;
    let wq = powers_f(rho, cfg.queries).map_err(|_| ProveError::Transcript)?;
    let openings = &proof[lay.off_openings..lay.off_nodes];
    let proj = projected(&wq, &geo).map_err(|_| ProveError::Transcript)?;
    let merged = joint_base_g(cfg, &lay, openings, &g, &proj.circle).map_err(|_| ProveError::Transcript)?;
    let (_lhs1, _rhs1, rhs2) = line_sums_and_cubic_g(&lay, openings, &queries, &geo, &wq, &proj.line, [a0, a1], merged).map_err(|_| ProveError::Transcript)?;
    let claim0 = finish_relation_round_g(&proof[lay.off_round0..lay.off_folded_root], a0, claim);
    let claim1 = finish_relation_round_g(&proof[lay.off_round1..lay.off_final], a1, claim0);
    let fl = cfg.final_len();
    let nb = cfg.final_rounds();
    let mut query = vec![F::ZERO; fl];
    for i in 0..cfg.queries {
        let zq = geo.line_z[i];
        let mut node = doublem(zq);
        let mut basis = vec![1u32; fl];
        let mut width = 1usize;
        for _ in 0..nb {
            for j in 0..width {
                basis[width + j] = mulm(basis[j], node);
            }
            node = doublem(node);
            width *= 2;
        }
        for j in 0..fl {
            query[j] = query[j].add(wq[i].mul_m31(M31::new(basis[j]).unwrap()));
        }
    }
    let mut cb = [0u8; 80];
    cb[..40].copy_from_slice(&claim1.to_le_bytes());
    cb[40..].copy_from_slice(&rhs2.to_le_bytes());
    let lambda = t.scalar_f(ROW_CLAIMS, &cb, false);
    let mut fv: Vec<G> = fin_msg;
    let mut uv: Vec<G> = relation0.iter().zip(&query).map(|(r, qv)| r.add_f(lambda.mul(*qv))).collect();
    let half = M31::new(1 << 30).unwrap();
    let mut cert = Vec::with_capacity(80 * nb);
    for b in 0..nb {
        let m = fv.len() / 2;
        let (mut s0, mut s1, mut s2) = (G::ZERO, G::ZERO, G::ZERO);
        for i in 0..m {
            s0 = s0.add(fv[2 * i].mul(uv[2 * i]));
            s1 = s1.add(fv[2 * i + 1].mul(uv[2 * i + 1]));
            let f2 = fv[2 * i + 1].double().sub(fv[2 * i]);
            let u2 = uv[2 * i + 1].double().sub(uv[2 * i]);
            s2 = s2.add(f2.mul(u2));
        }
        let c2 = s2.sub(s1).sub(s1).add(s0).mul_m31(half);
        cert.extend_from_slice(&s0.to_le_bytes());
        cert.extend_from_slice(&c2.to_le_bytes());
        let r = t.scalar_f(ROW_ROUND + b as u8, &cert[80 * b..80 * b + 80], false);
        fv = (0..m).map(|i| fv[2 * i].add(fv[2 * i + 1].sub(fv[2 * i]).mul_f(r))).collect();
        uv = (0..m).map(|i| uv[2 * i].add(uv[2 * i + 1].sub(uv[2 * i]).mul_f(r))).collect();
    }
    proof[cert_at..cert_at + cert.len()].copy_from_slice(&cert);
    tm.opening = t0.elapsed().as_secs_f64();
    tm.total = t_all.elapsed().as_secs_f64();
    Ok((proof, tm))
}
