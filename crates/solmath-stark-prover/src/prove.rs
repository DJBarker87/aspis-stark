//! The prover pipeline.

use crate::commit::{
    commit_fibres, commit_folded, fibre_leaf, folded_leaf, salt_at, ChannelLanes, Tree, C1_TAG,
    C2_TAG,
};
use crate::opening::{
    encode_g, fold_f_to_g_dual, fold_g, fold_g_dual, materialize_weights_typed, round_bytes,
    round_poly_gf, round_poly_gg,
};
use crate::poly::{lift, mulm, ood_basis, ood_eval, par_ranges, to_coeffs_raw, Domain};
use crate::sumcheck::{
    claims_at, prove_rounds_typed, record, DynZkRef, FlatEvaluator, SemanticWriter, SliceEval,
};
use crate::{F, G, M31};
use solmath_stark::config::MAX_DIGITS;
use solmath_stark::domain::{correction, doublem, fibre_point, line_node};
use solmath_stark::field::QuinticCirclePoint;
use solmath_stark::fold::{
    checked_geometry, finish_relation_round_g, joint_base_g, line_sums_and_cubic_g, projected,
    ROW_CLAIMS, ROW_ROUND,
};
use solmath_stark::layout::Layout;
use solmath_stark::transcript::{sample_ood, Transcript};
use solmath_stark::weights::powers_f;
use solmath_stark::{AirBinding, Config, ConstraintEvaluator, Digest32};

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

fn seen_contains_seed(seen: &[[u8; 32]], seed: &[u8; 32]) -> bool {
    let mut found = false;
    let mut i = 0usize;
    while i < seen.len() && !found {
        if seen[i] == *seed {
            found = true;
        }
        i += 1;
    }
    found
}

fn derive_retry_seed<H: Digest32>(
    hash: H,
    master: &[u8; 32],
    retry_domain: &[u8],
    k: u8,
) -> [u8; 32] {
    if k == 0 {
        *master
    } else {
        let kb = [k];
        hash.digest(&[retry_domain, master, &kb])
    }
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
    let mut seen: Vec<[u8; 32]> = Vec::with_capacity(max_attempts as usize);
    let mut k = 0u8;
    let mut done = false;
    let mut out: Result<(R, u8), ProveError> = Err(ProveError::Rejected);
    while k < max_attempts && !done {
        let seed = derive_retry_seed(hash, master, retry_domain, k);
        debug_assert!(!seen_contains_seed(&seen, &seed), "prove_retrying produced duplicate seed");
        if seen_contains_seed(&seen, &seed) {
            out = Err(ProveError::Config);
            done = true;
        } else {
            seen.push(seed);
            match attempt(&seed) {
                Err(ProveError::Rejected) => {
                    k += 1;
                }
                Ok(v) => {
                    out = Ok((v, k));
                    done = true;
                }
                Err(e) => {
                    out = Err(e);
                    done = true;
                }
            }
        }
    }
    out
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

fn salt_seed_for<H: Digest32>(hash: H, seed: &[u8; 32], tag: u8) -> [u8; 32] {
    let tb = [tag];
    hash.digest(&[b"ASPIS-STARK:PROVER:LEAF-SALTS", seed, &tb])
}

impl SaltSeeds {
    /// Salt seeds derived from a 32-byte prover seed.
    pub fn from_seed<H: Digest32>(hash: H, seed: &[u8; 32]) -> SaltSeeds {
        SaltSeeds {
            c1: salt_seed_for(hash, seed, C1_TAG),
            c2: salt_seed_for(hash, seed, C2_TAG),
            folded: salt_seed_for(hash, seed, crate::commit::FOLDED_TAG),
        }
    }
}

/// Static trait for building C2 (extension) columns from the challenges drawn before the C2 root.
pub trait BuildC2 {
    fn build_c2(&self, challenges: &[F]) -> Result<Vec<Vec<F>>, ProveError>;
}

/// Builds the C2 (extension) columns from the challenges drawn before the C2 root.
pub type C2Builder<'a> = dyn Fn(&[F]) -> Result<Vec<Vec<F>>, ProveError> + Sync + 'a;

struct DynC2<'a>(&'a C2Builder<'a>);

impl BuildC2 for DynC2<'_> {
    fn build_c2(&self, challenges: &[F]) -> Result<Vec<Vec<F>>, ProveError> {
        (self.0)(challenges)
    }
}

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

/// Static-generic prover input without `dyn` trait objects or `&[&[u8]]` nested borrows.
pub struct TypedProveInput<'a, E: FlatEvaluator + Sync, C2: BuildC2, Z: ProverZk + Sync> {
    pub cfg: &'a Config<'a>,
    pub public: &'a [u8],
    pub eval: &'a E,
    pub base: &'a [Vec<u32>],
    pub c1_ext: &'a [Vec<F>],
    pub c2: &'a C2,
    pub zk: Option<&'a Z>,
    pub salts: SaltSeeds,
    pub unchecked: bool,
}

/// Local timing of the prover phases (seconds), for benchmarking and diagnostics.
///
/// Timings are not part of the proof and should not be published alongside it:
/// execution time can reveal whether a masked proof retried after a guard failure.
#[derive(Clone, Debug, Default)]
pub struct Timings {
    pub commit_c1: f64,
    pub commit_c2: f64,
    pub sumcheck: f64,
    pub opening: f64,
    pub total: f64,
}

fn extract_f_lane(col: &[F], l: usize) -> Vec<u32> {
    let mut out = Vec::with_capacity(col.len());
    let mut i = 0usize;
    while i < col.len() {
        out.push(col[i].0[l]);
        i += 1;
    }
    out
}

fn push_f_lanes(col: &[F], out: &mut Vec<Vec<u32>>) {
    let mut l = 0usize;
    while l < 5 {
        out.push(extract_f_lane(col, l));
        l += 1;
    }
}

fn f_lanes(cols: &[Vec<F>]) -> Vec<Vec<u32>> {
    let mut out = Vec::with_capacity(5 * cols.len());
    let mut i = 0usize;
    while i < cols.len() {
        push_f_lanes(&cols[i], &mut out);
        i += 1;
    }
    out
}

fn inv(x: u32) -> u32 {
    match M31::new(x) {
        Some(v) => match v.try_inv() {
            Some(iv) => iv.get(),
            None => 0,
        },
        None => 0,
    }
}

fn geometry_hints_raw(log_domain: u32, queries: &[u32]) -> Vec<u8> {
    let corr = correction(log_domain);
    let mut out = Vec::with_capacity(20 * queries.len());
    let mut i = 0usize;
    while i < queries.len() {
        let u = queries[i] as usize;
        let (cx, cy) = fibre_point(u, corr);
        let lx = line_node(u / 4 * 4, corr);
        let ly = line_node(u / 4 * 4 + 3, corr);
        let z = doublem(lx);
        out.extend_from_slice(&inv(cx).to_le_bytes());
        out.extend_from_slice(&inv(cy).to_le_bytes());
        out.extend_from_slice(&inv(lx).to_le_bytes());
        out.extend_from_slice(&inv(ly).to_le_bytes());
        out.extend_from_slice(&inv(z).to_le_bytes());
        i += 1;
    }
    out
}

/// Geometry hints: inverses of the fibre point coordinates, the two line nodes and `z`.
pub fn geometry_hints(cfg: &Config, queries: &[u32]) -> Vec<u8> {
    geometry_hints_raw(cfg.log_rows + cfg.log_blowup, queries)
}

fn insert_at_u32_loop(a: &mut [u32], val: u32, mut j: usize) {
    let mut done = false;
    while !done {
        if j > 0 {
            let prev = a[j - 1];
            if prev > val {
                a[j] = prev;
                j -= 1;
            } else {
                a[j] = val;
                done = true;
            }
        } else {
            a[j] = val;
            done = true;
        }
    }
}

fn insert_at_u32(a: &mut [u32], i: usize) {
    let val = a[i];
    insert_at_u32_loop(a, val, i);
}

fn insertion_sort_u32(a: &mut [u32]) {
    let n = a.len();
    let mut i = 1usize;
    while i < n {
        if a[i - 1] > a[i] {
            insert_at_u32(a, i);
        }
        i += 1;
    }
}

fn distinct_sorted_u32(src: &[u32], shift: u32) -> Vec<u32> {
    let mut tmp = Vec::with_capacity(src.len());
    let mut i = 0usize;
    while i < src.len() {
        tmp.push(src[i] >> shift);
        i += 1;
    }
    insertion_sort_u32(&mut tmp);
    let mut out = Vec::with_capacity(tmp.len());
    let mut j = 0usize;
    while j < tmp.len() {
        if out.is_empty() || out[out.len() - 1] != tmp[j] {
            out.push(tmp[j]);
        }
        j += 1;
    }
    out
}

fn check_base_col_canonical(col: &[u32]) -> bool {
    let mut ok = true;
    let mut i = 0usize;
    while i < col.len() && ok {
        if col[i] >= 0x7fff_ffff {
            ok = false;
        }
        i += 1;
    }
    ok
}

fn validate_base_cols(base: &[Vec<u32>], rows: usize) -> Result<(), ProveError> {
    let mut err: Option<ProveError> = None;
    let mut i = 0usize;
    while i < base.len() && err.is_none() {
        if base[i].len() != rows {
            err = Some(ProveError::Shape);
        } else if !check_base_col_canonical(&base[i]) {
            err = Some(ProveError::NonCanonical);
        }
        i += 1;
    }
    match err {
        Some(e) => Err(e),
        None => Ok(()),
    }
}

fn validate_ext_cols(cols: &[Vec<F>], rows: usize) -> Result<(), ProveError> {
    let mut ok = true;
    let mut i = 0usize;
    while i < cols.len() && ok {
        if cols[i].len() != rows {
            ok = false;
        }
        i += 1;
    }
    if ok {
        Ok(())
    } else {
        Err(ProveError::Shape)
    }
}

fn to_coeffs_u32_all(digits: usize, tau: &[u8; MAX_DIGITS], cols: &[Vec<u32>]) -> Vec<Vec<u32>> {
    let mut out = Vec::with_capacity(cols.len());
    let mut i = 0usize;
    while i < cols.len() {
        out.push(to_coeffs_raw(digits, tau, &cols[i]));
        i += 1;
    }
    out
}

fn to_coeffs_f_all(digits: usize, tau: &[u8; MAX_DIGITS], cols: &[Vec<F>]) -> Vec<Vec<F>> {
    let mut out = Vec::with_capacity(cols.len());
    let mut i = 0usize;
    while i < cols.len() {
        out.push(to_coeffs_raw(digits, tau, &cols[i]));
        i += 1;
    }
    out
}

fn extend_vec_u32_cols(dst: &mut Vec<Vec<u32>>, src: &[Vec<u32>]) {
    let mut i = 0usize;
    while i < src.len() {
        dst.push(src[i].clone());
        i += 1;
    }
}

fn lift_u32_col(col: &[u32]) -> Vec<F> {
    let mut out = Vec::with_capacity(col.len());
    let mut i = 0usize;
    while i < col.len() {
        out.push(lift(col[i]));
        i += 1;
    }
    out
}

fn build_f_cols(base: &[Vec<u32>], c2: &[Vec<F>], c1_ext: &[Vec<F>]) -> Vec<Vec<F>> {
    let mut out = Vec::with_capacity(base.len() + c2.len() + c1_ext.len());
    let mut i = 0usize;
    while i < base.len() {
        out.push(lift_u32_col(&base[i]));
        i += 1;
    }
    let mut j = 0usize;
    while j < c2.len() {
        out.push(c2[j].clone());
        j += 1;
    }
    let mut k = 0usize;
    while k < c1_ext.len() {
        out.push(c1_ext[k].clone());
        k += 1;
    }
    out
}

fn semantic_seed_parts<H: Digest32>(
    seed_domain: &[u8],
    air_binding: AirBinding,
    public: &[u8],
    c1_root: &[u8; 32],
    hash: H,
) -> Result<[u8; 32], ProveError> {
    if seed_domain.len() > 160 {
        return Err(ProveError::Config);
    }
    let mut hdr = Vec::with_capacity(seed_domain.len() + 37);
    hdr.extend_from_slice(seed_domain);
    match air_binding {
        AirBinding::None => {
            hdr.push(0);
        }
        AirBinding::Hash(h) => {
            hdr.push(1);
            hdr.extend_from_slice(&h);
        }
    }
    hdr.extend_from_slice(&(public.len() as u32).to_le_bytes());
    Ok(hash.digest(&[&hdr, public, c1_root]))
}

fn semantic_seed_flat<H: Digest32>(
    cfg: &Config,
    public: &[u8],
    c1_root: &[u8; 32],
    hash: H,
) -> Result<[u8; 32], ProveError> {
    let binding = cfg.air_binding;
    semantic_seed_parts(cfg.seed_domain, binding, public, c1_root, hash)
}

fn draw_pre_c2_challenges<H: Digest32>(
    w: &mut SemanticWriter<H>,
    pre_c2: usize,
    challenges: &mut Vec<F>,
) {
    let mut row = 0usize;
    while row < pre_c2 {
        challenges.push(w.row(row, 0, &[]));
        row += 1;
    }
}

fn draw_post_c2_challenges<H: Digest32>(
    w: &mut SemanticWriter<H>,
    start_row: usize,
    first_round_row: usize,
    has_zk: bool,
    mask_sum: F,
    challenges: &mut Vec<F>,
) {
    let mut row = start_row;
    while row < first_round_row {
        let s = if has_zk && row + 1 == first_round_row {
            w.row(row, 2, &mask_sum.to_le_bytes())
        } else {
            w.row(row, 0, &[])
        };
        challenges.push(s);
        row += 1;
    }
}

fn dot_f_slice(a: &[F], b: &[F]) -> F {
    let n = if a.len() < b.len() { a.len() } else { b.len() };
    let mut acc = F::ZERO;
    let mut i = 0usize;
    while i < n {
        acc = acc.add(a[i].mul(b[i]));
        i += 1;
    }
    acc
}

fn compute_mask_claims(coeffs: &[Vec<F>], mw: &[F]) -> Vec<F> {
    let mut out = Vec::with_capacity(coeffs.len());
    let mut i = 0usize;
    while i < coeffs.len() {
        out.push(dot_f_slice(&coeffs[i], mw));
        i += 1;
    }
    out
}

fn append_f_vec(dst: &mut Vec<F>, src: &[F]) {
    let mut i = 0usize;
    while i < src.len() {
        dst.push(src[i]);
        i += 1;
    }
}

fn encode_f_slice(values: &[F]) -> Vec<u8> {
    let mut payload = Vec::with_capacity(values.len() * 20);
    let mut i = 0usize;
    while i < values.len() {
        payload.extend_from_slice(&values[i].to_le_bytes());
        i += 1;
    }
    payload
}

fn ood_eval_range(coeffs: &[Vec<F>], basis: &[F], y: F, lo: usize, hi: usize) -> Vec<F> {
    let cap = if hi > lo { hi - lo } else { 0 };
    let mut out = Vec::with_capacity(cap);
    let mut c = lo;
    while c < hi {
        out.push(ood_eval(&coeffs[c], basis, y));
        c += 1;
    }
    out
}

fn append_f_bytes(dst: &mut Vec<u8>, src: &[F]) {
    let mut i = 0usize;
    while i < src.len() {
        dst.extend_from_slice(&src[i].to_le_bytes());
        i += 1;
    }
}

fn append_f_parts_bytes(dst: &mut Vec<u8>, parts: &[Vec<F>]) {
    let mut p = 0usize;
    while p < parts.len() {
        append_f_bytes(dst, &parts[p]);
        p += 1;
    }
}

fn compute_ood_bytes(
    z: &[QuinticCirclePoint],
    coeffs: &[Vec<F>],
    n: usize,
    ncols: usize,
) -> Vec<u8> {
    let mut ood_bytes = Vec::with_capacity(z.len() * ncols * 20);
    let mut i = 0usize;
    while i < z.len() {
        let pt = z[i];
        let basis = ood_basis(pt.x, n);
        let parts = par_ranges(ncols, |lo, hi| ood_eval_range(coeffs, &basis, pt.y, lo, hi));
        append_f_parts_bytes(&mut ood_bytes, &parts);
        i += 1;
    }
    ood_bytes
}

fn batch_one_row(coeffs: &[Vec<F>], g: &[G], ncols: usize, j: usize) -> G {
    let mut acc = G::new(coeffs[0][j], F::ZERO);
    let mut c = 1usize;
    while c < ncols {
        acc = acc.add(g[c].mul_f(coeffs[c][j]));
        c += 1;
    }
    acc
}

fn batch_coeffs_range(coeffs: &[Vec<F>], g: &[G], ncols: usize, lo: usize, hi: usize) -> Vec<G> {
    let cap = if hi > lo { hi - lo } else { 0 };
    let mut out = Vec::with_capacity(cap);
    let mut j = lo;
    while j < hi {
        out.push(batch_one_row(coeffs, g, ncols, j));
        j += 1;
    }
    out
}

fn append_g_slice(dst: &mut Vec<G>, src: &[G]) {
    let mut i = 0usize;
    while i < src.len() {
        dst.push(src[i]);
        i += 1;
    }
}

fn flatten_g_parts(parts: &[Vec<G>]) -> Vec<G> {
    let mut total = 0usize;
    let mut p = 0usize;
    while p < parts.len() {
        total += parts[p].len();
        p += 1;
    }
    let mut out = Vec::with_capacity(total);
    let mut q = 0usize;
    while q < parts.len() {
        append_g_slice(&mut out, &parts[q]);
        q += 1;
    }
    out
}

fn batch_coeffs(coeffs: &[Vec<F>], g: &[G], rows: usize, ncols: usize) -> Vec<G> {
    let parts = par_ranges(rows, |lo, hi| batch_coeffs_range(coeffs, g, ncols, lo, hi));
    flatten_g_parts(&parts)
}

fn dot_g_f(q: &[G], w: &[F]) -> G {
    let n = if q.len() < w.len() { q.len() } else { w.len() };
    let mut acc = G::ZERO;
    let mut i = 0usize;
    while i < n {
        acc = acc.add(q[i].mul_f(w[i]));
        i += 1;
    }
    acc
}

fn extract_g_lane(q1: &[G], li: usize) -> Vec<u32> {
    let mut out = Vec::with_capacity(q1.len());
    let mut i = 0usize;
    while i < q1.len() {
        let v = if li < 5 { q1[i].lo.0[li] } else { q1[i].hi.0[li - 5] };
        out.push(v);
        i += 1;
    }
    out
}

fn g_to_10_lanes(q1: &[G]) -> Vec<Vec<u32>> {
    let mut out = Vec::with_capacity(10);
    let mut li = 0usize;
    while li < 10 {
        out.push(extract_g_lane(q1, li));
        li += 1;
    }
    out
}

fn append_openings<H: Digest32>(
    proof: &mut Vec<u8>,
    dom: &Domain,
    c1_lanes: &ChannelLanes,
    c2_lanes: &ChannelLanes,
    q1_lanes: &[Vec<u32>],
    salts: SaltSeeds,
    hash: H,
    queries: &[u32],
) {
    let mut i = 0usize;
    while i < queries.len() {
        let u = queries[i] as usize;
        proof.extend_from_slice(&fibre_leaf(dom, c1_lanes, u));
        proof.extend_from_slice(&fibre_leaf(dom, c2_lanes, u));
        proof.extend_from_slice(&salt_at(hash, &salts.c1, u));
        proof.extend_from_slice(&salt_at(hash, &salts.c2, u));
        proof.extend_from_slice(&folded_leaf(dom, q1_lanes, u / 4));
        proof.extend_from_slice(&salt_at(hash, &salts.folded, u / 4));
        i += 1;
    }
}

fn append_slot_multiproof(
    proof: &mut Vec<u8>,
    tree: &Tree,
    ix: &[u32],
    slot_nodes_i: usize,
) -> Result<(), ProveError> {
    let mp = tree.multiproof(ix);
    let cap = 32 * slot_nodes_i;
    if mp.len() > cap {
        return Err(ProveError::Slot);
    }
    proof.extend_from_slice(&mp);
    proof.resize(proof.len() + cap - mp.len(), 0);
    Ok(())
}

fn line_basis_step(basis: &mut [u32], width: usize, node: u32) {
    let mut j = 0usize;
    while j < width {
        basis[width + j] = mulm(basis[j], node);
        j += 1;
    }
}

fn build_line_basis(zq: u32, fl: usize, nb: usize) -> Vec<u32> {
    let mut node = doublem(zq);
    let mut basis = vec![1u32; fl];
    let mut width = 1usize;
    let mut b = 0usize;
    while b < nb {
        line_basis_step(&mut basis, width, node);
        node = doublem(node);
        width *= 2;
        b += 1;
    }
    basis
}

fn accum_query_basis(query: &mut [F], basis: &[u32], wqi: F) {
    let mut j = 0usize;
    while j < query.len() {
        query[j] = query[j].add(wqi.mul_m31(M31::new(basis[j]).unwrap()));
        j += 1;
    }
}

fn build_query_weight_vector(
    line_z: &[u32],
    wq: &[F],
    n_queries: usize,
    fl: usize,
    nb: usize,
) -> Vec<F> {
    let mut query = vec![F::ZERO; fl];
    let mut i = 0usize;
    while i < n_queries {
        let basis = build_line_basis(line_z[i], fl, nb);
        accum_query_basis(&mut query, &basis, wq[i]);
        i += 1;
    }
    query
}

fn combine_relation_query(relation0: &[G], query: &[F], lambda: F) -> Vec<G> {
    let n = if relation0.len() < query.len() {
        relation0.len()
    } else {
        query.len()
    };
    let mut uv = Vec::with_capacity(n);
    let mut i = 0usize;
    while i < n {
        uv.push(relation0[i].add_f(lambda.mul(query[i])));
        i += 1;
    }
    uv
}

fn final_sumcheck_round_sums(fv: &[G], uv: &[G]) -> (G, G, G) {
    let m = fv.len() / 2;
    let mut s0 = G::ZERO;
    let mut s1 = G::ZERO;
    let mut s2 = G::ZERO;
    let mut i = 0usize;
    while i < m {
        s0 = s0.add(fv[2 * i].mul(uv[2 * i]));
        s1 = s1.add(fv[2 * i + 1].mul(uv[2 * i + 1]));
        let f2 = fv[2 * i + 1].double().sub(fv[2 * i]);
        let u2 = uv[2 * i + 1].double().sub(uv[2 * i]);
        s2 = s2.add(f2.mul(u2));
        i += 1;
    }
    (s0, s1, s2)
}

fn fold_g_pair(v: &[G], r: F) -> Vec<G> {
    let m = v.len() / 2;
    let mut out = Vec::with_capacity(m);
    let mut i = 0usize;
    while i < m {
        out.push(v[2 * i].add(v[2 * i + 1].sub(v[2 * i]).mul_f(r)));
        i += 1;
    }
    out
}

fn build_final_certificate<H: Digest32>(
    t: &mut Transcript<H>,
    mut fv: Vec<G>,
    mut uv: Vec<G>,
    nb: usize,
) -> Vec<u8> {
    let half = M31::new(1 << 30).unwrap();
    let mut cert = Vec::with_capacity(80 * nb);
    let mut b = 0usize;
    while b < nb {
        let (s0, s1, s2) = final_sumcheck_round_sums(&fv, &uv);
        let c2 = s2.sub(s1).sub(s1).add(s0).mul_m31(half);
        cert.extend_from_slice(&s0.to_le_bytes());
        cert.extend_from_slice(&c2.to_le_bytes());
        let r = t.scalar_f(ROW_ROUND + b as u8, &cert[80 * b..80 * b + 80], false);
        fv = fold_g_pair(&fv, r);
        uv = fold_g_pair(&uv, r);
        b += 1;
    }
    cert
}

struct C1PhaseOut {
    dom: Domain,
    base_coeffs: Vec<Vec<u32>>,
    c1e_coeffs: Vec<Vec<F>>,
    c1_lanes: ChannelLanes,
    c1_tree: Tree,
    c1_root: [u8; 32],
}

fn phase_commit_c1<H: Digest32 + Sync>(
    cfg: &Config,
    base: &[Vec<u32>],
    c1_ext: &[Vec<F>],
    salts: SaltSeeds,
    hash: H,
) -> C1PhaseOut {
    let digits = cfg.digits();
    let tau = cfg.tau;
    let dom = Domain::new(cfg);
    let base_coeffs = to_coeffs_u32_all(digits, &tau, base);
    let c1e_coeffs = to_coeffs_f_all(digits, &tau, c1_ext);
    let mut c1_lane_coeffs = base_coeffs.clone();
    extend_vec_u32_cols(&mut c1_lane_coeffs, &f_lanes(&c1e_coeffs));
    let c1_lanes = ChannelLanes::new(&c1_lane_coeffs);
    drop(c1_lane_coeffs);
    let c1_tree = commit_fibres(hash, &dom, &c1_lanes, C1_TAG, &salts.c1);
    let c1_root = c1_tree.root();
    C1PhaseOut {
        dom,
        base_coeffs,
        c1e_coeffs,
        c1_lanes,
        c1_tree,
        c1_root,
    }
}

struct C2PhaseOut {
    c2_cols: Vec<Vec<F>>,
    c2_coeffs: Vec<Vec<F>>,
    c2_lanes: ChannelLanes,
    c2_tree: Tree,
    c2_root: [u8; 32],
}

fn phase_commit_c2<H: Digest32 + Sync, C2: BuildC2>(
    cfg: &Config,
    rows: usize,
    dom: &Domain,
    c2: &C2,
    challenges: &[F],
    salts: SaltSeeds,
    hash: H,
) -> Result<C2PhaseOut, ProveError> {
    let c2_cols = c2.build_c2(challenges)?;
    if c2_cols.len() != cfg.c2_ext_cols {
        return Err(ProveError::Shape);
    }
    validate_ext_cols(&c2_cols, rows)?;
    let digits = cfg.digits();
    let tau = cfg.tau;
    let c2_coeffs = to_coeffs_f_all(digits, &tau, &c2_cols);
    let c2_lanes = ChannelLanes::new(&f_lanes(&c2_coeffs));
    let c2_tree = commit_fibres(hash, dom, &c2_lanes, C2_TAG, &salts.c2);
    let c2_root = c2_tree.root();
    Ok(C2PhaseOut {
        c2_cols,
        c2_coeffs,
        c2_lanes,
        c2_tree,
        c2_root,
    })
}

struct SumcheckPhaseOut {
    alpha: Vec<F>,
    values: Vec<F>,
}

fn zk_mask_col(cfg: &Config) -> Option<usize> {
    let zk = cfg.zk;
    match zk {
        Some(z) => Some(z.mask_col),
        None => None,
    }
}

fn phase_sumcheck<H: Digest32, E: FlatEvaluator + Sync, Z: ProverZk + Sync>(
    cfg: &Config,
    lay: &Layout,
    public: &[u8],
    eval: &E,
    challenges: &[F],
    cols: &[Vec<F>],
    coeffs: &[Vec<F>],
    zk: Option<&Z>,
    w: &mut SemanticWriter<H>,
    unchecked: bool,
) -> Result<SumcheckPhaseOut, ProveError> {
    let nch = cfg.num_challenges();
    let mask_col = zk_mask_col(cfg);
    let initial = match zk {
        Some(z) => z.mask_sum(),
        None => F::ZERO,
    };
    let (alpha, fin) = prove_rounds_typed(
        cfg,
        public,
        eval,
        challenges,
        cols,
        zk,
        initial,
        w,
        lay.first_round_row,
        unchecked,
    )?;
    let mut values = claims_at(cfg, cols, &alpha);
    let c = match eval.evaluate_flat(public, &values, &alpha, challenges) {
        Ok(v) => v,
        Err(_) => return Err(ProveError::Evaluator),
    };
    let mask_claims = match zk {
        Some(z) => {
            let mw = z.mask_weights(&alpha);
            compute_mask_claims(coeffs, &mw)
        }
        None => Vec::new(),
    };
    let expected = match mask_col {
        Some(mc) => mask_claims[mc].add(challenges[nch - 1].mul(c)),
        None => c,
    };
    if fin != expected && !unchecked {
        return Err(ProveError::FinalCheck);
    }
    append_f_vec(&mut values, &mask_claims);
    Ok(SumcheckPhaseOut { alpha, values })
}

struct FoldPhaseOut<H: Digest32> {
    t: Transcript<H>,
    ood_bytes: Vec<u8>,
    boundary_bytes: Vec<u8>,
    r0_bytes: Vec<u8>,
    p33: Vec<u8>,
    final_bytes: Vec<u8>,
    g: Vec<G>,
    claim: G,
    a0: G,
    a1: G,
    q1_lanes: Vec<Vec<u32>>,
    folded_tree: Tree,
    fin_msg: Vec<G>,
    relation0: Vec<G>,
    queries: Vec<u32>,
    rho: F,
}

fn phase_opening_folds<H: Digest32 + Sync, Z: ProverZk + Sync>(
    cfg: &Config,
    lay: &Layout,
    dom: &Domain,
    coeffs: Vec<Vec<F>>,
    alpha: &[F],
    values: &[F],
    zk: Option<&Z>,
    salts: SaltSeeds,
    w: &mut SemanticWriter<H>,
    hash: H,
) -> Result<FoldPhaseOut<H>, ProveError> {
    let n = cfg.log_rows as usize;
    let rows = 1usize << n;
    let ncols = cfg.cols();
    let payload = encode_f_slice(values);
    let rec = record(3, &payload);
    let mut z = vec![QuinticCirclePoint { x: F::ZERO, y: F::ZERO }; solmath_stark::config::MAX_OOD];
    let state3 = match sample_ood(cfg, w.state, lay.claims_row as u8, &rec, hash, &mut z) {
        Some(s) => s,
        None => return Err(ProveError::Rejected),
    };
    z.truncate(cfg.ood_points);
    w.bytes.extend_from_slice(&rec);
    debug_assert_eq!(w.bytes.len(), lay.semantic_bytes);

    let ood_bytes = compute_ood_bytes(&z, &coeffs, n, ncols);
    let mut t = Transcript::new(hash, state3, cfg.opening_domain, cfg.variant);
    let g = match t.sample_affine_g(30, &ood_bytes, ncols) {
        Ok(v) => v,
        Err(_) => return Err(ProveError::Transcript),
    };
    let q = batch_coeffs(&coeffs, &g, rows, ncols);
    drop(coeffs);

    let boundary_bytes: Vec<u8> = match zk {
        Some(zref) => {
            let bw = zref.boundary_weights();
            dot_g_f(&q, &bw).to_le_bytes().to_vec()
        }
        None => Vec::new(),
    };
    let kappa = t.scalar_f(31, &boundary_bytes, false);
    let weights = materialize_weights_typed(cfg, alpha, &z, kappa, zk);
    let claim = dot_g_f(&q, &weights);
    let r0 = round_poly_gf(&q, &weights);
    let r0_bytes = round_bytes(&r0);
    let a0 = t.scalar_g(32, &r0_bytes, false);
    let q1 = fold_g(&q, a0);
    let w1 = fold_f_to_g_dual(&weights, a0);
    drop(q);

    let q1_lanes = g_to_10_lanes(&q1);
    let folded_tree = commit_folded(hash, dom, &q1_lanes, &salts.folded);
    let folded_root = folded_tree.root();
    let r1 = round_poly_gg(&q1, &w1);
    let mut p33 = folded_root.to_vec();
    p33.extend_from_slice(&round_bytes(&r1));
    let a1 = t.scalar_g(33, &p33, false);
    let fin_msg = fold_g(&q1, a1);
    let relation0 = fold_g_dual(&w1, a1);
    let final_bytes = encode_g(&fin_msg);
    let queries = match t.queries(cfg, 34, &final_bytes) {
        Ok(v) => v,
        Err(_) => return Err(ProveError::Transcript),
    };
    let rho = t.scalar_f(35, &[], false);
    if let Some(zref) = zk {
        let gi = GuardInput {
            cfg,
            alpha,
            ood: &z,
            weights: &weights,
            g: &g,
            fold: [a0, a1],
            queries: &queries,
        };
        if !zref.guard(&gi)? {
            return Err(ProveError::Rejected);
        }
    }
    drop(weights);

    Ok(FoldPhaseOut {
        t,
        ood_bytes,
        boundary_bytes,
        r0_bytes,
        p33,
        final_bytes,
        g,
        claim,
        a0,
        a1,
        q1_lanes,
        folded_tree,
        fin_msg,
        relation0,
        queries,
        rho,
    })
}

fn phase_opening_pack<H: Digest32>(
    cfg: &Config,
    lay: &Layout,
    dom: &Domain,
    c1_lanes: &ChannelLanes,
    c1_tree: &Tree,
    c2_lanes: &ChannelLanes,
    c2_tree: &Tree,
    salts: SaltSeeds,
    sem_bytes: &[u8],
    f: &FoldPhaseOut<H>,
    hash: H,
) -> Result<(Vec<u8>, usize, Vec<u8>), ProveError> {
    let mut proof = Vec::with_capacity(lay.proof_bytes);
    proof.extend_from_slice(&cfg.magic);
    proof.push(cfg.variant);
    proof.extend_from_slice(&[0u8; 7]);
    proof.extend_from_slice(sem_bytes);
    proof.extend_from_slice(&f.ood_bytes);
    proof.extend_from_slice(&f.boundary_bytes);
    proof.extend_from_slice(&f.r0_bytes);
    proof.extend_from_slice(&f.p33);
    proof.extend_from_slice(&f.final_bytes);
    debug_assert_eq!(proof.len(), lay.off_openings);

    append_openings(
        &mut proof, dom, c1_lanes, c2_lanes, &f.q1_lanes, salts, hash, &f.queries,
    );
    debug_assert_eq!(proof.len(), lay.off_nodes);

    let ci = distinct_sorted_u32(&f.queries, 0);
    let fi = distinct_sorted_u32(&f.queries, 2);
    append_slot_multiproof(&mut proof, c1_tree, &ci, cfg.slot_nodes[0])?;
    append_slot_multiproof(&mut proof, c2_tree, &ci, cfg.slot_nodes[1])?;
    append_slot_multiproof(&mut proof, &f.folded_tree, &fi, cfg.slot_nodes[2])?;
    debug_assert_eq!(proof.len(), lay.off_certificate);

    let cert_at = proof.len();
    proof.resize(lay.proof_bytes, 0);
    let hints = geometry_hints(cfg, &f.queries);
    proof[lay.off_geometry..].copy_from_slice(&hints);
    Ok((proof, cert_at, hints))
}

fn phase_opening_cert<H: Digest32>(
    cfg: &Config,
    lay: &Layout,
    proof: &mut [u8],
    cert_at: usize,
    hints: &[u8],
    mut f: FoldPhaseOut<H>,
) -> Result<(), ProveError> {
    let geo = match checked_geometry(cfg, &f.queries, hints) {
        Ok(v) => v,
        Err(_) => return Err(ProveError::Transcript),
    };
    let wq = match powers_f(f.rho, cfg.queries) {
        Ok(v) => v,
        Err(_) => return Err(ProveError::Transcript),
    };
    let openings = &proof[lay.off_openings..lay.off_nodes];
    let proj = match projected(&wq, &geo) {
        Ok(v) => v,
        Err(_) => return Err(ProveError::Transcript),
    };
    let merged = match joint_base_g(cfg, lay, openings, &f.g, &proj.circle) {
        Ok(v) => v,
        Err(_) => return Err(ProveError::Transcript),
    };
    let (_lhs1, _rhs1, rhs2) = match line_sums_and_cubic_g(
        lay,
        openings,
        &f.queries,
        &geo,
        &wq,
        &proj.line,
        [f.a0, f.a1],
        merged,
    ) {
        Ok(v) => v,
        Err(_) => return Err(ProveError::Transcript),
    };
    let claim0 = finish_relation_round_g(&proof[lay.off_round0..lay.off_folded_root], f.a0, f.claim);
    let claim1 = finish_relation_round_g(&proof[lay.off_round1..lay.off_final], f.a1, claim0);
    let fl = cfg.final_len();
    let nb = cfg.final_rounds();
    let query = build_query_weight_vector(&geo.line_z, &wq, cfg.queries, fl, nb);
    let mut cb = [0u8; 80];
    cb[..40].copy_from_slice(&claim1.to_le_bytes());
    cb[40..].copy_from_slice(&rhs2.to_le_bytes());
    let lambda = f.t.scalar_f(ROW_CLAIMS, &cb, false);
    let uv = combine_relation_query(&f.relation0, &query, lambda);
    let cert = build_final_certificate(&mut f.t, f.fin_msg, uv, nb);
    proof[cert_at..cert_at + cert.len()].copy_from_slice(&cert);
    Ok(())
}

fn phase_opening<H: Digest32 + Sync, Z: ProverZk + Sync>(
    cfg: &Config,
    lay: &Layout,
    dom: &Domain,
    c1_lanes: &ChannelLanes,
    c1_tree: &Tree,
    c2_lanes: &ChannelLanes,
    c2_tree: &Tree,
    coeffs: Vec<Vec<F>>,
    alpha: &[F],
    values: &[F],
    zk: Option<&Z>,
    salts: SaltSeeds,
    w: &mut SemanticWriter<H>,
    hash: H,
) -> Result<Vec<u8>, ProveError> {
    let f = phase_opening_folds(cfg, lay, dom, coeffs, alpha, values, zk, salts, w, hash)?;
    let (mut proof, cert_at, hints) =
        phase_opening_pack(cfg, lay, dom, c1_lanes, c1_tree, c2_lanes, c2_tree, salts, &w.bytes, &f, hash)?;
    phase_opening_cert(cfg, lay, &mut proof, cert_at, &hints, f)?;
    Ok(proof)
}

/// Static-generic prover core without `dyn`, `&[&[u8]]`, `Instant`, or `f64`.
pub fn prove_inner_typed<
    H: Digest32 + Sync,
    E: FlatEvaluator + Sync,
    C2: BuildC2,
    Z: ProverZk + Sync,
>(
    inp: &TypedProveInput<'_, E, C2, Z>,
    hash: H,
) -> Result<Vec<u8>, ProveError> {
    let cfg = inp.cfg;
    let zk = inp.zk;
    let has_zk = zk_mask_col(cfg).is_some();
    if has_zk != zk.is_some() {
        return Err(ProveError::Config);
    }
    let n = cfg.log_rows as usize;
    let rows = 1usize << n;
    let lay = Layout::new(cfg);
    if inp.base.len() != cfg.base_cols || inp.c1_ext.len() != cfg.c1_ext_cols {
        return Err(ProveError::Shape);
    }
    validate_base_cols(inp.base, rows)?;
    validate_ext_cols(inp.c1_ext, rows)?;

    let c1 = phase_commit_c1(cfg, inp.base, inp.c1_ext, inp.salts, hash);
    let state = semantic_seed_flat(cfg, inp.public, &c1.c1_root, hash)?;
    let mut w = SemanticWriter {
        hash,
        state,
        bytes: Vec::with_capacity(lay.semantic_bytes),
    };
    w.bytes.extend_from_slice(&c1.c1_root);
    let nch = cfg.num_challenges();
    let mut challenges = Vec::with_capacity(nch);
    draw_pre_c2_challenges(&mut w, cfg.pre_c2_challenges, &mut challenges);

    let c2 = phase_commit_c2(cfg, rows, &c1.dom, inp.c2, &challenges, inp.salts, hash)?;
    challenges.push(w.row(cfg.pre_c2_challenges, 1, &c2.c2_root));
    let mask_sum = match zk {
        Some(z) => z.mask_sum(),
        None => F::ZERO,
    };
    draw_post_c2_challenges(
        &mut w,
        cfg.pre_c2_challenges + 1,
        lay.first_round_row,
        has_zk,
        mask_sum,
        &mut challenges,
    );

    let cols = build_f_cols(inp.base, &c2.c2_cols, inp.c1_ext);
    let coeffs = build_f_cols(&c1.base_coeffs, &c2.c2_coeffs, &c1.c1e_coeffs);
    let sc = phase_sumcheck(
        cfg,
        &lay,
        inp.public,
        inp.eval,
        &challenges,
        &cols,
        &coeffs,
        zk,
        &mut w,
        inp.unchecked,
    )?;
    drop(cols);

    phase_opening(
        cfg,
        &lay,
        &c1.dom,
        &c1.c1_lanes,
        &c1.c1_tree,
        &c2.c2_lanes,
        &c2.c2_tree,
        coeffs,
        &sc.alpha,
        &sc.values,
        zk,
        inp.salts,
        &mut w,
        hash,
    )
}

/// Static-generic prover entry point with `Config::validate`.
pub fn prove_typed<
    H: Digest32 + Sync,
    E: FlatEvaluator + Sync,
    C2: BuildC2,
    Z: ProverZk + Sync,
>(
    inp: &TypedProveInput<'_, E, C2, Z>,
    hash: H,
) -> Result<Vec<u8>, ProveError> {
    match inp.cfg.validate() {
        Ok(()) => prove_inner_typed(inp, hash),
        Err(_) => Err(ProveError::Config),
    }
}

/// Produces one proof with the given salts.
pub fn prove<H: Digest32 + Sync, E: ConstraintEvaluator + Sync>(
    inp: &ProveInput<'_, E>,
    hash: H,
) -> Result<Vec<u8>, ProveError> {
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

fn flatten_public_pieces(pieces: &[&[u8]]) -> Result<Vec<u8>, ProveError> {
    if pieces.len() > solmath_stark::semantic::MAX_PUBLIC_PIECES {
        return Err(ProveError::Config);
    }
    let total: usize = pieces.iter().map(|s| s.len()).sum();
    let mut out = Vec::with_capacity(total);
    for s in pieces {
        out.extend_from_slice(s);
    }
    Ok(out)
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
    if inp.base.len() != cfg.base_cols || inp.c1_ext.len() != cfg.c1_ext_cols {
        return Err(ProveError::Shape);
    }
    validate_base_cols(inp.base, rows)?;
    validate_ext_cols(inp.c1_ext, rows)?;

    let t0 = crate::portable::Instant::now();
    let c1 = phase_commit_c1(cfg, inp.base, inp.c1_ext, inp.salts, hash);
    tm.commit_c1 = t0.elapsed().as_secs_f64();

    let flat_public = flatten_public_pieces(inp.public)?;
    let state = semantic_seed_flat(cfg, &flat_public, &c1.c1_root, hash)?;
    let mut w = SemanticWriter {
        hash,
        state,
        bytes: Vec::with_capacity(lay.semantic_bytes),
    };
    w.bytes.extend_from_slice(&c1.c1_root);
    let nch = cfg.num_challenges();
    let mut challenges = Vec::with_capacity(nch);
    draw_pre_c2_challenges(&mut w, cfg.pre_c2_challenges, &mut challenges);

    let t0 = crate::portable::Instant::now();
    let c2_wrap = DynC2(inp.c2);
    let c2 = phase_commit_c2(cfg, rows, &c1.dom, &c2_wrap, &challenges, inp.salts, hash)?;
    tm.commit_c2 = t0.elapsed().as_secs_f64();

    challenges.push(w.row(cfg.pre_c2_challenges, 1, &c2.c2_root));
    let mask_sum = match inp.zk {
        Some(z) => z.mask_sum(),
        None => F::ZERO,
    };
    draw_post_c2_challenges(
        &mut w,
        cfg.pre_c2_challenges + 1,
        lay.first_round_row,
        cfg.zk.is_some(),
        mask_sum,
        &mut challenges,
    );

    let cols = build_f_cols(inp.base, &c2.c2_cols, inp.c1_ext);
    let coeffs = build_f_cols(&c1.base_coeffs, &c2.c2_coeffs, &c1.c1e_coeffs);

    let eval_wrap = SliceEval {
        cfg,
        inner: inp.eval,
        pieces: inp.public,
    };
    let zk_wrap = inp.zk.map(DynZkRef);

    let t0 = crate::portable::Instant::now();
    let sc = phase_sumcheck(
        cfg,
        &lay,
        &flat_public,
        &eval_wrap,
        &challenges,
        &cols,
        &coeffs,
        zk_wrap.as_ref(),
        &mut w,
        inp.unchecked,
    )?;
    drop(cols);
    tm.sumcheck = t0.elapsed().as_secs_f64();

    let t0 = crate::portable::Instant::now();
    let proof = phase_opening(
        cfg,
        &lay,
        &c1.dom,
        &c1.c1_lanes,
        &c1.c1_tree,
        &c2.c2_lanes,
        &c2.c2_tree,
        coeffs,
        &sc.alpha,
        &sc.values,
        zk_wrap.as_ref(),
        inp.salts,
        &mut w,
        hash,
    )?;
    tm.opening = t0.elapsed().as_secs_f64();
    tm.total = t_all.elapsed().as_secs_f64();
    Ok((proof, tm))
}

#[cfg(test)]
mod prove_unit_diff {
    use super::*;
    use crate::Sha256;

    fn oracle_f_lanes(cols: &[Vec<F>]) -> Vec<Vec<u32>> {
        let mut out = Vec::new();
        for c in cols {
            for l in 0..5 {
                out.push(c.iter().map(|v| v.0[l]).collect());
            }
        }
        out
    }

    fn oracle_inv(x: u32) -> u32 {
        M31::new(x).and_then(|v| v.try_inv()).map(|v| v.get()).unwrap_or(0)
    }

    fn oracle_distinct_sorted(v: impl Iterator<Item = u32>) -> Vec<u32> {
        let mut out: Vec<u32> = v.collect();
        out.sort_unstable();
        out.dedup();
        out
    }

    #[test]
    fn helpers_match_oracle() {
        let mut rng = 0xabcd_ef01_2345_6789u64;
        let mut next = || {
            rng ^= rng << 13;
            rng ^= rng >> 7;
            rng ^= rng << 17;
            rng
        };

        // inv
        for x in [0u32, 1, 2, 3, 7, 0x7fff_fffe, 0x7fff_ffff, u32::MAX] {
            assert_eq!(inv(x), oracle_inv(x));
        }
        for _ in 0..256 {
            let x = (next() as u32) % 0x8000_0005;
            assert_eq!(inv(x), oracle_inv(x));
        }

        // f_lanes
        let cols: Vec<Vec<F>> = (0..4)
            .map(|_| {
                (0..32)
                    .map(|_| {
                        F([
                            (next() as u32) % 0x7fff_ffff,
                            (next() as u32) % 0x7fff_ffff,
                            (next() as u32) % 0x7fff_ffff,
                            (next() as u32) % 0x7fff_ffff,
                            (next() as u32) % 0x7fff_ffff,
                        ])
                    })
                    .collect()
            })
            .collect();
        assert_eq!(f_lanes(&cols), oracle_f_lanes(&cols));

        // distinct_sorted_u32
        for len in [0usize, 1, 2, 5, 16, 48] {
            for shift in [0u32, 2] {
                let src: Vec<u32> = (0..len).map(|_| (next() as u32) % 32).collect();
                assert_eq!(
                    distinct_sorted_u32(&src, shift),
                    oracle_distinct_sorted(src.iter().map(|&u| u >> shift))
                );
            }
        }

        // SaltSeeds::from_seed
        let s = SaltSeeds::from_seed(Sha256, &[0x33u8; 32]);
        assert_eq!(s.c1, Sha256.digest(&[b"ASPIS-STARK:PROVER:LEAF-SALTS", &[0x33u8; 32], &[C1_TAG]]));
        assert_eq!(s.c2, Sha256.digest(&[b"ASPIS-STARK:PROVER:LEAF-SALTS", &[0x33u8; 32], &[C2_TAG]]));
        assert_eq!(
            s.folded,
            Sha256.digest(&[b"ASPIS-STARK:PROVER:LEAF-SALTS", &[0x33u8; 32], &[crate::commit::FOLDED_TAG]])
        );
    }
}
