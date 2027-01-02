//! The verifier pipeline (V2 `verify_unobserved_with_slices`).

use crate::config::{Config, ConfigMeta, MAX_OOD};
use crate::error::Error;
use crate::evaluator::{ConstraintEvaluator, FlatEvaluator, ZkWeights, ZkWeightsMeta};
use crate::field::{Prepared, QuinticCirclePoint, F, G, P};
use crate::fold::{
    checked_geometry, checked_geometry_raw, dot_slice_f, equality_tables, final_message_at_g, final_rounds_g,
    finish_relation_round_g, joint_base_g, joint_base_g_meta, line_sums_and_cubic_g, projected,
    query_weight_mle_pairs, Geometry, ROW_CLAIMS,
};
use crate::heap::filled;
use crate::layout::{Layout, G_BYTES, RECORD_HEADER};
use crate::merkle::{merged_merkle, merged_merkle_levels};
use crate::semantic::{read_semantic, read_semantic_flat};
use crate::transcript::{sample_ood, sample_ood_raw, Transcript};
use crate::weights::{powers_f, PointWeights};
use alloc::vec::Vec;
use crate::hash::Digest32;

/// Every challenge of the transcript, for differential tests. Filled phase by phase, so a
/// rejected proof still reports the challenges drawn before the failing check.
#[derive(Clone, Debug, Default, PartialEq)]
pub struct Challenges {
    pub challenges: Vec<F>,
    pub alpha: Vec<F>,
    pub ood: Vec<QuinticCirclePoint>,
    pub g: Vec<G>,
    pub kappa: F,
    pub fold: [G; 2],
    pub queries: Vec<u32>,
    pub rho: F,
    pub claim: G,
    pub lambda: F,
    pub final_r: Vec<F>,
    pub opening_state: [u8; 32],
}

#[inline(always)]
fn scan_words_canonical(slice: &[u8]) -> bool {
    const ONES: u64 = 0x0000_0001_0000_0001;
    const HIGHS: u64 = 0x8000_0000_8000_0000;
    let mut bad = 0u64;
    let mut rem = slice;
    while rem.len() >= 32 {
        let (b, next) = rem.split_at(32);
        rem = next;
        let w0 = u64::from_le_bytes([b[0], b[1], b[2], b[3], b[4], b[5], b[6], b[7]]);
        let w1 = u64::from_le_bytes([b[8], b[9], b[10], b[11], b[12], b[13], b[14], b[15]]);
        let w2 = u64::from_le_bytes([b[16], b[17], b[18], b[19], b[20], b[21], b[22], b[23]]);
        let w3 = u64::from_le_bytes([b[24], b[25], b[26], b[27], b[28], b[29], b[30], b[31]]);
        bad |= w0 | w0.wrapping_add(ONES) | w1 | w1.wrapping_add(ONES) | w2 | w2.wrapping_add(ONES) | w3 | w3.wrapping_add(ONES);
    }
    while rem.len() >= 8 {
        let (b, next) = rem.split_at(8);
        rem = next;
        let w = u64::from_le_bytes([b[0], b[1], b[2], b[3], b[4], b[5], b[6], b[7]]);
        bad |= w | w.wrapping_add(ONES);
    }
    if bad & HIGHS != 0 {
        return false;
    }
    if rem.len() == 4 {
        let v = u32::from_le_bytes([rem[0], rem[1], rem[2], rem[3]]);
        if v >= P {
            return false;
        }
    } else if !rem.is_empty() {
        return false;
    }
    true
}

#[inline(always)]
fn scan_openings(openings: &[u8], nq: usize, opening: usize, leaves: usize) -> bool {
    let mut ok = true;
    let mut i = 0usize;
    while i < nq && ok {
        let q = &openings[i * opening..(i + 1) * opening];
        if !scan_words_canonical(&q[..leaves])
            || !scan_words_canonical(&q[leaves + 64..leaves + 64 + crate::layout::FOLDED_LEAF_BYTES])
        {
            ok = false;
        }
        i += 1;
    }
    ok
}

/// Proof length, header, and canonical M31 words over borrow-free [`ConfigMeta`].
#[inline(never)]
pub fn parse_and_scan_meta(meta: &ConfigMeta, lay: &Layout, proof: &[u8]) -> Result<(), Error> {
    if proof.len() != lay.proof_bytes || proof[..8] != meta.magic || proof[8] != meta.variant || proof[9..16] != [0u8; 7] {
        return Err(Error::Parse);
    }
    if !scan_words_canonical(&proof[lay.off_ood..lay.off_folded_root])
        || !scan_words_canonical(&proof[lay.off_round1..lay.off_openings])
    {
        return Err(Error::Parse);
    }
    let openings = &proof[lay.off_openings..lay.off_nodes];
    let leaves = lay.c1_leaf + lay.c2_leaf;
    if !scan_openings(openings, meta.queries, lay.opening, leaves) {
        return Err(Error::Parse);
    }
    Ok(())
}

/// Proof length, header, and canonical M31 words of every section not checked on decode.
#[inline(never)]
pub fn parse_and_scan(cfg: &Config, lay: &Layout, proof: &[u8]) -> Result<(), Error> {
    parse_and_scan_meta(&cfg.meta(), lay, proof)
}

#[inline(never)]
fn init_ood_row(ood_row: &[u8], h: &mut [F]) {
    let n = h.len();
    let mut rest = &ood_row[..20 * n];
    let mut j = 0usize;
    while rest.len() >= 20 && j < n {
        let (b, next) = rest.split_at(20);
        rest = next;
        h[j] = F([
            u32::from_le_bytes([b[0], b[1], b[2], b[3]]),
            u32::from_le_bytes([b[4], b[5], b[6], b[7]]),
            u32::from_le_bytes([b[8], b[9], b[10], b[11]]),
            u32::from_le_bytes([b[12], b[13], b[14], b[15]]),
            u32::from_le_bytes([b[16], b[17], b[18], b[19]]),
        ]);
        j += 1;
    }
}

#[inline(never)]
fn horner_ood_row(p_kappa: &Prepared, ood_row: &[u8], h: &mut [F]) {
    let n = h.len();
    let mut rest = &ood_row[..20 * n];
    let mut j = 0usize;
    while rest.len() >= 20 && j < n {
        let (b, next) = rest.split_at(20);
        rest = next;
        let v = F([
            u32::from_le_bytes([b[0], b[1], b[2], b[3]]),
            u32::from_le_bytes([b[4], b[5], b[6], b[7]]),
            u32::from_le_bytes([b[8], b[9], b[10], b[11]]),
            u32::from_le_bytes([b[12], b[13], b[14], b[15]]),
            u32::from_le_bytes([b[16], b[17], b[18], b[19]]),
        ]);
        h[j] = p_kappa.mul_add(h[j], v);
        j += 1;
    }
}

#[inline(never)]
fn horner_val_row(p_kappa: &Prepared, row: &[F], h: &mut [F]) {
    let n = h.len().min(row.len());
    let row = &row[..n];
    let h = &mut h[..n];
    let mut j = 0usize;
    while j < n {
        h[j] = p_kappa.mul_add(h[j], row[j]);
        j += 1;
    }
}

#[inline(never)]
fn batch_claim_inner(
    sets: usize,
    npts: usize,
    g: &[G],
    values: &[F],
    ood_bytes: &[u8],
    boundary: G,
    kappa: F,
) -> Result<G, Error> {
    let cols = g.len();
    let rem = cols - 1;
    let p_kappa = Prepared::new(kappa);
    let mut buf = filled(cols + rem, F::ZERO)?;
    let (h, g_buf) = buf.split_at_mut(cols);
    let row_bytes = 20 * cols;
    init_ood_row(&ood_bytes[(npts - 1) * row_bytes..], h);
    let mut k = npts - 1;
    while k > 0 {
        k -= 1;
        horner_ood_row(&p_kappa, &ood_bytes[k * row_bytes..], h);
    }
    let mut s = sets;
    while s > 0 {
        s -= 1;
        horner_val_row(&p_kappa, &values[s * cols..(s + 1) * cols], h);
    }
    let mut j = 0usize;
    while j < rem {
        g_buf[j] = g[j + 1].lo;
        j += 1;
    }
    let lo = dot_slice_f(&h[1..], g_buf).add(h[0]);
    let mut j = 0usize;
    while j < rem {
        g_buf[j] = g[j + 1].hi;
        j += 1;
    }
    let hi = dot_slice_f(&h[1..], g_buf);
    Ok(G::new(lo, hi).mul_f_add(kappa, boundary))
}

/// Borrow-free wrapper of [`batch_claim`].
#[inline(always)]
pub fn batch_claim_meta(
    meta: &ConfigMeta,
    g: &[G],
    values: &[F],
    ood_bytes: &[u8],
    boundary: G,
    kappa: F,
) -> Result<G, Error> {
    batch_claim_inner(meta.claim_sets(), meta.ood_points, g, values, ood_bytes, boundary, kappa)
}

/// `claim = boundary + kappa * (h_0 + sum_{j>=1} g_j h_j)`, `h_j = sum_k kappa^k V_{k+1, j}`
/// over the claim sets then the OOD points.
#[inline(never)]
pub fn batch_claim(cfg: &Config, g: &[G], values: &[F], ood_bytes: &[u8], boundary: G, kappa: F) -> Result<G, Error> {
    batch_claim_inner(cfg.claim_sets(), cfg.ood_points, g, values, ood_bytes, boundary, kappa)
}

struct Stage1Out {
    alpha: Vec<F>,
    values: Vec<F>,
    z: [QuinticCirclePoint; MAX_OOD],
    state: [u8; 32],
    roots: [[u8; 32]; 2],
}

struct Stage2Out {
    queries: Vec<u32>,
    geo: Geometry,
    w: Vec<F>,
    fold: [G; 2],
    kappa: F,
    claim1: G,
    rhs2: G,
    opening_state: [u8; 32],
}

#[inline(never)]
fn verify_stage1_semantic_ood_flat<H: Digest32, E: FlatEvaluator>(
    meta: &ConfigMeta,
    seed_domain: &[u8],
    lay: &Layout,
    public: &[u8],
    proof: &[u8],
    eval: &E,
    hash: H,
) -> Result<Stage1Out, Error> {
    let sem = &proof[lay.off_semantic..lay.off_semantic + lay.semantic_bytes];
    let s = read_semantic_flat(lay, meta, seed_domain, public, sem, eval, hash)?;
    let record_len = RECORD_HEADER + lay.claims_payload;
    let record = &sem[lay.semantic_bytes - record_len..];
    let mut z = [QuinticCirclePoint { x: F::ZERO, y: F::ZERO }; MAX_OOD];
    let state = match sample_ood_raw(meta.ood_points, meta.ood_max_attempts, s.state, lay.claims_row as u8, record, hash, &mut z) {
        Some(v) => v,
        None => return Err(Error::Semantic),
    };
    let c2_at = 32 + RECORD_HEADER * lay.c2_row + RECORD_HEADER;
    let roots: [[u8; 32]; 2] = [sem[..32].try_into().unwrap(), sem[c2_at..c2_at + 32].try_into().unwrap()];
    Ok(Stage1Out { alpha: s.alpha, values: s.values, z, state, roots })
}

#[inline(never)]
fn verify_stage2_opening_folds<H: Digest32>(
    meta: &ConfigMeta,
    opening_domain: &[u8],
    lay: &Layout,
    proof: &[u8],
    s1: &Stage1Out,
    hash: H,
) -> Result<Stage2Out, Error> {
    let ood_bytes = &proof[lay.off_ood..lay.off_inactive];
    let boundary_bytes = &proof[lay.off_inactive..lay.off_round0];
    let boundary = if meta.zk.is_some() {
        match G::from_le_bytes(boundary_bytes) {
            Some(v) => v,
            None => return Err(Error::Parse),
        }
    } else {
        G::ZERO
    };
    let mut t = Transcript::new(hash, s1.state, opening_domain, meta.variant);
    let g = t.sample_affine_g(30, ood_bytes, lay.cols)?;
    let kappa = t.scalar_f(31, boundary_bytes, false);
    let alpha0 = t.scalar_g(32, &proof[lay.off_round0..lay.off_folded_root], false);
    let alpha1 = t.scalar_g(33, &proof[lay.off_folded_root..lay.off_final], false);
    let queries = t.queries_raw(
        meta.queries,
        meta.tree_levels(),
        meta.query_blocks,
        meta.query_draws,
        34,
        &proof[lay.off_final..lay.off_openings],
    )?;
    let rho = t.scalar_f(35, &[], false);
    let claim = batch_claim_meta(meta, &g, &s1.values, ood_bytes, boundary, kappa)?;
    let opening_state = t.state;

    let geo = checked_geometry_raw(meta.queries, meta.log_rows + meta.log_blowup, meta.tree_levels(), &queries, &proof[lay.off_geometry..])?;
    let w = powers_f(rho, meta.queries)?;
    let openings = &proof[lay.off_openings..lay.off_nodes];
    let proj = projected(&w, &geo)?;
    let merged = joint_base_g_meta(meta, lay, openings, &g, &proj.circle)?;
    let fold = [alpha0, alpha1];
    let (lhs1, rhs1, rhs2) = line_sums_and_cubic_g(lay, openings, &queries, &geo, &w, &proj.line, fold, merged)?;
    if lhs1 != rhs1 {
        return Err(Error::Query);
    }
    let claim0 = finish_relation_round_g(&proof[lay.off_round0..lay.off_folded_root], alpha0, claim);
    let claim1 = finish_relation_round_g(&proof[lay.off_round1..lay.off_final], alpha1, claim0);
    Ok(Stage2Out { queries, geo, w, fold, kappa, claim1, rhs2, opening_state })
}

#[inline(never)]
fn verify_stage3_final_merkle<H: Digest32, Z: ZkWeightsMeta>(
    meta: &ConfigMeta,
    lay: &Layout,
    proof: &[u8],
    s1: &Stage1Out,
    s2: &Stage2Out,
    zk: &Z,
    hash: H,
) -> Result<(), Error> {
    let mut t = Transcript::resume(hash, s2.opening_state);
    let mut cb = [0u8; 2 * G_BYTES];
    cb[..40].copy_from_slice(&s2.claim1.to_le_bytes());
    cb[40..].copy_from_slice(&s2.rhs2.to_le_bytes());
    let lambda = t.scalar_f(ROW_CLAIMS, &cb, false);
    let mut r = filled(meta.final_rounds(), F::ZERO)?;
    let cert = &proof[lay.off_certificate..lay.off_geometry];
    let current = final_rounds_g(&mut t, cert, s2.claim1.add(s2.rhs2.mul_f(lambda)), &mut r)?;
    let (eq, digits) = equality_tables(&r)?;
    let f_at = final_message_at_g(&proof[lay.off_final..lay.off_openings], &eq);
    let weights = PointWeights::new_raw(meta.digits(), meta.ood_points, &s1.z[..meta.ood_points])?;
    let w_at = weights.at_table_g_meta(meta, zk, &s1.alpha, s2.fold, s2.kappa, &r, &eq, &digits)?;
    let q_at = query_weight_mle_pairs(&s2.geo, &r, &digits, &s2.w);
    let combined = w_at.add_f(q_at.mul(lambda));
    if f_at.mul(combined) != current {
        return Err(Error::Relation);
    }
    let folded_root: [u8; 32] = proof[lay.off_folded_root..lay.off_round1].try_into().unwrap();
    merged_merkle_levels(meta.tree_levels(), lay, proof, &s2.queries, &s1.roots, &folded_root, hash)
}

/// Borrow-free, flat-public verifier pipeline split into three straight-line stages.
/// Called directly by the on-chain verifier program and targeted by Charon/Aeneas extraction.
#[inline(never)]
pub fn verify_flat<H: Digest32, E: FlatEvaluator, Z: ZkWeightsMeta>(
    meta: &ConfigMeta,
    seed_domain: &[u8],
    opening_domain: &[u8],
    public: &[u8],
    proof: &[u8],
    eval: &E,
    zk: &Z,
    hash: H,
) -> Result<(), Error> {
    meta.validate()?;
    let lay = match Layout::try_new_meta(meta) {
        Some(l) => l,
        None => return Err(Error::Config),
    };
    parse_and_scan_meta(meta, &lay, proof)?;
    let s1 = verify_stage1_semantic_ood_flat(meta, seed_domain, &lay, public, proof, eval, hash)?;
    let s2 = verify_stage2_opening_folds(meta, opening_domain, &lay, proof, &s1, hash)?;
    verify_stage3_final_merkle(meta, &lay, proof, &s1, &s2, zk, hash)
}

/// Verifies `proof`; with `out`, records the transcript challenges.
#[inline(never)]
pub fn verify_inner<H: Digest32, E: ConstraintEvaluator, Z: ZkWeights>(
    cfg: &Config,
    public: &[&[u8]],
    proof: &[u8],
    eval: &E,
    zk: &Z,
    hash: H,
    mut out: Option<&mut Challenges>,
) -> Result<(), Error> {
    cfg.validate()?;
    let lay = Layout::try_new(cfg).ok_or(Error::Config)?;
    parse_and_scan(cfg, &lay, proof)?;

    // Semantic phase.
    let sem = &proof[lay.off_semantic..lay.off_semantic + lay.semantic_bytes];
    let s = read_semantic(&lay, cfg, public, sem, eval, hash)?;
    let record_len = RECORD_HEADER + lay.claims_payload;
    let record = &sem[lay.semantic_bytes - record_len..];
    let mut z = [QuinticCirclePoint { x: F::ZERO, y: F::ZERO }; crate::config::MAX_OOD];
    let state = match sample_ood(cfg, s.state, lay.claims_row as u8, record, hash, &mut z) {
        Some(v) => v,
        None => return Err(Error::Semantic),
    };
    let z = &z[..cfg.ood_points];
    if let Some(o) = out.as_mut() {
        o.challenges = s.challenges.clone();
        o.alpha = s.alpha.clone();
        o.ood = z.to_vec();
    }
    // c1_root at [0..32]; the C2 root follows the records of the challenge rows before it.
    let c2_at = 32 + RECORD_HEADER * lay.c2_row + RECORD_HEADER;
    let roots: [[u8; 32]; 2] = [sem[..32].try_into().unwrap(), sem[c2_at..c2_at + 32].try_into().unwrap()];

    // Opening transcript.
    let ood_bytes = &proof[lay.off_ood..lay.off_inactive];
    let boundary_bytes = &proof[lay.off_inactive..lay.off_round0];
    let boundary = if cfg.zk.is_some() {
        match G::from_le_bytes(boundary_bytes) {
            Some(v) => v,
            None => return Err(Error::Parse),
        }
    } else {
        G::ZERO
    };
    let mut t = Transcript::new(hash, state, cfg.opening_domain, cfg.variant);
    let g = t.sample_affine_g(30, ood_bytes, lay.cols)?;
    let kappa = t.scalar_f(31, boundary_bytes, false);
    let alpha0 = t.scalar_g(32, &proof[lay.off_round0..lay.off_folded_root], false);
    let alpha1 = t.scalar_g(33, &proof[lay.off_folded_root..lay.off_final], false);
    let queries = t.queries(cfg, 34, &proof[lay.off_final..lay.off_openings])?;
    let rho = t.scalar_f(35, &[], false);
    let claim = batch_claim(cfg, &g, &s.values, ood_bytes, boundary, kappa)?;
    let opening_state = t.state;
    if let Some(o) = out.as_mut() {
        o.g = g.clone();
        o.kappa = kappa;
        o.fold = [alpha0, alpha1];
        o.queries = queries.clone();
        o.rho = rho;
        o.claim = claim;
        o.opening_state = opening_state;
    }

    // Folds.
    let geo = checked_geometry(cfg, &queries, &proof[lay.off_geometry..])?;
    let w = powers_f(rho, cfg.queries)?;
    let openings = &proof[lay.off_openings..lay.off_nodes];
    let proj = projected(&w, &geo)?;
    let merged = joint_base_g(cfg, &lay, openings, &g, &proj.circle)?;
    let fold = [alpha0, alpha1];
    let (lhs1, rhs1, rhs2) = line_sums_and_cubic_g(&lay, openings, &queries, &geo, &w, &proj.line, fold, merged)?;
    if lhs1 != rhs1 {
        return Err(Error::Query);
    }
    let claim0 = finish_relation_round_g(&proof[lay.off_round0..lay.off_folded_root], alpha0, claim);
    let claim1 = finish_relation_round_g(&proof[lay.off_round1..lay.off_final], alpha1, claim0);

    // Final sumcheck.
    let mut t = Transcript::resume(hash, opening_state);
    let mut cb = [0u8; 2 * G_BYTES];
    cb[..40].copy_from_slice(&claim1.to_le_bytes());
    cb[40..].copy_from_slice(&rhs2.to_le_bytes());
    let lambda = t.scalar_f(ROW_CLAIMS, &cb, false);
    let mut r = filled(cfg.final_rounds(), F::ZERO)?;
    let cert = &proof[lay.off_certificate..lay.off_geometry];
    let current = final_rounds_g(&mut t, cert, claim1.add(rhs2.mul_f(lambda)), &mut r)?;
    if let Some(o) = out.as_mut() {
        o.lambda = lambda;
        o.final_r = r.clone();
    }
    let (eq, digits) = equality_tables(&r)?;
    let f_at = final_message_at_g(&proof[lay.off_final..lay.off_openings], &eq);
    let weights = PointWeights::new(cfg, z)?;
    let w_at = weights.at_table_g(cfg, zk, &s.alpha, fold, kappa, &r, &eq, &digits)?;
    let q_at = query_weight_mle_pairs(&geo, &r, &digits, &w);
    let combined = w_at.add_f(q_at.mul(lambda));
    if f_at.mul(combined) != current {
        return Err(Error::Relation);
    }
    let folded_root: [u8; 32] = proof[lay.off_folded_root..lay.off_round1].try_into().unwrap();
    merged_merkle(cfg, &lay, proof, &queries, &roots, &folded_root, hash)
}

/// Verification stage returned by [`verify_explained`] (diagnostics only, off the
/// on-chain `verify` path).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum VerifyStage {
    Config,
    Parse,
    Semantic,
    Ood,
    Opening,
    Queries,
    Geometry,
    FirstFold,
    FinalCertificate,
    FinalRelation,
    Merkle,
}

/// Located-error verification for off-chain diagnostics: returns `Err((error, stage, detail))`
/// where `detail` is the semantic row index (`Semantic`), the tree index (`Merkle`: 0=C1, 1=C2,
/// 2=folded), or 0 otherwise. Never called on the on-chain [`crate::verify`] path.
pub fn verify_explained<H: Digest32, E: ConstraintEvaluator, Z: ZkWeights>(
    cfg: &Config,
    public: &[&[u8]],
    proof: &[u8],
    eval: &E,
    zk: &Z,
    hash: H,
) -> Result<(), (Error, VerifyStage, usize)> {
    cfg.validate().map_err(|e| (e, VerifyStage::Config, 0))?;
    let lay = Layout::try_new(cfg).ok_or((Error::Config, VerifyStage::Config, 0))?;
    parse_and_scan(cfg, &lay, proof).map_err(|e| (e, VerifyStage::Parse, 0))?;

    let sem = &proof[lay.off_semantic..lay.off_semantic + lay.semantic_bytes];
    let mut state = crate::semantic::seed(cfg, public, &sem[..32], hash)
        .map_err(|e| (e, VerifyStage::Config, 0))?;
    let nch = cfg.num_challenges();
    let n = cfg.log_rows as usize;
    let mut challenges = filled(nch, F::ZERO).map_err(|e| (e, VerifyStage::Semantic, 0))?;
    let mut alpha = filled(n, F::ZERO).map_err(|e| (e, VerifyStage::Semantic, 0))?;
    let mut running = F::ZERO;
    let mut at = 32usize;
    let mut row = 0usize;
    while row < lay.claims_row {
        let (end, next, sample, sum) =
            crate::semantic::read_row(&lay, cfg, row, sem, at, hash, state, running)
                .map_err(|e| (e, VerifyStage::Semantic, row))?;
        at = end;
        state = next;
        running = sum;
        if row < nch {
            challenges[row] = sample;
        } else {
            alpha[row - nch] = sample;
        }
        row += 1;
    }
    let tail = &sem[at..];
    let payload = crate::semantic::parse_record(&lay, cfg, lay.claims_row, tail)
        .map_err(|e| (e, VerifyStage::Semantic, lay.claims_row))?;
    let cols = lay.cols;
    let values = crate::semantic::decode_f_slice(payload, cfg.claim_sets() * cols)
        .map_err(|e| (e, VerifyStage::Semantic, lay.claims_row))?;
    let c = eval
        .evaluate(cfg, public, &values[..cfg.num_points * cols], &alpha, &challenges)
        .map_err(|_| (Error::Semantic, VerifyStage::Semantic, lay.claims_row))?;
    let expected = match cfg.zk {
        Some(zkl) => values[cfg.num_points * cols + zkl.mask_col].add(challenges[nch - 1].mul(c)),
        None => c,
    };
    if running != expected {
        return Err((Error::Semantic, VerifyStage::Semantic, lay.claims_row));
    }

    let record_len = RECORD_HEADER + lay.claims_payload;
    let record = &sem[lay.semantic_bytes - record_len..];
    let mut z = [QuinticCirclePoint { x: F::ZERO, y: F::ZERO }; crate::config::MAX_OOD];
    let state = sample_ood(cfg, state, lay.claims_row as u8, record, hash, &mut z)
        .ok_or((Error::Semantic, VerifyStage::Ood, 0))?;
    let z = &z[..cfg.ood_points];

    let c2_at = 32 + RECORD_HEADER * lay.c2_row + RECORD_HEADER;
    let roots: [[u8; 32]; 2] = [sem[..32].try_into().unwrap(), sem[c2_at..c2_at + 32].try_into().unwrap()];
    let ood_bytes = &proof[lay.off_ood..lay.off_inactive];
    let boundary_bytes = &proof[lay.off_inactive..lay.off_round0];
    let boundary = if cfg.zk.is_some() {
        G::from_le_bytes(boundary_bytes).ok_or((Error::Parse, VerifyStage::Opening, 0))?
    } else {
        G::ZERO
    };
    let mut t = Transcript::new(hash, state, cfg.opening_domain, cfg.variant);
    let g = t.sample_affine_g(30, ood_bytes, lay.cols).map_err(|e| (e, VerifyStage::Opening, 0))?;
    let kappa = t.scalar_f(31, boundary_bytes, false);
    let alpha0 = t.scalar_g(32, &proof[lay.off_round0..lay.off_folded_root], false);
    let alpha1 = t.scalar_g(33, &proof[lay.off_folded_root..lay.off_final], false);
    let queries = t.queries(cfg, 34, &proof[lay.off_final..lay.off_openings])
        .map_err(|e| (e, VerifyStage::Queries, 0))?;
    let rho = t.scalar_f(35, &[], false);
    let claim = batch_claim(cfg, &g, &values, ood_bytes, boundary, kappa)
        .map_err(|e| (e, VerifyStage::Opening, 0))?;
    let opening_state = t.state;

    let geo = checked_geometry(cfg, &queries, &proof[lay.off_geometry..])
        .map_err(|e| (e, VerifyStage::Geometry, 0))?;
    let w = powers_f(rho, cfg.queries).map_err(|e| (e, VerifyStage::FirstFold, 0))?;
    let openings = &proof[lay.off_openings..lay.off_nodes];
    let proj = projected(&w, &geo).map_err(|e| (e, VerifyStage::FirstFold, 0))?;
    let merged = joint_base_g(cfg, &lay, openings, &g, &proj.circle)
        .map_err(|e| (e, VerifyStage::FirstFold, 0))?;
    let fold = [alpha0, alpha1];
    let (lhs1, rhs1, rhs2) = line_sums_and_cubic_g(&lay, openings, &queries, &geo, &w, &proj.line, fold, merged)
        .map_err(|e| (e, VerifyStage::FirstFold, 0))?;
    if lhs1 != rhs1 {
        return Err((Error::Query, VerifyStage::FirstFold, 0));
    }
    let claim0 = finish_relation_round_g(&proof[lay.off_round0..lay.off_folded_root], alpha0, claim);
    let claim1 = finish_relation_round_g(&proof[lay.off_round1..lay.off_final], alpha1, claim0);

    let mut t = Transcript::resume(hash, opening_state);
    let mut cb = [0u8; 2 * G_BYTES];
    cb[..40].copy_from_slice(&claim1.to_le_bytes());
    cb[40..].copy_from_slice(&rhs2.to_le_bytes());
    let lambda = t.scalar_f(ROW_CLAIMS, &cb, false);
    let mut r = filled(cfg.final_rounds(), F::ZERO).map_err(|e| (e, VerifyStage::FinalCertificate, 0))?;
    let cert = &proof[lay.off_certificate..lay.off_geometry];
    let current = final_rounds_g(&mut t, cert, claim1.add(rhs2.mul_f(lambda)), &mut r)
        .map_err(|e| (e, VerifyStage::FinalCertificate, 0))?;
    let (eq, digits) = equality_tables(&r).map_err(|e| (e, VerifyStage::FinalRelation, 0))?;
    let f_at = final_message_at_g(&proof[lay.off_final..lay.off_openings], &eq);
    let weights = PointWeights::new(cfg, z).map_err(|e| (e, VerifyStage::FinalRelation, 0))?;
    let w_at = weights.at_table_g(cfg, zk, &alpha, fold, kappa, &r, &eq, &digits)
        .map_err(|e| (e, VerifyStage::FinalRelation, 0))?;
    let q_at = query_weight_mle_pairs(&geo, &r, &digits, &w);
    let combined = w_at.add_f(q_at.mul(lambda));
    if f_at.mul(combined) != current {
        return Err((Error::Relation, VerifyStage::FinalRelation, 0));
    }
    let folded_root: [u8; 32] = proof[lay.off_folded_root..lay.off_round1].try_into().unwrap();
    if let Err(e) = merged_merkle(cfg, &lay, proof, &queries, &roots, &folded_root, hash) {
        let all_roots = [&roots[0], &roots[1], &folded_root];
        let mut bad_tree = 0usize;
        for tr in 0..3 {
            if crate::merkle::walk_tree(cfg, &lay, proof, &queries, all_roots[tr], tr, hash).is_err() {
                bad_tree = tr;
                break;
            }
        }
        return Err((e, VerifyStage::Merkle, bad_tree));
    }
    Ok(())
}
