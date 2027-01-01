//! The verifier pipeline (V2 `verify_unobserved_with_slices`).

use crate::config::Config;
use crate::error::Error;
use crate::evaluator::{ConstraintEvaluator, ZkWeights};
use crate::field::{DenseDot, Prepared, QuinticCirclePoint, F, G, P};
use crate::fold::{
    checked_geometry, equality_tables, final_message_at_g, final_rounds_g, finish_relation_round_g, joint_base_g,
    line_sums_and_cubic_g, projected, query_weight_mle_pairs, ROW_CLAIMS,
};
use crate::heap::filled;
use crate::layout::{Layout, G_BYTES, RECORD_HEADER};
use crate::merkle::merged_merkle;
use crate::semantic::{field_f, read_semantic};
use crate::transcript::{sample_ood, Transcript};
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
    for b in slice.chunks_exact(32) {
        let w0 = u64::from_le_bytes([b[0], b[1], b[2], b[3], b[4], b[5], b[6], b[7]]);
        let w1 = u64::from_le_bytes([b[8], b[9], b[10], b[11], b[12], b[13], b[14], b[15]]);
        let w2 = u64::from_le_bytes([b[16], b[17], b[18], b[19], b[20], b[21], b[22], b[23]]);
        let w3 = u64::from_le_bytes([b[24], b[25], b[26], b[27], b[28], b[29], b[30], b[31]]);
        bad |= w0 | w0.wrapping_add(ONES) | w1 | w1.wrapping_add(ONES) | w2 | w2.wrapping_add(ONES) | w3 | w3.wrapping_add(ONES);
    }
    let tail = &slice[slice.len() / 32 * 32..];
    for b in tail.chunks_exact(8) {
        let w = u64::from_le_bytes([b[0], b[1], b[2], b[3], b[4], b[5], b[6], b[7]]);
        bad |= w | w.wrapping_add(ONES);
    }
    if bad & HIGHS != 0 {
        return false;
    }
    let rem = &tail[tail.len() / 8 * 8..];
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

/// Proof length, header, and canonical M31 words of every section not checked on decode.
#[inline(never)]
pub fn parse_and_scan(cfg: &Config, lay: &Layout, proof: &[u8]) -> Result<(), Error> {
    if proof.len() != lay.proof_bytes || proof[..8] != cfg.magic || proof[8] != cfg.variant || proof[9..16] != [0u8; 7] {
        return Err(Error::Parse);
    }
    if !scan_words_canonical(&proof[lay.off_ood..lay.off_folded_root])
        || !scan_words_canonical(&proof[lay.off_round1..lay.off_openings])
    {
        return Err(Error::Parse);
    }
    let openings = &proof[lay.off_openings..lay.off_nodes];
    let leaves = lay.c1_leaf + lay.c2_leaf;
    let mut i = 0;
    while i < cfg.queries {
        let q = &openings[i * lay.opening..(i + 1) * lay.opening];
        if !scan_words_canonical(&q[..leaves])
            || !scan_words_canonical(&q[leaves + 64..leaves + 64 + crate::layout::FOLDED_LEAF_BYTES])
        {
            return Err(Error::Parse);
        }
        i += 1;
    }
    Ok(())
}

/// `claim = boundary + kappa * (h_0 + sum_{j>=1} g_j h_j)`, `h_j = sum_k kappa^k V_{k+1, j}`
/// over the claim sets then the OOD points.
#[inline(never)]
pub fn batch_claim(cfg: &Config, g: &[G], values: &[F], ood_bytes: &[u8], boundary: G, kappa: F) -> Result<G, Error> {
    let cols = g.len();
    let sets = cfg.claim_sets();
    let npts = cfg.ood_points;
    let p_kappa = Prepared::new(kappa);
    let mut h = filled(cols, F::ZERO)?;
    let mut j = 0usize;
    while j < cols {
        let mut v = field_f(ood_bytes, (npts - 1) * cols + j);
        let mut k = npts - 1;
        while k > 0 {
            k -= 1;
            v = p_kappa.mul_add(v, field_f(ood_bytes, k * cols + j));
        }
        let mut s = sets;
        while s > 0 {
            s -= 1;
            v = p_kappa.mul_add(v, values[s * cols + j]);
        }
        h[j] = v;
        j += 1;
    }
    let mut dot_lo = DenseDot::new();
    let mut j = 1usize;
    while j < cols {
        dot_lo.push(g[j].lo, h[j]);
        j += 1;
    }
    let lo = dot_lo.finish().add(h[0]);
    let mut dot_hi = DenseDot::new();
    let mut j = 1usize;
    while j < cols {
        dot_hi.push(g[j].hi, h[j]);
        j += 1;
    }
    let hi = dot_hi.finish();
    Ok(G::new(lo, hi).mul_f_add(kappa, boundary))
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
    let lay = Layout::new(cfg);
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
    let lay = Layout::new(cfg);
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
