//! The circuit-specific interfaces: constraint evaluation and (optionally) the
//! mask and boundary weights. See `INTERFACE.md`.

use crate::config::{Config, ConfigMeta};
use crate::error::EvalError;
use crate::field::F;

/// Nested-borrow-free constraint evaluator taking flat pre-concatenated public bytes.
/// Used by the translated on-chain verifier [`crate::verify_flat`] and prover.
pub trait FlatEvaluator {
    fn evaluate_flat(
        &self,
        public: &[u8],
        claims: &[F],
        point: &[F],
        challenges: &[F],
    ) -> Result<F, EvalError>;
}

/// Circuit-specific constraint evaluation at the sumcheck point.
///
/// The verifier calls `evaluate` exactly once per proof, after the last sumcheck
/// round and before the out-of-domain sampler, and compares the returned value `C`
/// with the sumcheck's final claim:
///
/// * without ZK: `final_claim == C`;
/// * with ZK:    `final_claim == mask_claim + zeta * C`, where `mask_claim` is the
///   claim of column `zk.mask_col` at the mask point and `zeta` is the last challenge.
pub trait ConstraintEvaluator {
    /// * `public`: the public-input pieces exactly as passed to [`crate::verify`]
    ///   (already hashed into the transcript seed; their meaning is the caller's).
    /// * `claims`: `cfg.num_points * cfg.cols()` values, point-major:
    ///   `claims[p * cols + c]` is the multilinear evaluation of column `c` at the
    ///   opening point of `cfg.points[p]`. All canonical.
    /// * `point`: the sumcheck point `alpha`, `cfg.log_rows` values; `point[0]` is the
    ///   most significant row bit. The opening point of `Next`/`Xor` offsets is
    ///   derived from it by [`crate::points::opening_point`].
    /// * `challenges`: `cfg.num_challenges()` transcript challenges in row order
    ///   (row 0 first; the C2-root row is row `cfg.pre_c2_challenges`; with ZK the
    ///   last entry is the mask-row challenge `zeta`).
    fn evaluate(
        &self,
        cfg: &Config,
        public: &[&[u8]],
        claims: &[F],
        point: &[F],
        challenges: &[F],
    ) -> Result<F, EvalError>;
}

/// Opening weights of the boundary (inactive-row) claim and of the mask
/// point. Called only when `cfg.zk` is `Some`.
pub trait ZkWeights {
    /// `m` is all zero on entry (the ZK weights are its first contribution).
    /// Adds to the 4x4 fold-position matrix `m` (indexed `[first-fold position][second-fold
    /// position]`, positions in the `PERM` basis of the folds) the weights of
    ///
    /// * the boundary claim (batching kind 0, coefficient 1), and
    /// * the mask point (batching kind `1 + cfg.num_points`, coefficient `k_mask`),
    ///
    /// evaluated at the final-sumcheck equality table `eq` (`cfg.final_len()` entries,
    /// coefficient order) for the sumcheck point `alpha`.
    fn accumulate(&self, cfg: &Config, m: &mut [[F; 4]; 4], alpha: &[F], eq: &[F], k_mask: F);
}

/// Borrow-free opening weights trait taking [`ConfigMeta`] (used by [`crate::verify_flat`]).
pub trait ZkWeightsMeta {
    fn accumulate_meta(&self, meta: &ConfigMeta, m: &mut [[F; 4]; 4], alpha: &[F], eq: &[F], k_mask: F);
}

/// Zero weights for a disabled mask. With `zk = None` the core skips this call.
pub struct NoZk;

impl ZkWeights for NoZk {
    #[inline(always)]
    fn accumulate(&self, _cfg: &Config, _m: &mut [[F; 4]; 4], _alpha: &[F], _eq: &[F], _k_mask: F) {}
}

impl ZkWeightsMeta for NoZk {
    #[inline(always)]
    fn accumulate_meta(&self, _meta: &ConfigMeta, _m: &mut [[F; 4]; 4], _alpha: &[F], _eq: &[F], _k_mask: F) {}
}
