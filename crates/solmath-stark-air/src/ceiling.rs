//! Static compute-unit ceiling of one `VERIFY` instruction, computed at registration
//! from the description alone.
//!
//! The ceiling is the interpreter's ceiling (`Info::cu_ceiling`, `AIR-FORMAT.md`
//! section 7) plus the masking weight cost (`mask_cost`) plus a linear model of the
//! verifier core's cost in the quantities that bound its loops. Each coefficient is the
//! per-unit cost of the functions that scale with that quantity in instruction-level
//! profiles of sBPF v3 executions, rounded up; SHA-256 syscall charges are carried by
//! the node, leaf and row terms. Data-dependent counts enter at their maximum: every
//! multiproof node at capacity, `ood_max_attempts` attempts per out-of-domain point,
//! `query_draws` draws.

use crate::air::{public_buffer_len, Air};
use solmath_stark::{Config, ConfigMeta};

/// Maximum `VERIFY` ceiling accepted at registration (`1,400,000 - CALLER_ALLOWANCE`).
pub const MAX_VERIFY_CEILING: u64 = 1_390_000;

/// Entry, account checks, description view, configuration, result hash, return data,
/// and the core's size-independent work.
pub const FIXED: u64 = 45_000;
/// Per query and M31 lane of the opened fibres (an extension column is five lanes).
pub const PER_QUERY_LANE: u64 = 195;
/// Per query and base column (joint base evaluation).
pub const PER_QUERY_BASE: u64 = 100;
/// Per column and claim set (claim decoding and batching).
pub const PER_COLUMN_SET: u64 = 240;
/// Per column (batching coefficient).
pub const PER_COLUMN: u64 = 340;
/// Per claim set and round (point weight tables).
pub const PER_SET_ROUND: u64 = 600;
/// Per sumcheck coefficient and round.
pub const PER_COEFF_ROUND: u64 = 195;
/// Per 100 bytes of proof (parsing and scanning).
pub const PER_100_PROOF_BYTES: u64 = 35;
/// Per query and final-message element.
pub const PER_QUERY_FINAL_ELEMENT: u64 = 17;
/// Per trace row (equality tables).
pub const PER_TRACE_ROW: u64 = 11;
/// Per query (line sums and folds).
pub const PER_QUERY: u64 = 2_600;
/// Per query and round (query weights).
pub const PER_QUERY_ROUND: u64 = 90;
/// Per multiproof node at capacity (parent hash syscall and bookkeeping).
pub const PER_NODE: u64 = 195;
/// Per leaf hash (three per query) and per two bytes of leaf data.
pub const PER_LEAF_HASH: u64 = 85;
/// Per semantic row (transcript hashing and sampling).
pub const PER_ROW: u64 = 400;
/// Per out-of-domain attempt.
pub const PER_OOD_ATTEMPT: u64 = 600;
/// Per query draw of the sampler.
pub const PER_DRAW: u64 = 150;
/// Per byte of public input (hashed twice, copied once).
pub const PER_PUBLIC_BYTE: u64 = 2;

/// Borrow-free variant of [`verify_ceiling`] taking [`ConfigMeta`].
pub fn verify_ceiling_meta(cfg: &ConfigMeta, interp: u64, desc_len: usize, public_len: usize) -> u64 {
    let n = cfg.log_rows as u64;
    let q = cfg.queries as u64;
    let cols = cfg.cols() as u64;
    let sets = (cfg.claim_sets() + cfg.ood_points) as u64;
    let lanes = cfg.base_cols as u64 + 5 * (cfg.c1_ext_cols + cfg.c2_ext_cols) as u64;
    let nodes = (cfg.slot_nodes[0] + cfg.slot_nodes[1] + cfg.slot_nodes[2]) as u64;
    let leaf = 4 * (4 * cfg.base_cols as u64 + 20 * cfg.c1_ext_cols as u64) + 80 * cfg.c2_ext_cols as u64 + 160 + 96;
    let proof = match solmath_stark::layout::Layout::try_new_meta(cfg) {
        Some(l) => l.proof_bytes as u64,
        None => 0,
    };
    let rows = cfg.num_challenges() as u64 + n + 1;
    FIXED
        + interp
        + PER_QUERY_LANE * q * lanes
        + PER_QUERY_BASE * q * cfg.base_cols as u64
        + PER_COLUMN_SET * cols * sets
        + PER_COLUMN * cols
        + PER_SET_ROUND * sets * n
        + PER_COEFF_ROUND * cfg.sumcheck_degree as u64 * n
        + PER_100_PROOF_BYTES * proof / 100
        + PER_QUERY_FINAL_ELEMENT * q * (1u64 << (n - 4))
        + PER_TRACE_ROW * (1u64 << n)
        + PER_QUERY * q
        + PER_QUERY_ROUND * q * n
        + PER_NODE * nodes
        + q * (3 * PER_LEAF_HASH + leaf / 2)
        + PER_ROW * rows
        + PER_OOD_ATTEMPT * cfg.ood_points as u64 * cfg.ood_max_attempts as u64
        + PER_DRAW * cfg.query_draws as u64
        + PER_PUBLIC_BYTE * public_len as u64
        + desc_len as u64 / 4
}

/// The `VERIFY` ceiling of a registered description with verifier configuration
/// `cfg`, interpreter ceiling `interp` (including `mask_cost` when masked),
/// description length `desc_len` and public input length `public_len`.
pub fn verify_ceiling(cfg: &Config, interp: u64, desc_len: usize, public_len: usize) -> u64 {
    verify_ceiling_meta(&cfg.meta(), interp, desc_len, public_len)
}

/// Prefix mask weights: two quintic products, one addition and indexing per
/// coefficient. The interpreter ceiling separately charges the active gate.
pub fn mask_cost(air: &Air) -> u64 {
    if air.declared() {
        let bytes = air.declaration();
        let n = air.log_rows as u64;
        let width = air.sumcheck_degree as u64 + 1;
        let boundary = 150 * ((1u64 << (n - 4)) + 16 * bytes[1] as u64);
        let powers = if bytes[0] == 0 {
            n * (3_000 + 350 * (width / 2))
        } else {
            650 * n * width
        };
        return 5_000 + boundary + powers;
    }
    if !air.masked {
        return 0;
    }
    2_000 + 600 * air.log_rows as u64 * (air.sumcheck_degree as u64 + 1)
}

/// Convenience helper: the full `VERIFY` ceiling of `air` with verifier
/// configuration `cfg` and interpreter ceiling `cu_ceiling`.
pub fn air_verify_ceiling(air: &Air, cfg: &Config, cu_ceiling: u64) -> u64 {
    verify_ceiling(cfg, cu_ceiling + mask_cost(air), air.bytes.len(), public_buffer_len(air))
}
