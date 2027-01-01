//! Byte layout of a proof, derived from a [`Config`].

use crate::config::Config;

pub const F_BYTES: usize = 20;
pub const G_BYTES: usize = 40;
pub const HEADER_BYTES: usize = 16;
pub const RECORD_HEADER: usize = 5;
pub const FOLD_ROUND_COEFFS: usize = 6;
pub const ROUND_BYTES: usize = FOLD_ROUND_COEFFS * G_BYTES;
pub const FOLDED_LEAF_BYTES: usize = 4 * G_BYTES;

#[derive(Clone, Copy, Debug)]
pub struct Layout {
    pub cols: usize,
    pub semantic_rows: usize,
    /// Row index of the C2-root row, of the ZK mask-sum row (if any), of the first round and of the claims row.
    pub c2_row: usize,
    pub first_round_row: usize,
    pub claims_row: usize,
    pub round_payload: usize,
    pub claims_payload: usize,
    pub semantic_bytes: usize,
    pub c1_point: usize,
    pub c1_leaf: usize,
    pub c2_point: usize,
    pub c2_leaf: usize,
    pub opening: usize,
    pub off_semantic: usize,
    pub off_ood: usize,
    pub off_inactive: usize,
    pub off_round0: usize,
    pub off_folded_root: usize,
    pub off_round1: usize,
    pub off_final: usize,
    pub off_openings: usize,
    pub off_nodes: usize,
    pub slot_off: [usize; 4],
    pub off_certificate: usize,
    pub off_geometry: usize,
    pub proof_bytes: usize,
}

impl Layout {
    pub fn new(cfg: &Config) -> Layout {
        let cols = cfg.cols();
        let challenges = cfg.num_challenges();
        let c2_row = cfg.pre_c2_challenges;
        let first_round_row = challenges;
        let claims_row = challenges + cfg.log_rows as usize;
        let round_payload = cfg.sumcheck_degree * F_BYTES;
        let claims_payload = cfg.claim_sets() * cols * F_BYTES;
        // c1_root, challenge rows, rounds, claims row.
        let mut semantic_bytes = 32 + challenges * RECORD_HEADER + 32;
        if cfg.zk.is_some() {
            semantic_bytes += F_BYTES;
        }
        semantic_bytes += cfg.log_rows as usize * (RECORD_HEADER + round_payload);
        semantic_bytes += RECORD_HEADER + claims_payload;
        let c1_point = 4 * cfg.base_cols + F_BYTES * cfg.c1_ext_cols;
        let c2_point = F_BYTES * cfg.c2_ext_cols;
        let c1_leaf = 4 * c1_point;
        let c2_leaf = 4 * c2_point;
        let opening = c1_leaf + c2_leaf + 32 + 32 + FOLDED_LEAF_BYTES + 32;
        let off_semantic = HEADER_BYTES;
        let off_ood = off_semantic + semantic_bytes;
        let off_inactive = off_ood + cfg.ood_points * cols * F_BYTES;
        let off_round0 = off_inactive + if cfg.zk.is_some() { G_BYTES } else { 0 };
        let off_folded_root = off_round0 + ROUND_BYTES;
        let off_round1 = off_folded_root + 32;
        let off_final = off_round1 + ROUND_BYTES;
        let off_openings = off_final + cfg.final_len() * G_BYTES;
        let off_nodes = off_openings + cfg.queries * opening;
        let s0 = off_nodes;
        let s1 = s0 + 32 * cfg.slot_nodes[0];
        let s2 = s1 + 32 * cfg.slot_nodes[1];
        let s3 = s2 + 32 * cfg.slot_nodes[2];
        let off_certificate = s3;
        let off_geometry = off_certificate + cfg.final_rounds() * 2 * G_BYTES;
        let proof_bytes = off_geometry + cfg.queries * 20;
        Layout {
            cols,
            semantic_rows: cfg.semantic_rows(),
            c2_row,
            first_round_row,
            claims_row,
            round_payload,
            claims_payload,
            semantic_bytes,
            c1_point,
            c1_leaf,
            c2_point,
            c2_leaf,
            opening,
            off_semantic,
            off_ood,
            off_inactive,
            off_round0,
            off_folded_root,
            off_round1,
            off_final,
            off_openings,
            off_nodes,
            slot_off: [s0, s1, s2, s3],
            off_certificate,
            off_geometry,
            proof_bytes,
        }
    }

    /// `(tag, payload size)` of semantic row `row`.
    #[inline(always)]
    pub fn row_shape(&self, cfg: &Config, row: usize) -> Option<(u8, usize)> {
        if row < self.first_round_row {
            if row == self.c2_row {
                Some((1, 32))
            } else if cfg.zk.is_some() && row + 1 == self.first_round_row {
                Some((2, F_BYTES))
            } else {
                Some((0, 0))
            }
        } else if row < self.claims_row {
            Some((2, self.round_payload))
        } else if row == self.claims_row {
            Some((3, self.claims_payload))
        } else {
            None
        }
    }
}
