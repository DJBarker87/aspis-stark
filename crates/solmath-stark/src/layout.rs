//! Byte layout of a proof, derived from a [`Config`].

use crate::config::{Config, ConfigMeta};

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

struct SemanticLayout {
    cols: usize,
    c2_row: usize,
    first_round_row: usize,
    claims_row: usize,
    semantic_rows: usize,
    round_payload: usize,
    claims_payload: usize,
    semantic_bytes: usize,
}

struct LeafLayout {
    c1_point: usize,
    c2_point: usize,
    c1_leaf: usize,
    c2_leaf: usize,
    opening: usize,
}

struct HeadOffsets {
    off_semantic: usize,
    off_ood: usize,
    off_inactive: usize,
    off_round0: usize,
    off_folded_root: usize,
    off_round1: usize,
    off_final: usize,
    final_rounds: usize,
    off_openings: usize,
    off_nodes: usize,
}

struct TailOffsets {
    slot_off: [usize; 4],
    off_certificate: usize,
    off_geometry: usize,
    proof_bytes: usize,
}

#[inline(always)]
fn semantic_layout(cfg: &ConfigMeta) -> Option<SemanticLayout> {
    let has_zk = cfg.zk.is_some();
    let zk_one = if has_zk { 1usize } else { 0usize };
    let zk_f = if has_zk { F_BYTES } else { 0usize };
    let cols = cfg.base_cols.checked_add(cfg.c2_ext_cols)?.checked_add(cfg.c1_ext_cols)?;
    let challenges = cfg
        .pre_c2_challenges
        .checked_add(cfg.post_c2_challenges)?
        .checked_add(zk_one)?;
    let c2_row = cfg.pre_c2_challenges;
    let first_round_row = challenges;
    let claims_row = challenges.checked_add(cfg.log_rows as usize)?;
    let semantic_rows = claims_row.checked_add(1)?;
    let round_payload = cfg.sumcheck_degree.checked_mul(F_BYTES)?;
    let claim_sets = cfg.num_points.checked_add(zk_one)?;
    let claims_payload = claim_sets.checked_mul(cols)?.checked_mul(F_BYTES)?;
    let round_total = (cfg.log_rows as usize).checked_mul(RECORD_HEADER.checked_add(round_payload)?)?;
    let claims_rec = RECORD_HEADER.checked_add(claims_payload)?;
    let semantic_bytes = 64usize
        .checked_add(challenges.checked_mul(RECORD_HEADER)?)?
        .checked_add(zk_f)?
        .checked_add(round_total)?
        .checked_add(claims_rec)?;
    Some(SemanticLayout {
        cols,
        c2_row,
        first_round_row,
        claims_row,
        semantic_rows,
        round_payload,
        claims_payload,
        semantic_bytes,
    })
}

#[inline(always)]
fn leaf_layout(cfg: &ConfigMeta) -> Option<LeafLayout> {
    let c1_point = 4usize
        .checked_mul(cfg.base_cols)?
        .checked_add(F_BYTES.checked_mul(cfg.c1_ext_cols)?)?;
    let c2_point = F_BYTES.checked_mul(cfg.c2_ext_cols)?;
    let c1_leaf = 4usize.checked_mul(c1_point)?;
    let c2_leaf = 4usize.checked_mul(c2_point)?;
    let opening = c1_leaf
        .checked_add(c2_leaf)?
        .checked_add(32 + 32 + FOLDED_LEAF_BYTES + 32)?;
    Some(LeafLayout { c1_point, c2_point, c1_leaf, c2_leaf, opening })
}

#[inline(always)]
fn head_offsets(cfg: &ConfigMeta, cols: usize, semantic_bytes: usize, opening: usize) -> Option<HeadOffsets> {
    let zk_g = if cfg.zk.is_some() { G_BYTES } else { 0usize };
    let off_semantic = HEADER_BYTES;
    let off_ood = off_semantic.checked_add(semantic_bytes)?;
    let ood_bytes = cfg.ood_points.checked_mul(cols)?.checked_mul(F_BYTES)?;
    let off_inactive = off_ood.checked_add(ood_bytes)?;
    let off_round0 = off_inactive.checked_add(zk_g)?;
    let off_folded_root = off_round0.checked_add(ROUND_BYTES)?;
    let off_round1 = off_folded_root.checked_add(32)?;
    let off_final = off_round1.checked_add(ROUND_BYTES)?;
    let final_rounds = cfg.log_rows.checked_sub(4)? as usize;
    let final_len = 1usize.checked_shl(final_rounds as u32)?;
    let off_openings = off_final.checked_add(final_len.checked_mul(G_BYTES)?)?;
    let off_nodes = off_openings.checked_add(cfg.queries.checked_mul(opening)?)?;
    Some(HeadOffsets {
        off_semantic,
        off_ood,
        off_inactive,
        off_round0,
        off_folded_root,
        off_round1,
        off_final,
        final_rounds,
        off_openings,
        off_nodes,
    })
}

#[inline(always)]
fn tail_offsets(cfg: &ConfigMeta, off_nodes: usize, final_rounds: usize) -> Option<TailOffsets> {
    let s0 = off_nodes;
    let s1 = s0.checked_add(32usize.checked_mul(cfg.slot_nodes[0])?)?;
    let s2 = s1.checked_add(32usize.checked_mul(cfg.slot_nodes[1])?)?;
    let s3 = s2.checked_add(32usize.checked_mul(cfg.slot_nodes[2])?)?;
    let off_certificate = s3;
    let off_geometry = off_certificate.checked_add(final_rounds.checked_mul(2 * G_BYTES)?)?;
    let proof_bytes = off_geometry.checked_add(cfg.queries.checked_mul(20)?)?;
    Some(TailOffsets {
        slot_off: [s0, s1, s2, s3],
        off_certificate,
        off_geometry,
        proof_bytes,
    })
}

impl Layout {
    /// Fallible layout constructor over borrow-free [`ConfigMeta`], split into
    /// four straight-line stages.
    pub fn try_new_meta(cfg: &ConfigMeta) -> Option<Layout> {
        let sem = semantic_layout(cfg)?;
        let leaf = leaf_layout(cfg)?;
        let head = head_offsets(cfg, sem.cols, sem.semantic_bytes, leaf.opening)?;
        let tail = tail_offsets(cfg, head.off_nodes, head.final_rounds)?;
        Some(Layout {
            cols: sem.cols,
            semantic_rows: sem.semantic_rows,
            c2_row: sem.c2_row,
            first_round_row: sem.first_round_row,
            claims_row: sem.claims_row,
            round_payload: sem.round_payload,
            claims_payload: sem.claims_payload,
            semantic_bytes: sem.semantic_bytes,
            c1_point: leaf.c1_point,
            c1_leaf: leaf.c1_leaf,
            c2_point: leaf.c2_point,
            c2_leaf: leaf.c2_leaf,
            opening: leaf.opening,
            off_semantic: head.off_semantic,
            off_ood: head.off_ood,
            off_inactive: head.off_inactive,
            off_round0: head.off_round0,
            off_folded_root: head.off_folded_root,
            off_round1: head.off_round1,
            off_final: head.off_final,
            off_openings: head.off_openings,
            off_nodes: head.off_nodes,
            slot_off: tail.slot_off,
            off_certificate: tail.off_certificate,
            off_geometry: tail.off_geometry,
            proof_bytes: tail.proof_bytes,
        })
    }

    /// Fallible layout constructor using checked arithmetic; returns `None` if
    /// any offset or size overflows `usize` (never happens for a `Config` that
    /// passes [`Config::validate`]).
    pub fn try_new(cfg: &Config) -> Option<Layout> {
        Layout::try_new_meta(&cfg.meta())
    }

    pub fn new(cfg: &Config) -> Layout {
        Layout::try_new(cfg).expect("Layout::new overflow; call Config::validate first")
    }

    /// `(tag, payload size)` of semantic row `row` (borrow-free).
    #[inline(always)]
    pub fn row_shape_zk(&self, has_zk: bool, row: usize) -> Option<(u8, usize)> {
        if row < self.first_round_row {
            if row == self.c2_row {
                Some((1, 32))
            } else if has_zk && row + 1 == self.first_round_row {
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

    /// `(tag, payload size)` of semantic row `row`.
    #[inline(always)]
    pub fn row_shape(&self, cfg: &Config, row: usize) -> Option<(u8, usize)> {
        self.row_shape_zk(cfg.zk.is_some(), row)
    }
}
