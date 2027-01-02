//! Proof wire layout: section table and the field at any byte offset
//! (`crates/solmath-stark/INTERFACE.md`, "Wire layout"; offsets from `solmath_stark::layout::Layout`).

use solmath_stark::layout::{Layout, FOLDED_LEAF_BYTES, F_BYTES, G_BYTES, HEADER_BYTES, RECORD_HEADER, ROUND_BYTES};
use solmath_stark::Config;
use std::fmt::Write;

/// Top-level proof sections, in wire order.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub enum Section {
    Header,
    /// The semantic section: C1 root, transcript records, sumcheck rounds, claims.
    Semantic,
    OodClaims,
    BoundaryClaim,
    FirstFoldRound,
    FoldedRoot,
    SecondFoldRound,
    FinalMessage,
    Openings,
    MerkleNodes,
    Certificate,
    Geometry,
}

impl Section {
    pub fn name(self) -> &'static str {
        match self {
            Section::Header => "header",
            Section::Semantic => "semantic",
            Section::OodClaims => "ood-claims",
            Section::BoundaryClaim => "boundary-claim",
            Section::FirstFoldRound => "first-fold-round",
            Section::FoldedRoot => "folded-root",
            Section::SecondFoldRound => "second-fold-round",
            Section::FinalMessage => "final-message",
            Section::Openings => "openings",
            Section::MerkleNodes => "merkle-nodes",
            Section::Certificate => "certificate",
            Section::Geometry => "geometry",
        }
    }
}

/// Part of the semantic section.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum SemanticPart {
    C1Root,
    /// Record header (tag, size) of a semantic row.
    RecordHeader { row: usize },
    C2Root,
    MaskSum,
    /// Round `round`, wire coefficient index `index` (wire order `c0, c2, c3, ..`).
    Round { round: usize, index: usize },
    Claim { set: usize, col: usize },
}

/// Part of one query's opening.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum OpeningPart {
    /// Fibre point `point` (0..4), claim column `col` (base or C1 extension).
    C1Leaf { point: usize, col: usize },
    C2Leaf { point: usize, col: usize },
    C1Salt,
    C2Salt,
    FoldedLeaf { position: usize },
    FoldedSalt,
}

/// The field containing one byte.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Field {
    pub section: Section,
    pub semantic: Option<SemanticPart>,
    pub query: Option<usize>,
    pub opening: Option<OpeningPart>,
    /// Index inside the section (OOD point and column, coefficient, element, slot and node, round, hint).
    pub index: Vec<usize>,
    /// Start and length of the smallest named field containing the byte.
    pub start: usize,
    pub len: usize,
    /// Readable name, for example `openings[3].c1_leaf.point[2].col[5]`.
    pub name: String,
}

/// Start offsets and tags of the semantic records.
pub fn semantic_records(cfg: &Config, lay: &Layout) -> Vec<(usize, u8, usize)> {
    let mut out = Vec::new();
    let mut at = HEADER_BYTES + 32;
    for row in 0..=lay.claims_row {
        let (tag, size) = lay.row_shape(cfg, row).unwrap_or((0, 0));
        out.push((at, tag, size));
        at += RECORD_HEADER + size;
    }
    out
}

const HINT_NAMES: [&str; 5] = ["inv_fibre_x", "inv_fibre_y", "inv_line_x0", "inv_line_x3", "inv_z"];
const ROUND_WIRE: [&str; 6] = ["c0", "c1", "c2", "c3", "c5", "c6"];

/// Name of the hint `k` of a query.
pub fn hint_name(k: usize) -> &'static str {
    HINT_NAMES[k]
}

/// The field containing byte `off`, or `None` past the end of the layout.
pub fn field_at(cfg: &Config, lay: &Layout, off: usize) -> Option<Field> {
    let mk = |section, start: usize, len: usize, name: String| Field {
        section,
        semantic: None,
        query: None,
        opening: None,
        index: Vec::new(),
        start,
        len,
        name,
    };
    if off >= lay.proof_bytes {
        return None;
    }
    if off < HEADER_BYTES {
        let (s, l, n) = match off {
            0..=7 => (0, 8, "header.magic"),
            8 => (8, 1, "header.variant"),
            _ => (9, 7, "header.reserved"),
        };
        return Some(mk(Section::Header, s, l, n.to_string()));
    }
    if off < lay.off_ood {
        let rel = off - HEADER_BYTES;
        if rel < 32 {
            let mut f = mk(Section::Semantic, HEADER_BYTES, 32, "semantic.c1_root".into());
            f.semantic = Some(SemanticPart::C1Root);
            return Some(f);
        }
        let nch = cfg.num_challenges();
        for (row, (at, _tag, size)) in semantic_records(cfg, lay).into_iter().enumerate() {
            if off < at || off >= at + RECORD_HEADER + size {
                continue;
            }
            if off < at + RECORD_HEADER {
                let mut f = mk(Section::Semantic, at, RECORD_HEADER, format!("semantic.row[{row}].record_header"));
                f.semantic = Some(SemanticPart::RecordHeader { row });
                return Some(f);
            }
            let p = at + RECORD_HEADER;
            let rel = off - p;
            let mut f;
            if row == lay.c2_row {
                f = mk(Section::Semantic, p, 32, "semantic.c2_root".into());
                f.semantic = Some(SemanticPart::C2Root);
            } else if row < lay.first_round_row {
                f = mk(Section::Semantic, p, F_BYTES, "semantic.mask_sum".into());
                f.semantic = Some(SemanticPart::MaskSum);
            } else if row < lay.claims_row {
                let round = row - nch;
                let index = rel / F_BYTES;
                let coeff = if index == 0 { 0 } else { index + 1 };
                f = mk(Section::Semantic, p + index * F_BYTES, F_BYTES, format!("semantic.round[{round}].c{coeff}"));
                f.semantic = Some(SemanticPart::Round { round, index });
            } else {
                let k = rel / F_BYTES;
                let (set, col) = (k / lay.cols, k % lay.cols);
                f = mk(Section::Semantic, p + k * F_BYTES, F_BYTES, format!("semantic.claims.set[{set}].col[{col}]"));
                f.semantic = Some(SemanticPart::Claim { set, col });
            }
            return Some(f);
        }
        return None;
    }
    if off < lay.off_inactive {
        let k = (off - lay.off_ood) / F_BYTES;
        let (pt, col) = (k / lay.cols, k % lay.cols);
        let mut f = mk(Section::OodClaims, lay.off_ood + k * F_BYTES, F_BYTES, format!("ood.point[{pt}].col[{col}]"));
        f.index = vec![pt, col];
        return Some(f);
    }
    if off < lay.off_round0 {
        return Some(mk(Section::BoundaryClaim, lay.off_inactive, G_BYTES, "boundary_claim".into()));
    }
    let round = |sec, base: usize, label: &str| {
        let k = (off - base) / G_BYTES;
        let mut f = mk(sec, base + k * G_BYTES, G_BYTES, format!("{label}.{}", ROUND_WIRE[k]));
        f.index = vec![k];
        f
    };
    if off < lay.off_folded_root {
        return Some(round(Section::FirstFoldRound, lay.off_round0, "fold_round[0]"));
    }
    if off < lay.off_round1 {
        return Some(mk(Section::FoldedRoot, lay.off_folded_root, 32, "folded_root".into()));
    }
    if off < lay.off_final {
        return Some(round(Section::SecondFoldRound, lay.off_round1, "fold_round[1]"));
    }
    if off < lay.off_openings {
        let k = (off - lay.off_final) / G_BYTES;
        let mut f = mk(Section::FinalMessage, lay.off_final + k * G_BYTES, G_BYTES, format!("final_message[{k}]"));
        f.index = vec![k];
        return Some(f);
    }
    if off < lay.off_nodes {
        let q = (off - lay.off_openings) / lay.opening;
        let qs = lay.off_openings + q * lay.opening;
        let rel = off - qs;
        let c1 = lay.c1_leaf;
        let c2 = lay.c2_leaf;
        let (part, start, len, name) = if rel < c1 {
            let point = rel / lay.c1_point;
            let r = rel % lay.c1_point;
            let (col, s, l) = if r < 4 * cfg.base_cols {
                (r / 4, r / 4 * 4, 4)
            } else {
                let e = (r - 4 * cfg.base_cols) / F_BYTES;
                (cfg.base_cols + cfg.c2_ext_cols + e, 4 * cfg.base_cols + e * F_BYTES, F_BYTES)
            };
            (OpeningPart::C1Leaf { point, col }, qs + point * lay.c1_point + s, l, format!("openings[{q}].c1_leaf.point[{point}].col[{col}]"))
        } else if rel < c1 + c2 {
            let r = rel - c1;
            let point = r / lay.c2_point;
            let e = (r % lay.c2_point) / F_BYTES;
            let col = cfg.base_cols + e;
            (OpeningPart::C2Leaf { point, col }, qs + c1 + point * lay.c2_point + e * F_BYTES, F_BYTES, format!("openings[{q}].c2_leaf.point[{point}].col[{col}]"))
        } else if rel < c1 + c2 + 32 {
            (OpeningPart::C1Salt, qs + c1 + c2, 32, format!("openings[{q}].c1_salt"))
        } else if rel < c1 + c2 + 64 {
            (OpeningPart::C2Salt, qs + c1 + c2 + 32, 32, format!("openings[{q}].c2_salt"))
        } else if rel < c1 + c2 + 64 + FOLDED_LEAF_BYTES {
            let position = (rel - c1 - c2 - 64) / G_BYTES;
            (OpeningPart::FoldedLeaf { position }, qs + c1 + c2 + 64 + position * G_BYTES, G_BYTES, format!("openings[{q}].folded_leaf.position[{position}]"))
        } else {
            (OpeningPart::FoldedSalt, qs + c1 + c2 + 64 + FOLDED_LEAF_BYTES, 32, format!("openings[{q}].folded_salt"))
        };
        let mut f = mk(Section::Openings, start, len, name);
        f.query = Some(q);
        f.opening = Some(part);
        return Some(f);
    }
    if off < lay.off_certificate {
        let slot = (0..3).find(|&s| off < lay.slot_off[s + 1]).unwrap_or(2);
        let node = (off - lay.slot_off[slot]) / 32;
        let tree = ["c1", "c2", "folded"][slot];
        let mut f = mk(Section::MerkleNodes, lay.slot_off[slot] + node * 32, 32, format!("merkle_nodes.{tree}[{node}]"));
        f.index = vec![slot, node];
        return Some(f);
    }
    if off < lay.off_geometry {
        let k = (off - lay.off_certificate) / G_BYTES;
        let (r, which) = (k / 2, if k % 2 == 0 { "c0" } else { "c2" });
        let mut f = mk(Section::Certificate, lay.off_certificate + k * G_BYTES, G_BYTES, format!("certificate.round[{r}].{which}"));
        f.index = vec![r, k % 2];
        return Some(f);
    }
    let k = (off - lay.off_geometry) / 4;
    let (q, h) = (k / 5, k % 5);
    let mut f = mk(Section::Geometry, lay.off_geometry + 4 * k, 4, format!("geometry[{q}].{}", HINT_NAMES[h]));
    f.query = Some(q);
    f.index = vec![q, h];
    Some(f)
}

/// `(section, start, length)` of every top-level section (empty sections omitted).
pub fn sections(cfg: &Config, lay: &Layout) -> Vec<(Section, usize, usize)> {
    let v = vec![
        (Section::Header, 0, HEADER_BYTES),
        (Section::Semantic, lay.off_semantic, lay.semantic_bytes),
        (Section::OodClaims, lay.off_ood, lay.off_inactive - lay.off_ood),
        (Section::BoundaryClaim, lay.off_inactive, lay.off_round0 - lay.off_inactive),
        (Section::FirstFoldRound, lay.off_round0, ROUND_BYTES),
        (Section::FoldedRoot, lay.off_folded_root, 32),
        (Section::SecondFoldRound, lay.off_round1, ROUND_BYTES),
        (Section::FinalMessage, lay.off_final, lay.off_openings - lay.off_final),
        (Section::Openings, lay.off_openings, lay.off_nodes - lay.off_openings),
        (Section::MerkleNodes, lay.off_nodes, lay.off_certificate - lay.off_nodes),
        (Section::Certificate, lay.off_certificate, lay.off_geometry - lay.off_certificate),
        (Section::Geometry, lay.off_geometry, lay.proof_bytes - lay.off_geometry),
    ];
    let _ = cfg;
    v.into_iter().filter(|s| s.2 > 0).collect()
}

/// Section containing byte `off`.
pub fn section_at(cfg: &Config, lay: &Layout, off: usize) -> Option<Section> {
    sections(cfg, lay).into_iter().find(|&(_, s, l)| off >= s && off < s + l).map(|s| s.0)
}

/// Text table of the wire layout for `cfg`.
pub fn dump(cfg: &Config, lay: &Layout) -> String {
    let mut s = String::new();
    let _ = writeln!(
        s,
        "proof layout: log_rows {}, log_blowup {}, columns {} ({} base, {} C2, {} C1), openings {}, zk {}, queries {}, ood points {}",
        cfg.log_rows,
        cfg.log_blowup,
        lay.cols,
        cfg.base_cols,
        cfg.c2_ext_cols,
        cfg.c1_ext_cols,
        cfg.num_points,
        if cfg.zk.is_some() { "yes" } else { "no" },
        cfg.queries,
        cfg.ood_points
    );
    let _ = writeln!(s, "{:>9} {:>9}  {}", "offset", "bytes", "field");
    let mut line = |off: usize, len: usize, name: String| {
        let _ = writeln!(s, "{off:>9} {len:>9}  {name}");
    };
    line(0, 8, "header.magic".into());
    line(8, 1, "header.variant".into());
    line(9, 7, "header.reserved (zero)".into());
    line(lay.off_semantic, 32, "semantic.c1_root".into());
    let nch = cfg.num_challenges();
    let recs = semantic_records(cfg, lay);
    let mut row = 0usize;
    while row < recs.len() {
        let (at, tag, size) = recs[row];
        if row < lay.first_round_row {
            let what = if row == lay.c2_row {
                "challenge row, C2 root (32)".to_string()
            } else if size > 0 {
                "mask-sum row (one F)".to_string()
            } else {
                "challenge row (empty)".to_string()
            };
            line(at, RECORD_HEADER + size, format!("semantic.row[{row}] tag {tag}: {what}"));
            row += 1;
        } else if row < lay.claims_row {
            line(
                at,
                cfg.log_rows as usize * (RECORD_HEADER + size),
                format!(
                    "semantic.row[{row}..={}] tag {tag}: sumcheck rounds 0 to {}, each {} + {} F (c0, c2..c{})",
                    lay.claims_row - 1,
                    cfg.log_rows - 1,
                    RECORD_HEADER,
                    cfg.sumcheck_degree,
                    cfg.sumcheck_degree
                ),
            );
            row = lay.claims_row;
        } else {
            line(
                at,
                RECORD_HEADER + size,
                format!("semantic.row[{row}] tag {tag}: claims, {} sets x {} columns F (set-major)", cfg.claim_sets(), lay.cols),
            );
            row += 1;
        }
    }
    let _ = nch;
    line(lay.off_ood, lay.off_inactive - lay.off_ood, format!("ood claims: {} points x {} columns F", cfg.ood_points, lay.cols));
    if cfg.zk.is_some() {
        line(lay.off_inactive, G_BYTES, "boundary claim (one G)".into());
    }
    line(lay.off_round0, ROUND_BYTES, "first fold round: c0 c1 c2 c3 c5 c6 (6 G)".into());
    line(lay.off_folded_root, 32, "folded root".into());
    line(lay.off_round1, ROUND_BYTES, "second fold round: c0 c1 c2 c3 c5 c6 (6 G)".into());
    line(lay.off_final, lay.off_openings - lay.off_final, format!("final message: {} G", cfg.final_len()));
    line(
        lay.off_openings,
        lay.off_nodes - lay.off_openings,
        format!("openings: {} queries x {} bytes", cfg.queries, lay.opening),
    );
    let q0 = lay.off_openings;
    line(q0, lay.c1_leaf, format!("  per query +0: C1 leaf, 4 points x ({} base lanes x 4 + {} C1 columns x 20)", cfg.base_cols, cfg.c1_ext_cols));
    line(q0 + lay.c1_leaf, lay.c2_leaf, format!("  per query +{}: C2 leaf, 4 points x {} columns x 20", lay.c1_leaf, cfg.c2_ext_cols));
    line(q0 + lay.c1_leaf + lay.c2_leaf, 32, format!("  per query +{}: C1 salt", lay.c1_leaf + lay.c2_leaf));
    line(q0 + lay.c1_leaf + lay.c2_leaf + 32, 32, format!("  per query +{}: C2 salt", lay.c1_leaf + lay.c2_leaf + 32));
    line(q0 + lay.c1_leaf + lay.c2_leaf + 64, FOLDED_LEAF_BYTES, format!("  per query +{}: folded leaf, 4 G", lay.c1_leaf + lay.c2_leaf + 64));
    line(
        q0 + lay.c1_leaf + lay.c2_leaf + 64 + FOLDED_LEAF_BYTES,
        32,
        format!("  per query +{}: folded salt", lay.c1_leaf + lay.c2_leaf + 64 + FOLDED_LEAF_BYTES),
    );
    for (t, name) in ["C1", "C2", "folded"].iter().enumerate() {
        line(lay.slot_off[t], lay.slot_off[t + 1] - lay.slot_off[t], format!("merkle nodes, {name} slot: {} x 32 (zero padded)", cfg.slot_nodes[t]));
    }
    line(lay.off_certificate, lay.off_geometry - lay.off_certificate, format!("final-sumcheck certificate: {} rounds x (c0, c2) G", cfg.final_rounds()));
    line(lay.off_geometry, lay.proof_bytes - lay.off_geometry, format!("geometry hints: {} queries x 5 M31 inverses", cfg.queries));
    let _ = writeln!(s, "{:>9}            total {} bytes", lay.proof_bytes, lay.proof_bytes);
    s
}
