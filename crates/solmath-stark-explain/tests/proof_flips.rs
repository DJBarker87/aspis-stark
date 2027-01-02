//! Proof diagnostics against the verifier core, on the Fibonacci and Poseidon2-chain demo
//! circuits at two sizes each.
//!
//! (a) 5,000 sampled single-bit flips per proof (fixed seed) and one flip in every section:
//!     the report's verdict equals `solmath_stark::verify`'s, the walk reaches the core's error
//!     variant, and the reported stage is the one predicted from the flipped byte:
//!
//!     Local sections (the stage is the check of the flipped field itself):
//!       header -> parse; semantic record headers -> transcript; a limb made non-canonical ->
//!       encoding (sumcheck for a round coefficient, claims for a claim, transcript for the
//!       mask sum, geometry for a hint); geometry hints -> geometry; an opened C1/C2 value or
//!       the folded value at the query's own position -> first-fold; the other three folded
//!       values -> final-relation; salts and multiproof nodes -> merkle; the final-sumcheck
//!       certificate -> final-relation.
//!     Non-local sections (a changed byte changes every later challenge, so the first check
//!     that fails is downstream of the field):
//!       C1 root, C2 root, mask sum, sumcheck rounds and claims (all absorbed before the
//!       terminal check) -> terminal-relation; OOD claims, boundary claim, both fold rounds,
//!       folded root and final message (absorbed before the query positions are drawn) ->
//!       geometry, with the cause naming the changed transcript rows.

mod common;
use solmath_stark::layout::Layout;
use solmath_stark::{Digest32, NoZk};
use solmath_stark_explain::layout::{field_at, OpeningPart, Section, SemanticPart};
use solmath_stark_explain::{explain_proof, reference_verdict, Report, Stage};
use solmath_stark_prover::air::{config_from_air, AirEvaluator};
use solmath_stark_prover::Sha256;
use common::*;

const P: u32 = 0x7fff_ffff;

struct Ctx {
    case: Case,
    queries: Vec<u32>,
}

fn ctx(case: Case) -> Ctx {
    let air = solmath_stark_air::view(&case.air).unwrap();
    let cfg = config_from_air(&air, Sha256.digest(&[&case.air]));
    let mut ch = solmath_stark::Challenges::default();
    solmath_stark::verify_recording(&cfg, &[&case.public], &case.proof, &AirEvaluator { air }, &NoZk, Sha256, &mut ch).expect("honest proof");
    Ctx { queries: ch.queries, case }
}

#[derive(Debug, PartialEq)]
struct Want {
    stage: Stage,
    local: bool,
}

/// Whether claim `(set, col)` enters the terminal relation: a column the program loads at
/// that opening, or the mask column of the mask claim set.
fn enters_terminal(air_bytes: &[u8], set: usize, col: usize) -> bool {
    use solmath_stark_air::builder::{decode, Instr};
    let d = decode(air_bytes).unwrap();
    if set >= d.openings.len() {
        return d.protocol.zk == Some(col as u16);
    }
    d.program.iter().any(|i| match *i {
        Instr::LdCol { col: c, open, .. } => open as usize == set && c as usize == col,
        Instr::LdCols { col: c, m, open, .. } => open as usize == set && col >= c as usize && col < (c + m) as usize,
        _ => false,
    })
}

/// The stage a flip of `bit` at `pos` must be reported at, from the protocol alone.
fn expected(c: &Ctx, pos: usize, bit: usize) -> Want {
    let air = solmath_stark_air::view(&c.case.air).unwrap();
    let cfg = config_from_air(&air, [0; 32]);
    let lay = Layout::new(&cfg);
    let f = field_at(&cfg, &lay, pos).unwrap();
    let word = f.start + (pos - f.start) / 4 * 4;
    let old = u32::from_le_bytes(c.case.proof[word..word + 4].try_into().unwrap());
    let new = old ^ (1u32 << (8 * (pos - word) + bit));
    let nc = new >= P;
    let l = |stage| Want { stage, local: true };
    let nl = |stage| Want { stage, local: false };
    match f.section {
        Section::Header => l(Stage::Parse),
        Section::Semantic => match f.semantic.unwrap() {
            SemanticPart::RecordHeader { .. } => l(Stage::Transcript),
            SemanticPart::C1Root | SemanticPart::C2Root => nl(Stage::TerminalRelation),
            SemanticPart::MaskSum => if nc { l(Stage::Transcript) } else { nl(Stage::TerminalRelation) },
            SemanticPart::Round { .. } => if nc { l(Stage::Sumcheck) } else { nl(Stage::TerminalRelation) },
            SemanticPart::Claim { set, col } => {
                if nc {
                    l(Stage::Claims)
                } else if enters_terminal(&c.case.air, set, col) {
                    nl(Stage::TerminalRelation)
                } else {
                    // A claim the constraints do not read: only the batched opening binds it,
                    // through the transcript (the claims row is absorbed before the OOD points).
                    nl(Stage::Geometry)
                }
            }
        },
        Section::OodClaims | Section::BoundaryClaim | Section::FirstFoldRound | Section::SecondFoldRound | Section::FinalMessage => {
            if nc { l(Stage::Encoding) } else { nl(Stage::Geometry) }
        }
        Section::FoldedRoot => nl(Stage::Geometry),
        Section::Openings => match f.opening.unwrap() {
            OpeningPart::C1Leaf { .. } | OpeningPart::C2Leaf { .. } => if nc { l(Stage::Encoding) } else { l(Stage::FirstFold) },
            OpeningPart::C1Salt | OpeningPart::C2Salt | OpeningPart::FoldedSalt => l(Stage::Merkle),
            OpeningPart::FoldedLeaf { position } => {
                if nc {
                    l(Stage::Encoding)
                } else if position as u32 == c.queries[f.query.unwrap()] & 3 {
                    l(Stage::FirstFold)
                } else {
                    l(Stage::FinalRelation)
                }
            }
        },
        Section::MerkleNodes => l(Stage::Merkle),
        Section::Certificate => if nc { l(Stage::Encoding) } else { l(Stage::FinalRelation) },
        Section::Geometry => l(Stage::Geometry),
    }
}

/// Checks one flipped proof; returns the report.
fn check_flip(c: &Ctx, pos: usize, bit: usize) -> Report {
    let mut p = c.case.proof.clone();
    p[pos] ^= 1 << bit;
    let what = format!("{} byte {pos} bit {bit}", c.case.name);
    let reference = reference_verdict(&c.case.air, &[&c.case.public], &p);
    let r = explain_proof(&c.case.air, &[&c.case.public], &p, None);
    assert_eq!(r.accepted, reference.is_ok(), "{what}");
    assert!(!r.accepted, "{what}: a flipped proof was accepted");
    assert!(r.consistent, "{what}: walk and core disagree\n{}", r.to_text());
    let f = r.failure.as_ref().expect("failure");
    assert!(!f.cause.contains("not located") && !f.cause.is_empty(), "{what}\n{}", r.to_text());
    let want = expected(c, pos, bit);
    assert_eq!(f.stage, want.stage, "{what} (local {})\n{}", want.local, r.to_text());
    check_location(c, pos, &r, &what);
    r
}

/// The location fields of a local failure point at the flipped field.
fn check_location(c: &Ctx, pos: usize, r: &Report, what: &str) {
    let air = solmath_stark_air::view(&c.case.air).unwrap();
    let cfg = config_from_air(&air, [0; 32]);
    let lay = Layout::new(&cfg);
    let fld = field_at(&cfg, &lay, pos).unwrap();
    let f = r.failure.as_ref().unwrap();
    let loc = &f.location;
    let word = fld.start + (pos - fld.start) / 4 * 4;
    match f.stage {
        Stage::Parse => assert_eq!(loc.byte_offset, Some(pos), "{what}"),
        Stage::Encoding | Stage::Sumcheck | Stage::Claims => {
            assert_eq!(loc.byte_offset, Some(word), "{what}\n{}", r.to_text());
            assert_eq!(loc.field.as_deref(), Some(fld.name.as_str()), "{what}");
        }
        Stage::Transcript => assert!(loc.transcript_row.is_some() && loc.byte_offset.is_some(), "{what}"),
        Stage::Geometry if fld.section == Section::Geometry => {
            assert_eq!(loc.query, fld.query, "{what}\n{}", r.to_text());
            assert_eq!(loc.byte_offset, Some(word), "{what}");
            assert!(f.cause.contains("geometry hint"), "{what}\n{}", r.to_text());
        }
        Stage::Geometry => {
            assert!(f.cause.contains("transcript after the semantic phase differs"), "{what}\n{}", r.to_text());
            let rows = match fld.section {
                Section::OodClaims | Section::BoundaryClaim | Section::FirstFoldRound => "rows 30 to 32",
                Section::FoldedRoot => "folded root was altered",
                Section::Semantic => "claimed value the constraints do not read",
                _ => "rows 33 and 34",
            };
            assert!(f.cause.contains(rows), "{what}: expected '{rows}'\n{}", r.to_text());
        }
        Stage::FirstFold => {
            assert_eq!(loc.query, fld.query, "{what}\n{}", r.to_text());
            let tree = match fld.opening.unwrap() {
                OpeningPart::C1Leaf { .. } => "C1",
                OpeningPart::C2Leaf { .. } => "C2",
                _ => "folded",
            };
            assert_eq!(loc.tree.as_deref(), Some(tree), "{what}\n{}", r.to_text());
        }
        Stage::FinalRelation => {
            if fld.section == Section::Openings {
                assert_eq!(loc.tree.as_deref(), Some("folded"), "{what}\n{}", r.to_text());
            } else {
                assert!(f.cause.contains("certificate"), "{what}\n{}", r.to_text());
            }
        }
        Stage::Merkle => {
            let tree = match (fld.section, fld.opening) {
                (Section::Openings, Some(OpeningPart::C1Salt)) => "C1",
                (Section::Openings, Some(OpeningPart::C2Salt)) => "C2",
                (Section::Openings, _) => "folded",
                _ => ["C1", "C2", "folded"][fld.index[0]],
            };
            assert_eq!(loc.tree.as_deref(), Some(tree), "{what}\n{}", r.to_text());
        }
        Stage::TerminalRelation => {
            let want = match fld.semantic {
                Some(SemanticPart::C1Root) => "C1 root",
                Some(SemanticPart::C2Root) => "C2 root",
                _ => "transcript differs from the prover's",
            };
            assert!(f.cause.contains(want), "{what}: expected '{want}'\n{}", r.to_text());
        }
        _ => {}
    }
}

fn run_case(c: &Ctx, samples: usize, seed: u64) -> std::collections::BTreeMap<(&'static str, bool), usize> {
    let mut rng = Rng(seed);
    let mut hist = std::collections::BTreeMap::new();
    for _ in 0..samples {
        let pos = rng.below(c.case.proof.len());
        let bit = rng.below(8);
        let r = check_flip(c, pos, bit);
        let w = expected(c, pos, bit);
        *hist.entry((r.failure.unwrap().stage.name(), w.local)).or_insert(0) += 1;
    }
    hist
}

#[test]
fn sampled_bit_flips() {
    let cases: Vec<Ctx> = cases().into_iter().map(ctx).collect();
    std::thread::scope(|s| {
        for (i, c) in cases.iter().enumerate() {
            s.spawn(move || {
                let t = std::time::Instant::now();
                let hist = run_case(c, 5000, 0xf1170000 + i as u64);
                eprintln!("{}: 5000 flips in {:.1?}: {:?}", c.case.name, t.elapsed(), hist);
            });
        }
    });
}

#[test]
fn one_flip_in_every_section_and_field_kind() {
    for case in cases() {
        let c = ctx(case);
        let air = solmath_stark_air::view(&c.case.air).unwrap();
        let cfg = config_from_air(&air, [0; 32]);
        let lay = Layout::new(&cfg);
        // The first byte, the middle byte and the last byte of every section; bit 0 and the
        // top bit of each.
        for (sec, start, len) in solmath_stark_explain::layout::sections(&cfg, &lay) {
            for pos in [start, start + len / 2, start + len - 1] {
                for bit in [0usize, 7] {
                    let r = check_flip(&c, pos, bit);
                    let _ = sec;
                    let _ = r;
                }
            }
        }
        // Every semantic record header, every geometry hint coordinate of query 0, every part of
        // opening 0.
        for (row, (at, _, _)) in solmath_stark_explain::layout::semantic_records(&cfg, &lay).into_iter().enumerate() {
            let _ = row;
            check_flip(&c, at, 0);
            check_flip(&c, at + 1, 3);
        }
        for k in 0..5 {
            check_flip(&c, lay.off_geometry + 4 * k, 1);
        }
        let q0 = lay.off_openings;
        for off in [0, lay.c1_leaf, lay.c1_leaf + lay.c2_leaf, lay.c1_leaf + lay.c2_leaf + 32, lay.c1_leaf + lay.c2_leaf + 64, lay.c1_leaf + lay.c2_leaf + 104, lay.c1_leaf + lay.c2_leaf + 144, lay.c1_leaf + lay.c2_leaf + 184, lay.opening - 1] {
            check_flip(&c, q0 + off, 2);
        }
    }
}
