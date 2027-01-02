//! `explain_proof`: re-runs verification stage by stage with the core's public functions and
//! reports the first failed check.
//!
//! The verdict of a [`Report`] is always the reference verdict ([`reference_verdict`]): the
//! description must pass `solmath_stark_air::validate`, and then `solmath_stark::verify` decides,
//! with the configuration of `solmath_stark_air::stark_config`, `air_binding =
//! Hash(SHA-256(description))`, the AIR interpreter as evaluator and `air.weights()`
//! (exactly as `prove_air verify`). The walk below calls the core's public functions
//! (`parse_and_scan`, `semantic::read_row`, `verify::batch_claim`, `merkle::walk_tree`)
//! directly to locate the failure.

use crate::desc::explain_description;
use crate::layout::{field_at, hint_name, Field};
use crate::report::{Failure, Location, Report, SourceMap, Stage, Subject};
use solmath_stark::config::MAX_OOD;
use solmath_stark::domain::{cmul, correction, doublem, fibre_point, line_node, mulm, P32};
use solmath_stark::field::{circle_point_from_param_f, ordinary_sample_f, QuinticCirclePoint, F, G, P};
use solmath_stark::fold::{
    checked_geometry, equality_tables, final_message_at_g, final_rounds_g, finish_relation_round_g, joint_base_g,
    line_sums_and_cubic_g, projected, query_weight_mle_pairs, Geometry, ROW_CLAIMS,
};
use solmath_stark::layout::{Layout, FOLDED_LEAF_BYTES, F_BYTES, G_BYTES, RECORD_HEADER};
use solmath_stark::merkle::{merged_merkle, walk_tree, WalkError};
use solmath_stark::semantic::{field_f, parse_record, read_row, seed, MAX_PUBLIC_PIECES};
use solmath_stark::transcript::{sample_ood, Transcript};
use solmath_stark::verify::{batch_claim, parse_and_scan};
use solmath_stark::weights::{powers_f, PointWeights};
use solmath_stark::{AirBinding, Config, ConstraintEvaluator, Digest32, Error, EvalError, RowOffset};
use solmath_stark_air::air::{public_buffer_len, Air};
use sha2::Digest;

#[derive(Clone, Copy)]
struct Sha256Digest;

impl Digest32 for Sha256Digest {
    fn digest(&self, parts: &[&[u8]]) -> [u8; 32] {
        let mut h = sha2::Sha256::new();
        for p in parts {
            h.update(p);
        }
        h.finalize().into()
    }
    fn digest_into(&self, parts: &[&[u8]], out: &mut [u8; 32]) {
        *out = self.digest(parts);
    }
}

struct AirEvaluator<'a> {
    air: Air<'a>,
}

impl ConstraintEvaluator for AirEvaluator<'_> {
    fn evaluate(&self, _cfg: &Config, public: &[&[u8]], claims: &[F], point: &[F], challenges: &[F]) -> Result<F, EvalError> {
        solmath_stark_air::interface::evaluate_pieces(&self.air, public, claims, point, challenges).map_err(|_| EvalError)
    }
}

const H: Sha256Digest = Sha256Digest;

/// Why the reference rejects: the description is invalid, or the core rejects the proof.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Rejection {
    Description(solmath_stark_air::Error),
    Verify(Error),
}

/// The reference verdict: `validate`, then `solmath_stark::verify` as `prove_air verify` runs it.
pub fn reference_verdict(desc: &[u8], public: &[&[u8]], proof: &[u8]) -> Result<(), Rejection> {
    solmath_stark_air::validate(desc).map_err(Rejection::Description)?;
    let air = solmath_stark_air::view(desc).map_err(Rejection::Description)?;
    let cfg = solmath_stark_air::stark_config(&air, AirBinding::Hash(H.digest(&[desc])));
    solmath_stark::verify(&cfg, public, proof, &AirEvaluator { air }, &air.weights(), H).map_err(Rejection::Verify)
}

/// A failure found by the walk, with the core error it corresponds to.
struct Fail {
    core: Option<Error>,
    f: Failure,
}

fn fail(core: Error, f: Failure) -> Box<Fail> {
    Box::new(Fail { core: Some(core), f })
}

type Step<T> = Result<T, Box<Fail>>;

fn fmt_f(v: F) -> String {
    format!("[{}, {}, {}, {}, {}]", v.0[0], v.0[1], v.0[2], v.0[3], v.0[4])
}

fn fmt_g(v: G) -> String {
    format!("({} + {} i)", fmt_f(v.lo), fmt_f(v.hi))
}

fn hex(b: &[u8]) -> String {
    b.iter().map(|x| format!("{x:02x}")).collect()
}

fn rd_u32(b: &[u8], at: usize) -> u32 {
    u32::from_le_bytes([b[at], b[at + 1], b[at + 2], b[at + 3]])
}

/// Explains why `proof` is accepted or rejected for the circuit `desc` and the public input
/// pieces `public`. `names` optionally names constraint lanes and instructions.
pub fn explain_proof(desc: &[u8], public: &[&[u8]], proof: &[u8], names: Option<&SourceMap>) -> Report {
    let reference = reference_verdict(desc, public, proof);
    let mut report = Report {
        subject: Subject::Proof,
        accepted: reference.is_ok(),
        reference_error: match reference {
            Ok(()) => None,
            Err(Rejection::Description(e)) => Some(format!("{e:?}")),
            Err(Rejection::Verify(e)) => Some(format!("{e:?}")),
        },
        reference: match reference {
            Err(Rejection::Description(_)) => "solmath_stark_air::validate".into(),
            _ => "solmath_stark::verify".into(),
        },
        failure: None,
        consistent: true,
        facts: Vec::new(),
        notes: Vec::new(),
    };
    // Description.
    let d = explain_description(desc, false);
    if !d.accepted {
        let mut f = d.failure.unwrap_or_else(|| Failure::new(Stage::Description, "description", "the description is invalid", "the circuit description fails validation"));
        f.attach_names(names);
        report.failure = Some(f);
        report.consistent = matches!(reference, Err(Rejection::Description(_))) && d.consistent;
        return report;
    }
    let air = match solmath_stark_air::view(desc) {
        Ok(a) => a,
        Err(_) => {
            report.consistent = false;
            return report;
        }
    };
    let air_id = H.digest(&[desc]);
    let cfg = solmath_stark_air::stark_config(&air, AirBinding::Hash(air_id));
    let lay = Layout::new(&cfg);
    report.facts.push(("circuit id".into(), hex(&air_id)));
    report.facts.push((
        "configuration".into(),
        format!(
            "log_rows {}, log_blowup {}, {} columns, {} queries, {} OOD points, zk {}",
            cfg.log_rows,
            cfg.log_blowup,
            cfg.cols(),
            cfg.queries,
            cfg.ood_points,
            if cfg.zk.is_some() { "yes" } else { "no" }
        ),
    ));
    report.facts.push(("proof bytes".into(), format!("{} (this configuration: {})", proof.len(), lay.proof_bytes)));
    if let Err(e) = solmath_stark_air::register(desc) {
        report.notes.push(format!(
            "the description passes validate but not register ({e:?}); an on-chain verifier only verifies registered circuits"
        ));
    }
    let ctx = Ctx { air, cfg, lay, public, proof };
    let walked = walk(&ctx);
    let walk_core = match &walked {
        Ok(()) => None,
        Err(b) => b.core,
    };
    let ref_core = match reference {
        Ok(()) => None,
        Err(Rejection::Verify(e)) => Some(e),
        Err(Rejection::Description(_)) => Some(Error::Config),
    };
    report.consistent = walk_core == ref_core;
    if let Err(b) = walked {
        let mut f = b.f;
        f.attach_names(names);
        if let Some(n) = names {
            // Lane names for the terminal relation.
            if f.stage == Stage::TerminalRelation {
                for (i, s) in &n.constraints {
                    f.names.push(format!("constraint {i}: {}{}", s.name, s.location.as_ref().map(|l| format!(" ({l})")).unwrap_or_default()));
                }
            }
        }
        report.failure = Some(f);
    }
    report
}

struct Ctx<'a> {
    air: Air<'a>,
    cfg: Config<'a>,
    lay: Layout,
    public: &'a [&'a [u8]],
    proof: &'a [u8],
}

impl<'a> Ctx<'a> {
    fn field(&self, off: usize) -> Option<Field> {
        field_at(&self.cfg, &self.lay, off)
    }
    fn locate(&self, off: usize) -> impl FnOnce(&mut Location) + '_ {
        let fld = self.field(off).map(|f| f.name);
        move |l: &mut Location| {
            l.byte_offset = Some(off);
            l.field = fld;
        }
    }
}

// ------------------------------------------------------------------------------------------
// The walk.

fn walk(c: &Ctx) -> Step<()> {
    let cfg = &c.cfg;
    let lay = &c.lay;
    let proof = c.proof;
    if cfg.validate().is_err() {
        return Err(fail(Error::Config, config_failure(cfg)));
    }
    if parse_and_scan(cfg, lay, proof).is_err() {
        return Err(fail(Error::Parse, parse_failure(c)));
    }
    let sem = &proof[lay.off_semantic..lay.off_semantic + lay.semantic_bytes];
    let s = semantic(c, sem)?;
    if let Some(f) = s.terminal {
        return Err(f);
    }

    // Out-of-domain points.
    let record = &sem[lay.semantic_bytes - (RECORD_HEADER + lay.claims_payload)..];
    let mut z = [QuinticCirclePoint { x: F::ZERO, y: F::ZERO }; MAX_OOD];
    let state = match sample_ood(cfg, s.state, lay.claims_row as u8, record, H, &mut z) {
        Some(v) => v,
        None => return Err(fail(Error::Semantic, ood_failure(c, s.state, record))),
    };
    let z = &z[..cfg.ood_points];

    let op = opening_transcript(c, sem, state, &s.values)?;

    // Geometry.
    let geo = match checked_geometry(cfg, &op.queries, &proof[lay.off_geometry..]) {
        Ok(g) => g,
        Err(e) => return Err(fail(e, geometry_failure(c, &op))),
    };

    // First fold.
    let w = powers_f(op.rho, cfg.queries).map_err(alloc)?;
    let openings = &proof[lay.off_openings..lay.off_nodes];
    let proj = projected(&w, &geo).map_err(alloc)?;
    let merged = joint_base_g(cfg, lay, openings, &op.g, &proj.circle).map_err(alloc)?;
    let fold = [op.alpha0, op.alpha1];
    let (lhs1, rhs1, rhs2) = line_sums_and_cubic_g(lay, openings, &op.queries, &geo, &w, &proj.line, fold, merged).map_err(alloc)?;
    if lhs1 != rhs1 {
        return Err(fail(Error::Query, first_fold_failure(c, &op, &geo, lhs1, rhs1)));
    }
    let claim0 = finish_relation_round_g(&proof[lay.off_round0..lay.off_folded_root], op.alpha0, op.claim);
    let claim1 = finish_relation_round_g(&proof[lay.off_round1..lay.off_final], op.alpha1, claim0);

    // Final sumcheck.
    let mut t = Transcript::resume(H, op.opening_state);
    let mut cb = [0u8; 2 * G_BYTES];
    cb[..40].copy_from_slice(&claim1.to_le_bytes());
    cb[40..].copy_from_slice(&rhs2.to_le_bytes());
    let lambda = t.scalar_f(ROW_CLAIMS, &cb, false);
    let mut r = vec![F::ZERO; cfg.final_rounds()];
    let cert = &proof[lay.off_certificate..lay.off_geometry];
    let current = match final_rounds_g(&mut t, cert, claim1.add(rhs2.mul_f(lambda)), &mut r) {
        Ok(v) => v,
        Err(e) => return Err(fail(e, certificate_failure(c))),
    };
    let (eq, digits) = equality_tables(&r).map_err(alloc)?;
    let f_at = final_message_at_g(&proof[lay.off_final..lay.off_openings], &eq);
    let weights = PointWeights::new(cfg, z).map_err(alloc)?;
    let w_at = weights.at_table_g(cfg, &c.air.weights(), &s.alpha, fold, op.kappa, &r, &eq, &digits).map_err(alloc)?;
    let q_at = query_weight_mle_pairs(&geo, &r, &digits, &w);
    let combined = w_at.add_f(q_at.mul(lambda));
    if f_at.mul(combined) != current {
        return Err(fail(Error::Relation, final_relation_failure(c, &op, f_at.mul(combined), current)));
    }

    // Merkle.
    let folded_root: [u8; 32] = proof[lay.off_folded_root..lay.off_round1].try_into().unwrap();
    if merged_merkle(cfg, lay, proof, &op.queries, &op.roots, &folded_root, H).is_err() {
        let (e, f) = merkle_failure(c, &op.queries);
        return Err(fail(e, f));
    }
    Ok(())
}

fn alloc(e: Error) -> Box<Fail> {
    fail(e, Failure::new(Stage::Allocation, "allocation", "an allocation failed", "the host ran out of memory"))
}

// ------------------------------------------------------------------------------------------
// Configuration.

fn config_failure(cfg: &Config) -> Failure {
    let n = cfg.log_rows;
    let mk = |check: &str, msg: String| {
        Failure::new(
            Stage::Configuration,
            check,
            msg,
            "the circuit description produces a verifier configuration outside the limits of this verifier core",
        )
    };
    if n < 8 || n > 20 || n % 2 != 0 {
        return mk("log-rows", format!("log_rows {n} is not an even number from 8 to 20"));
    }
    if cfg.log_blowup < 1 || n + cfg.log_blowup > 28 {
        return mk("domain-size", format!("log_rows + log_blowup = {} exceeds 28 (or log_blowup is 0)", n + cfg.log_blowup));
    }
    if cfg.fold_log_arity != [2, 2] {
        return mk("fold-arity", format!("fold arities {:?} are not [2, 2]", cfg.fold_log_arity));
    }
    if cfg.base_cols == 0 || cfg.c2_ext_cols == 0 || cfg.cols() > 255 {
        return mk("columns", format!("column counts {} base, {} C2, {} C1 (need at least one base and one C2 column, at most 255)", cfg.base_cols, cfg.c2_ext_cols, cfg.c1_ext_cols));
    }
    if cfg.num_points == 0 || cfg.num_points > 4 || cfg.points[0] != RowOffset::Current {
        return mk("openings", "the opening points are not 1 to 4 with the identity first".into());
    }
    if cfg.post_c2_challenges == 0 || cfg.semantic_rows() > 64 {
        return mk("transcript-rows", format!("{} semantic rows (at most 64) or no challenge after the C2 root", cfg.semantic_rows()));
    }
    if cfg.sumcheck_degree < 2 {
        return mk("sumcheck-degree", "sumcheck_degree is below 2".into());
    }
    if cfg.queries == 0 || cfg.queries > 64 || cfg.query_blocks == 0 || cfg.query_draws > 8 * cfg.query_blocks || cfg.query_draws < cfg.queries {
        return mk("query-sampler", format!("queries {}, query_blocks {}, query_draws {} violate 1 <= queries <= query_draws <= 8 query_blocks, queries <= 64", cfg.queries, cfg.query_blocks, cfg.query_draws));
    }
    if cfg.ood_points == 0 || cfg.ood_points > 4 || cfg.ood_max_attempts == 0 {
        return mk("ood-sampler", "ood_points must be 1 to 4 and ood_max_attempts at least 1".into());
    }
    mk("config", "Config::validate rejects the configuration".into())
}

// ------------------------------------------------------------------------------------------
// Parse and canonical encoding.

fn first_bad_word(proof: &[u8], start: usize, end: usize) -> Option<usize> {
    let mut at = start;
    while at + 4 <= end {
        if rd_u32(proof, at) >= P {
            return Some(at);
        }
        at += 4;
    }
    None
}

/// Lengths a proof would have with other query counts or blowups (same circuit otherwise).
fn length_matches(cfg: &Config, len: usize) -> Vec<String> {
    let mut out = Vec::new();
    let depth = (cfg.log_rows + cfg.log_blowup - 2) as usize;
    let scaled = cfg.slot_nodes.iter().all(|&s| s == cfg.queries * depth);
    for b in 1..=(28 - cfg.log_rows) {
        for q in 1..=64usize {
            if q == cfg.queries && b == cfg.log_blowup {
                continue;
            }
            let mut c = *cfg;
            c.queries = q;
            c.log_blowup = b;
            if scaled {
                let d = (cfg.log_rows + b - 2) as usize;
                c.slot_nodes = [q * d; 3];
            }
            if Layout::new(&c).proof_bytes == len {
                let mut what = Vec::new();
                if q != cfg.queries {
                    what.push(format!("{q} queries instead of {}", cfg.queries));
                }
                if b != cfg.log_blowup {
                    what.push(format!("log_blowup {b} instead of {}", cfg.log_blowup));
                }
                out.push(what.join(" and "));
            }
        }
    }
    out
}

fn parse_failure(c: &Ctx) -> Failure {
    let (cfg, lay, proof) = (&c.cfg, &c.lay, c.proof);
    let want = lay.proof_bytes;
    if proof.len() != want {
        let got = proof.len();
        let (check, cause, off) = if got < want {
            (
                "proof-truncated",
                format!("the proof is truncated: expected {want} bytes for this configuration, got {got}"),
                got,
            )
        } else {
            (
                "proof-extended",
                format!("the proof is too long: expected {want} bytes for this configuration, got {got} ({} extra)", got - want),
                want,
            )
        };
        let mut f = Failure::new(Stage::Parse, check, "the proof length equals the length of the wire layout for this configuration", cause)
            .expect(format!("{want} bytes"), format!("{got} bytes"))
            .at(|l| {
                l.byte_offset = Some(off);
                l.field = field_at(cfg, lay, off.min(want.saturating_sub(1))).map(|f| f.name);
            });
        let m = length_matches(cfg, got);
        if !m.is_empty() {
            f.cause = format!("the proof was made for a different configuration: its length matches this circuit with {}", m[0]);
            for x in m.iter().take(3) {
                f = f.detail(format!("a {got}-byte proof matches this circuit with {x}"));
            }
        }
        return f;
    }
    if proof[..8] != cfg.magic {
        let at = (0..8).find(|&i| proof[i] != cfg.magic[i]).unwrap_or(0);
        return Failure::new(
            Stage::Parse,
            "header-magic",
            "the proof header magic equals the magic of the circuit description",
            "the proof was made for a different circuit or its header was altered",
        )
        .expect(String::from_utf8_lossy(&cfg.magic).into_owned(), String::from_utf8_lossy(&proof[..8]).into_owned())
        .at(c.locate(at));
    }
    if proof[8] != cfg.variant {
        return Failure::new(
            Stage::Parse,
            "header-variant",
            "the proof header variant byte equals the variant of the circuit description",
            "the proof was made for a different circuit or its header was altered",
        )
        .expect(cfg.variant.to_string(), proof[8].to_string())
        .at(c.locate(8));
    }
    if let Some(i) = (9..16).find(|&i| proof[i] != 0) {
        return Failure::new(Stage::Parse, "header-reserved", "the seven reserved header bytes are zero", "the proof header was altered")
            .expect("0", proof[i].to_string())
            .at(c.locate(i));
    }
    // Canonical words, in the core's scan order.
    let mut regions: Vec<(usize, usize)> = vec![(lay.off_ood, lay.off_folded_root), (lay.off_round1, lay.off_openings)];
    let leaves = lay.c1_leaf + lay.c2_leaf;
    for i in 0..cfg.queries {
        let q = lay.off_openings + i * lay.opening;
        regions.push((q, q + leaves));
        regions.push((q + leaves + 64, q + leaves + 64 + FOLDED_LEAF_BYTES));
    }
    for (s, e) in regions {
        if let Some(at) = first_bad_word(proof, s, e) {
            let v = rd_u32(proof, at);
            let fld = c.field(at);
            let mut f = Failure::new(
                Stage::Encoding,
                "non-canonical-field-element",
                "every 32-bit limb of a field element is below p = 2^31 - 1",
                format!("proof bytes were altered after proving: the limb at byte {at} is not a canonical M31 value"),
            )
            .expect("a value below 2147483647", v.to_string())
            .at(c.locate(at));
            if let Some(fl) = fld {
                f.location.query = fl.query;
            }
            return f;
        }
    }
    Failure::new(Stage::Parse, "parse", "parse_and_scan rejects the proof", "not located")
}

// ------------------------------------------------------------------------------------------
// Semantic phase (mirror of `semantic::read_semantic`, which does not expose per-row state).

struct SemOut {
    alpha: Vec<F>,
    values: Vec<F>,
    #[allow(dead_code)]
    challenges: Vec<F>,
    state: [u8; 32],
    /// Set when only the terminal relation failed; `state` etc. are still valid.
    terminal: Option<Box<Fail>>,
}

fn non_canonical_limb(bytes: &[u8]) -> Option<usize> {
    (0..bytes.len() / 4).map(|i| 4 * i).find(|&at| rd_u32(bytes, at) >= P)
}

fn semantic(c: &Ctx, sem: &[u8]) -> Step<SemOut> {
    let (cfg, lay) = (&c.cfg, &c.lay);
    let base = lay.off_semantic;
    if c.public.len() > MAX_PUBLIC_PIECES {
        return Err(fail(
            Error::Config,
            Failure::new(
                Stage::Configuration,
                "public-pieces",
                format!("the public input is passed as at most {MAX_PUBLIC_PIECES} pieces"),
                format!("the public input was passed as {} pieces; concatenate them", c.public.len()),
            ),
        ));
    }
    if cfg.seed_domain.len() > 160 {
        return Err(fail(
            Error::Config,
            Failure::new(
                Stage::Configuration,
                "seed-domain-length",
                "the seed domain is at most 160 bytes (solmath_stark::semantic::seed)",
                format!(
                    "the circuit declares a {}-byte seed domain; the description format admits 255 but the verifier core accepts at most 160, so every proof for this circuit is rejected",
                    cfg.seed_domain.len()
                ),
            )
            .expect("at most 160 bytes", format!("{} bytes", cfg.seed_domain.len())),
        ));
    }
    let mut state = match seed(cfg, c.public, &sem[..32], H) {
        Ok(s) => s,
        Err(e) => return Err(fail(e, Failure::new(Stage::Configuration, "seed", "the transcript seed accepts the inputs", "not located"))),
    };
    let nch = cfg.num_challenges();
    let n = cfg.log_rows as usize;
    let mut challenges = vec![F::ZERO; nch];
    let mut alpha = vec![F::ZERO; n];
    let mut running = F::ZERO;
    let mut at = 32usize;
    for row in 0..lay.claims_row {
        match read_row(lay, cfg, row, sem, at, H, state, running) {
            Ok((end, next, sample, sum)) => {
                at = end;
                state = next;
                running = sum;
                if row < nch {
                    challenges[row] = sample;
                } else {
                    alpha[row - nch] = sample;
                }
            }
            Err(_) => {
                let (tag, size) = lay.row_shape(cfg, row).unwrap();
                let record = &sem[at..at + RECORD_HEADER + size];
                if parse_record(lay, cfg, row, record).is_err() {
                    return Err(fail(Error::Semantic, record_failure(c, row, base + at, tag, size, record)));
                }
                let payload = &record[RECORD_HEADER..];
                if row < lay.first_round_row {
                    let off = base + at + RECORD_HEADER + non_canonical_limb(payload).unwrap_or(0);
                    return Err(fail(
                        Error::Semantic,
                        Failure::new(
                            Stage::Transcript,
                            "mask-sum-encoding",
                            "the mask-sum row holds a canonical field element",
                            format!("proof bytes were altered after proving: the limb at byte {off} is not a canonical M31 value"),
                        )
                        .expect("a value below 2147483647", rd_u32(c.proof, off).to_string())
                        .at(c.locate(off))
                        .at(|l| l.transcript_row = Some(row)),
                    ));
                } else {
                    let round = row - nch;
                    let rel = non_canonical_limb(payload).unwrap_or(0);
                    let off = base + at + RECORD_HEADER + rel;
                    let idx = rel / F_BYTES;
                    let coeff = if idx == 0 { 0 } else { idx + 1 };
                    return Err(fail(
                        Error::Semantic,
                        Failure::new(
                            Stage::Sumcheck,
                            "round-coefficient-encoding",
                            format!("every coefficient of sumcheck round {round} is a canonical field element"),
                            format!("proof bytes were altered after proving: coefficient c{coeff} of round {round} has a limb that is not a canonical M31 value"),
                        )
                        .expect("a value below 2147483647", rd_u32(c.proof, off).to_string())
                        .at(c.locate(off))
                        .at(|l| {
                            l.round = Some(round);
                            l.transcript_row = Some(row);
                        }),
                    ));
                }
            }
        }
    }
    let (tag, size) = lay.row_shape(cfg, lay.claims_row).unwrap();
    let tail = &sem[at..];
    if parse_record(lay, cfg, lay.claims_row, tail).is_err() {
        return Err(fail(Error::Semantic, record_failure(c, lay.claims_row, base + at, tag, size, tail)));
    }
    let payload = &tail[RECORD_HEADER..];
    if let Some(rel) = non_canonical_limb(payload) {
        let off = base + at + RECORD_HEADER + rel;
        let k = rel / F_BYTES;
        return Err(fail(
            Error::Semantic,
            Failure::new(
                Stage::Claims,
                "claim-encoding",
                "every claimed column value is a canonical field element",
                format!(
                    "proof bytes were altered after proving: the claimed value of column {} in claim set {} has a limb that is not a canonical M31 value",
                    k % lay.cols,
                    k / lay.cols
                ),
            )
            .expect("a value below 2147483647", rd_u32(c.proof, off).to_string())
            .at(c.locate(off))
            .at(|l| l.transcript_row = Some(lay.claims_row)),
        ));
    }
    let values: Vec<F> = (0..cfg.claim_sets() * lay.cols).map(|i| field_f(payload, i)).collect();

    // Constraint evaluation.
    let pubs: Vec<u8> = c.public.concat();
    let claims = &values[..cfg.num_points * lay.cols];
    let outputs = match solmath_stark_air::eval::run(&c.air, &pubs, claims, &alpha, &challenges) {
        Ok(o) => o,
        Err(_) => return Err(fail(Error::Semantic, public_failure(c, &pubs))),
    };
    let cval = solmath_stark_air::eval::combine(&c.air, &outputs, &alpha, &challenges);
    let expected = match cfg.zk {
        Some(zk) => values[cfg.num_points * lay.cols + zk.mask_col].add(challenges[nch - 1].mul(cval)),
        None => cval,
    };
    let mut out = SemOut { alpha, values, challenges, state, terminal: None };
    if running != expected {
        let f = terminal_failure(c, sem, &out, running, expected, &outputs);
        out.terminal = Some(fail(Error::Semantic, f));
    }
    Ok(out)
}

fn record_failure(c: &Ctx, row: usize, off: usize, tag: u8, size: usize, record: &[u8]) -> Failure {
    let got_tag = record.first().copied().unwrap_or(0);
    let got_size = if record.len() >= 5 { rd_u32(record, 1) } else { 0 };
    let what = if got_tag != tag { "tag" } else { "size" };
    let at = if got_tag != tag { off } else { off + 1 };
    Failure::new(
        Stage::Transcript,
        "record-header",
        format!("semantic row {row} has record tag {tag} and payload size {size}"),
        format!("proof bytes were altered after proving: the record {what} of semantic row {row} differs from the layout"),
    )
    .expect(format!("tag {tag}, size {size}"), format!("tag {got_tag}, size {got_size}"))
    .at(c.locate(at))
    .at(|l| l.transcript_row = Some(row))
}

fn public_failure(c: &Ctx, pubs: &[u8]) -> Failure {
    let air = &c.air;
    let want = public_buffer_len(air);
    let n_small = air.n_small as usize;
    let n_ext = (air.n_pub - air.n_small) as usize;
    let mk = |check: &str, msg: String, cause: String| Failure::new(Stage::ConstraintEvaluation, check, msg, cause);
    if pubs.len() != want {
        return mk(
            "public-input-length",
            "the public input has the length the circuit declares".into(),
            format!(
                "the public input is {} bytes; this circuit declares {n_small} base or bit inputs (4 bytes each) and {n_ext} extension inputs (20 bytes each), {want} bytes",
                pubs.len()
            ),
        )
        .expect(format!("{want} bytes"), format!("{} bytes", pubs.len()));
    }
    for p in 0..n_small {
        let v = rd_u32(pubs, 4 * p);
        let bit = air.bytes[air.pub_types + p] == solmath_stark_air::format::PUB_BIT;
        if v >= P {
            return mk("public-input-range", format!("public input {p} is below p = 2^31 - 1"), format!("public input {p} is {v}, which is not a canonical M31 value"))
                .expect("a value below 2147483647", v.to_string())
                .at(|l| l.public_input = Some(p));
        }
        if bit && v > 1 {
            return mk("public-input-bit", format!("public input {p} is 0 or 1 (bit-typed)"), format!("public input {p} is declared as a bit but holds {v}"))
                .expect("0 or 1", v.to_string())
                .at(|l| l.public_input = Some(p));
        }
    }
    let mut at = 4 * n_small;
    while at < pubs.len() {
        if rd_u32(pubs, at) >= P {
            let p = n_small + (at - 4 * n_small) / 20;
            return mk("public-input-range", format!("every limb of extension public input {p} is below p"), format!("a limb of public input {p} is not a canonical M31 value"))
                .at(|l| l.public_input = Some(p));
        }
        at += 4;
    }
    mk("evaluator", "the constraint evaluator accepts its inputs".into(), "not located".into())
}

/// The prover's query positions, recovered from the geometry hints (`1/x`, `1/y` of the fibre
/// point of each query) by a discrete logarithm in the circle group of order `2^31`.
pub fn recover_positions(cfg: &Config, lay: &Layout, proof: &[u8]) -> Vec<Option<u32>> {
    let l = cfg.log_rows + cfg.log_blowup;
    let corr = correction(l);
    let hints = &proof[lay.off_geometry..lay.off_geometry + 20 * cfg.queries];
    (0..cfg.queries)
        .map(|i| {
            let hx = rd_u32(hints, 20 * i);
            let hy = rd_u32(hints, 20 * i + 4);
            if hx == 0 || hy == 0 || hx >= P32 || hy >= P32 {
                return None;
            }
            let pt = (inv(hx), inv(hy));
            let e = dlog(pt)?;
            let base = 1u64 << (30 - l);
            let step = 1u64 << (32 - l);
            let d = (e + (1u64 << 31) - base) % (1u64 << 31);
            if d % step != 0 {
                return None;
            }
            let r = d / step;
            if r >= 1u64 << (l - 2) {
                return None;
            }
            let u = (r.reverse_bits() >> (64 - (l - 2))) as u32;
            (fibre_point(u as usize, corr) == pt).then_some(u)
        })
        .collect()
}

fn powm(mut a: u32, mut e: u32) -> u32 {
    let mut r = 1u32;
    while e != 0 {
        if e & 1 != 0 {
            r = mulm(r, a);
        }
        a = mulm(a, a);
        e >>= 1;
    }
    r
}

fn inv(a: u32) -> u32 {
    powm(a, P32 - 2)
}

fn cpow(mut a: (u32, u32), mut e: u64) -> (u32, u32) {
    let mut r = (1u32, 0u32);
    while e != 0 {
        if e & 1 != 0 {
            r = cmul(r, a);
        }
        a = cmul(a, a);
        e >>= 1;
    }
    r
}

/// Discrete logarithm base `g = 2 + 1268011823 i` (order `2^31`), Pohlig-Hellman.
fn dlog(p: (u32, u32)) -> Option<u64> {
    let g = (2u32, 1268011823u32);
    let ginv = (g.0, (P32 - g.1) % P32);
    let mut e = 0u64;
    for i in 0..31u32 {
        let q = cmul(p, cpow(ginv, e));
        let t = cpow(q, 1u64 << (30 - i));
        if t == (1, 0) {
        } else if t == (P32 - 1, 0) {
            e |= 1u64 << i;
        } else {
            return None;
        }
    }
    (cpow(g, e) == p).then_some(e)
}

/// The query positions this transcript draws, continuing past a failed terminal relation.
fn continued_positions(c: &Ctx, sem: &[u8], state: [u8; 32], values: &[F]) -> Option<Vec<u32>> {
    let lay = &c.lay;
    let record = &sem[lay.semantic_bytes - (RECORD_HEADER + lay.claims_payload)..];
    let mut z = [QuinticCirclePoint { x: F::ZERO, y: F::ZERO }; MAX_OOD];
    let state = sample_ood(&c.cfg, state, lay.claims_row as u8, record, H, &mut z)?;
    opening_transcript(c, sem, state, values).ok().map(|o| o.queries)
}

/// Merkle roots recomputed at the given positions: which of C1, C2, folded authenticate.
fn trees_at(c: &Ctx, queries: &[u32]) -> [Result<(), TreeFault>; 3] {
    let lay = &c.lay;
    let sem = &c.proof[lay.off_semantic..];
    let c2_at = 32 + RECORD_HEADER * lay.c2_row + RECORD_HEADER;
    let roots: [[u8; 32]; 3] = [
        sem[..32].try_into().unwrap(),
        sem[c2_at..c2_at + 32].try_into().unwrap(),
        c.proof[lay.off_folded_root..lay.off_round1].try_into().unwrap(),
    ];
    [0, 1, 2].map(|t| tree_check(c, queries, t, &roots[t]))
}

fn terminal_failure(c: &Ctx, sem: &[u8], s: &SemOut, running: F, expected: F, outputs: &solmath_stark_air::Outputs) -> Failure {
    let lay = &c.lay;
    let mut f = Failure::new(
        Stage::TerminalRelation,
        "terminal-relation",
        if c.cfg.zk.is_some() {
            "the final sumcheck claim equals mask_claim + zeta * C, C the combined constraint value at the sumcheck point"
        } else {
            "the final sumcheck claim equals C, the combined constraint value at the sumcheck point"
        },
        "",
    )
    .expect(fmt_f(expected), fmt_f(running))
    .at(|l| {
        l.field = Some("semantic".into());
        l.transcript_row = Some(lay.claims_row);
    });
    f = f.detail(format!(
        "{} constraint lanes and {} sum terms evaluated at the sumcheck point",
        outputs.constraints.len(),
        outputs.sums.len()
    ));
    let recovered = recover_positions(&c.cfg, lay, c.proof);
    let derived = continued_positions(c, sem, s.state, &s.values);
    let matches = match &derived {
        Some(d) => recovered.iter().zip(d).all(|(r, d)| *r == Some(*d)),
        None => false,
    };
    if matches {
        f.cause = "the prover's trace does not satisfy the constraints: the query positions in the proof match this transcript, so the public input, the circuit and the semantic section are the ones the proof was made with, and the relation fails on the prover's own values".into();
        return f;
    }
    let known: Vec<u32> = recovered.iter().flatten().copied().collect();
    if known.len() == recovered.len() {
        let t = trees_at(c, &known);
        if t[0].is_err() {
            f.cause = "proof bytes were altered after proving: the C1 root in the semantic section does not authenticate the opened leaves at the prover's query positions".into();
            f.location.byte_offset = Some(lay.off_semantic);
            f.location.field = Some("semantic.c1_root".into());
            f.location.tree = Some("C1".into());
            return f;
        }
        if t[1].is_err() {
            let off = lay.off_semantic + 32 + RECORD_HEADER * lay.c2_row + RECORD_HEADER;
            f.cause = "proof bytes were altered after proving: the C2 root in the semantic section does not authenticate the opened leaves at the prover's query positions".into();
            f.location.byte_offset = Some(off);
            f.location.field = Some("semantic.c2_root".into());
            f.location.tree = Some("C2".into());
            return f;
        }
    }
    f.cause = "the Fiat-Shamir transcript differs from the prover's: the public input or the circuit differs from the ones the proof was made with, or a sumcheck round, mask sum or claimed value in the semantic section was altered".into();
    f = f.detail("the query positions recovered from the proof's geometry hints differ from the positions this transcript draws");
    f
}

// ------------------------------------------------------------------------------------------
// Out-of-domain sampler, opening transcript, query sampler.

fn ood_failure(c: &Ctx, state: [u8; 32], record: &[u8]) -> Failure {
    let cfg = &c.cfg;
    let lay = &c.lay;
    let absorbed = H.digest(&[&state, &[0u8, 0xa0 + lay.claims_row as u8], record]);
    let mut pts = Vec::new();
    for draw in 0..cfg.ood_points {
        let mut found = None;
        for ctr in 0..cfg.ood_max_attempts {
            let block = H.digest(&[&absorbed, &[1u8, draw as u8, ctr]]);
            if let Some(pt) = circle_point_from_param_f(ordinary_sample_f(&block)) {
                found = Some(pt);
                break;
            }
        }
        match found {
            Some(p) => pts.push(p),
            None => {
                return Failure::new(
                    Stage::OutOfDomain,
                    "ood-attempts",
                    format!("out-of-domain point {draw} is found within {} attempts", cfg.ood_max_attempts),
                    "a rare transcript event: the prover should have retried with fresh randomness; if the proof was altered, the claims row changed",
                )
                .at(|l| l.transcript_row = Some(lay.claims_row));
            }
        }
    }
    Failure::new(
        Stage::OutOfDomain,
        "ood-distinct",
        "the out-of-domain points are pairwise distinct",
        "a rare transcript event: the prover should have retried with fresh randomness",
    )
}

struct Opening {
    g: Vec<G>,
    kappa: F,
    alpha0: G,
    alpha1: G,
    queries: Vec<u32>,
    rho: F,
    claim: G,
    opening_state: [u8; 32],
    roots: [[u8; 32]; 2],
}

fn opening_transcript(c: &Ctx, sem: &[u8], state: [u8; 32], values: &[F]) -> Step<Opening> {
    let (cfg, lay, proof) = (&c.cfg, &c.lay, c.proof);
    let c2_at = 32 + RECORD_HEADER * lay.c2_row + RECORD_HEADER;
    let roots: [[u8; 32]; 2] = [sem[..32].try_into().unwrap(), sem[c2_at..c2_at + 32].try_into().unwrap()];
    let ood_bytes = &proof[lay.off_ood..lay.off_inactive];
    let boundary_bytes = &proof[lay.off_inactive..lay.off_round0];
    let boundary = if cfg.zk.is_some() {
        match G::from_le_bytes(boundary_bytes) {
            Some(v) => v,
            None => {
                return Err(fail(
                    Error::Parse,
                    Failure::new(Stage::Encoding, "boundary-encoding", "the boundary claim is a canonical G element", "proof bytes were altered after proving").at(c.locate(lay.off_inactive)),
                ))
            }
        }
    } else {
        G::ZERO
    };
    let mut t = Transcript::new(H, state, cfg.opening_domain, cfg.variant);
    let g = t.sample_affine_g(30, ood_bytes, lay.cols).map_err(alloc)?;
    let kappa = t.scalar_f(31, boundary_bytes, false);
    let alpha0 = t.scalar_g(32, &proof[lay.off_round0..lay.off_folded_root], false);
    let alpha1 = t.scalar_g(33, &proof[lay.off_folded_root..lay.off_final], false);
    let pre = t.state;
    let queries = match t.queries(cfg, 34, &proof[lay.off_final..lay.off_openings]) {
        Ok(q) => q,
        Err(e) => {
            let got = distinct_draws(cfg, pre, &proof[lay.off_final..lay.off_openings]);
            return Err(fail(
                e,
                Failure::new(
                    Stage::QuerySampling,
                    "query-draws",
                    format!("the query sampler finds {} distinct positions within {} draws", cfg.queries, cfg.query_draws),
                    "a rare transcript event at this configuration (the prover should have retried), or query_draws is too close to queries for the domain size",
                )
                .expect(format!("{} distinct positions", cfg.queries), format!("{got} distinct positions")),
            ));
        }
    };
    let rho = t.scalar_f(35, &[], false);
    let claim = batch_claim(cfg, &g, values, ood_bytes, boundary, kappa).map_err(alloc)?;
    Ok(Opening { g, kappa, alpha0, alpha1, queries, rho, claim, opening_state: t.state, roots })
}

fn distinct_draws(cfg: &Config, state: [u8; 32], payload: &[u8]) -> usize {
    let mut t = Transcript::resume(H, state);
    t.absorb(34, payload);
    let mask = (1u32 << cfg.tree_levels()) - 1;
    let mut st = t.state;
    let mut seen: Vec<u32> = Vec::new();
    let mut draws = 0;
    'outer: for _ in 0..cfg.query_blocks {
        let block = H.digest(&[&st, &[1u8]]);
        st = H.digest(&[&st, &[2u8]]);
        for i in 0..8 {
            if seen.len() == cfg.queries || draws == cfg.query_draws {
                break 'outer;
            }
            let cand = rd_u32(&block, 4 * i) & mask;
            draws += 1;
            if !seen.contains(&cand) {
                seen.push(cand);
            }
        }
    }
    seen.len()
}

// ------------------------------------------------------------------------------------------
// Geometry.

fn geometry_failure(c: &Ctx, op: &Opening) -> Failure {
    let (cfg, lay, proof) = (&c.cfg, &c.lay, c.proof);
    let corr = correction(cfg.log_rows + cfg.log_blowup);
    let hints = &proof[lay.off_geometry..];
    let recovered = recover_positions(cfg, lay, proof);
    for (i, &u) in op.queries.iter().enumerate() {
        let u = u as usize;
        let (cx, cy) = fibre_point(u, corr);
        let lx = line_node(u / 4 * 4, corr);
        let ly = line_node(u / 4 * 4 + 3, corr);
        let ds = [cx, cy, lx, ly, doublem(lx)];
        for k in 0..5 {
            let x = rd_u32(hints, 20 * i + 4 * k);
            if x >= P32 || mulm(x, ds[k]) != 1 {
                let off = lay.off_geometry + 20 * i + 4 * k;
                let mut f = Failure::new(
                    Stage::Geometry,
                    "geometry-hint",
                    format!("hint {} of query {i} is the inverse of its coordinate", hint_name(k)),
                    "",
                )
                .expect(inv(ds[k]).to_string(), x.to_string())
                .at(c.locate(off))
                .at(|l| {
                    l.query = Some(i);
                    l.leaf = Some(u as u64);
                });
                match recovered.get(i).copied().flatten() {
                    Some(v) if v as usize != u => {
                        f.cause = format!(
                            "the transcript after the semantic phase differs from the prover's: the geometry hints were made for fibre {v} but this transcript draws fibre {u} for query {i}; {}",
                            narrow_opening_rows(c, op, &recovered)
                        );
                        f = f.detail("the terminal relation holds, so the public input, the circuit, the sumcheck rounds and every claimed value the constraints read match the proof");
                    }
                    _ => {
                        f.cause = format!("proof bytes were altered after proving: geometry hint {} of query {i} was changed", hint_name(k));
                    }
                }
                return f;
            }
        }
    }
    Failure::new(Stage::Geometry, "geometry", "checked_geometry rejects the hints", "not located")
}

/// With the prover's positions (from the hints): which opening-transcript rows changed.
fn narrow_opening_rows(c: &Ctx, op: &Opening, recovered: &[Option<u32>]) -> String {
    let generic = "a byte absorbed between the terminal check and the query draw was altered: a claimed value the constraints do not read, the OOD claims, the boundary claim, a fold round, the folded root or the final message (the claims row and opening rows 30 to 34)";
    let known: Vec<u32> = recovered.iter().flatten().copied().collect();
    if known.len() != recovered.len() {
        return generic.into();
    }
    let lay = &c.lay;
    let Ok(geo) = checked_geometry(&c.cfg, &known, &c.proof[lay.off_geometry..]) else {
        return generic.into();
    };
    let bad = per_query_fold(c, op, &known, &geo);
    if !bad.is_empty() {
        return "the first fold does not hold at the prover's query positions, so the batching coefficients or the first fold challenge changed: a claimed value the constraints do not read, the OOD claims, the boundary claim or the first fold round was altered (the claims row and opening rows 30 to 32)".into();
    }
    if tree_check(c, &known, 2, &c.proof[lay.off_folded_root..lay.off_round1].try_into().unwrap()).is_err() {
        return "the first fold holds at the prover's positions but the folded root does not authenticate the folded leaves: the folded root was altered".into();
    }
    "the first fold holds at the prover's positions: the second fold round or the final message (opening rows 33 and 34) was altered".into()
}

// ------------------------------------------------------------------------------------------
// First fold.

/// Queries whose own fold relation fails (the batched relation with unit weights).
fn per_query_fold(c: &Ctx, op: &Opening, queries: &[u32], geo: &Geometry) -> Vec<usize> {
    let (cfg, lay) = (&c.cfg, &c.lay);
    let openings = &c.proof[lay.off_openings..lay.off_nodes];
    let mut bad = Vec::new();
    for i in 0..cfg.queries {
        let mut w = vec![F::ZERO; cfg.queries];
        w[i] = F::ONE;
        let Ok(proj) = projected(&w, geo) else { continue };
        let Ok(merged) = joint_base_g(cfg, lay, openings, &op.g, &proj.circle) else { continue };
        let Ok((l, r, _)) = line_sums_and_cubic_g(lay, openings, queries, geo, &w, &proj.line, [op.alpha0, op.alpha1], merged) else {
            continue;
        };
        if l != r {
            bad.push(i);
        }
    }
    bad
}

fn first_fold_failure(c: &Ctx, op: &Opening, geo: &Geometry, lhs: G, rhs: G) -> Failure {
    let bad = per_query_fold(c, op, &op.queries, geo);
    let mut f = Failure::new(
        Stage::FirstFold,
        "first-fold",
        "the first four-to-one fold of the opened columns equals the folded value at each query position",
        "",
    )
    .expect(fmt_g(rhs), fmt_g(lhs))
    .at(|l| l.fold_level = Some(1));
    let Some(&i) = bad.first() else {
        f.cause = "proof bytes were altered after proving (the failing query could not be isolated)".into();
        return f;
    };
    let u = op.queries[i];
    let lay = &c.lay;
    let qs = lay.off_openings + i * lay.opening;
    f.location.query = Some(i);
    f.location.leaf = Some(u as u64);
    f.location.byte_offset = Some(qs);
    f.location.field = Some(format!("openings[{i}]"));
    let t = trees_at(c, &op.queries);
    let tree = if t[0].is_err() {
        Some("C1")
    } else if t[1].is_err() {
        Some("C2")
    } else if t[2].is_err() {
        Some("folded")
    } else {
        None
    };
    let others = if bad.len() > 1 { format!(" ({} queries fail: {:?})", bad.len(), bad) } else { String::new() };
    f.cause = match tree {
        Some(tr) => {
            f.location.tree = Some(tr.into());
            format!(
                "proof bytes were altered after proving: the opened values of query {i} (fibre {u}) do not fold to the folded value at that position, and the {tr} Merkle root does not authenticate the opened leaves{others}"
            )
        }
        None => format!(
            "the opened values of query {i} (fibre {u}) do not fold to the folded value at that position, although every Merkle root authenticates them: the prover committed inconsistent values{others}"
        ),
    };
    f
}

// ------------------------------------------------------------------------------------------
// Final sumcheck.

fn certificate_failure(c: &Ctx) -> Failure {
    let lay = &c.lay;
    let cert = &c.proof[lay.off_certificate..lay.off_geometry];
    let rel = non_canonical_limb(cert).unwrap_or(0);
    let off = lay.off_certificate + rel;
    let round = rel / (2 * G_BYTES);
    Failure::new(
        Stage::Encoding,
        "certificate-encoding",
        format!("every coefficient of final-sumcheck round {round} is a canonical G element"),
        format!("proof bytes were altered after proving: a limb of final-sumcheck round {round} is not a canonical M31 value"),
    )
    .expect("a value below 2147483647", rd_u32(c.proof, off).to_string())
    .at(c.locate(off))
    .at(|l| l.round = Some(round))
}

fn final_relation_failure(c: &Ctx, op: &Opening, lhs: G, current: G) -> Failure {
    let lay = &c.lay;
    let mut f = Failure::new(
        Stage::FinalRelation,
        "final-relation",
        "the final message at the final-sumcheck point, times the opening weights, equals the last final-sumcheck claim (this relation carries the second fold)",
        "",
    )
    .expect(fmt_g(current), fmt_g(lhs))
    .at(|l| {
        l.fold_level = Some(2);
        l.byte_offset = Some(lay.off_certificate);
        l.field = Some("certificate".into());
    });
    let t = trees_at(c, &op.queries);
    if t[2].is_err() {
        f.cause = "proof bytes were altered after proving: an opened folded leaf was changed (it enters the second fold), and the folded Merkle root does not authenticate the opened folded leaves".into();
        f.location.tree = Some("folded".into());
    } else {
        f.cause = "proof bytes were altered after proving: the final-sumcheck certificate was changed, or the prover's final message does not match its folds".into();
    }
    f
}

// ------------------------------------------------------------------------------------------
// Merkle (delegates to the core's per-tree `solmath_stark::merkle::walk_tree`).

#[derive(Clone, Debug, PartialEq, Eq)]
enum TreeFault {
    /// Two queries at the same position open different leaves: (query a, query b).
    Duplicate(usize, usize),
    /// The slot ran out of nodes at this level.
    Exhausted { level: usize, needed: usize },
    /// The recomputed root differs from the committed root.
    Root,
    /// A non-zero byte in the unused part of the slot, at this proof offset.
    Padding(usize),
}

/// Checks one tree at the positions `queries` via `solmath_stark::merkle::walk_tree`.
fn tree_check(c: &Ctx, queries: &[u32], tree: usize, root: &[u8; 32]) -> Result<(), TreeFault> {
    walk_tree(&c.cfg, &c.lay, c.proof, queries, root, tree, H).map(|_| ()).map_err(|e| match e {
        WalkError::Duplicate { first_query, second_query } => TreeFault::Duplicate(first_query, second_query),
        WalkError::Exhausted { level, needed } => TreeFault::Exhausted { level, needed },
        WalkError::Padding { offset } => TreeFault::Padding(offset),
        WalkError::Root { .. } | WalkError::IndexOutOfRange | WalkError::Allocation => TreeFault::Root,
    })
}

fn merkle_failure(c: &Ctx, queries: &[u32]) -> (Error, Failure) {
    let (cfg, lay) = (&c.cfg, &c.lay);
    let names = ["C1", "C2", "folded"];
    let t = trees_at(c, queries);
    // The core's order: duplicates of C1/C2, equal slot lengths, the pair walk, both roots,
    // both paddings; then the folded tree in the same order.
    let pick = |trees: &[usize]| -> Option<(usize, TreeFault)> {
        for kind in 0..4 {
            for &tr in trees {
                if let Err(e) = &t[tr] {
                    let k = match e {
                        TreeFault::Duplicate(..) => 0,
                        TreeFault::Exhausted { .. } => 1,
                        TreeFault::Root => 2,
                        TreeFault::Padding(_) => 3,
                    };
                    if k == kind {
                        return Some((tr, e.clone()));
                    }
                }
            }
            if kind == 0 && trees.len() == 2 && cfg.slot_nodes[0] != cfg.slot_nodes[1] {
                return None;
            }
        }
        None
    };
    let pair_dup = matches!(t[0], Err(TreeFault::Duplicate(..))) || matches!(t[1], Err(TreeFault::Duplicate(..)));
    if cfg.slot_nodes[0] != cfg.slot_nodes[1] && !pair_dup {
        return (
            Error::Parse,
            Failure::new(
                Stage::Merkle,
                "slot-capacity",
                "the C1 and C2 multiproof slots have equal capacity (the core walks them as a pair)",
                format!(
                    "the circuit declares C1 and C2 slot capacities {} and {}; the verifier core requires them equal, so every proof for this circuit is rejected",
                    cfg.slot_nodes[0], cfg.slot_nodes[1]
                ),
            )
            .expect("equal capacities", format!("{} and {}", cfg.slot_nodes[0], cfg.slot_nodes[1])),
        );
    }
    let Some((tree, fault)) = pick(&[0, 1]).or_else(|| pick(&[2])) else {
        return (Error::Merkle, Failure::new(Stage::Merkle, "merkle", "merged_merkle rejects the openings", "not located"));
    };
    let tn = names[tree];
    let slot = ["c1", "c2", "folded"][tree];
    let pos = |q: usize| if tree == 2 { queries[q] >> 2 } else { queries[q] } as u64;
    match fault {
        TreeFault::Duplicate(a, b) => (
            Error::Merkle,
            Failure::new(
                Stage::Merkle,
                "duplicate-opening",
                format!("queries {a} and {b} open the same {tn} position with identical leaves"),
                format!("proof bytes were altered after proving: queries {a} and {b} share {tn} position {} but their leaves or salts differ", pos(a)),
            )
            .at(|l| {
                l.query = Some(b);
                l.tree = Some(tn.into());
                l.leaf = Some(pos(b));
                l.byte_offset = Some(lay.off_openings + b * lay.opening);
                l.field = Some(format!("openings[{b}]"));
            }),
        ),
        TreeFault::Exhausted { level, needed } => (
            Error::Parse,
            Failure::new(
                Stage::Merkle,
                "multiproof-nodes",
                format!("the {tn} multiproof slot holds every sibling node the walk needs"),
                format!(
                    "the {tn} slot ({} nodes) ran out at level {level} of {}: the multiproof was made for other query positions, or the slot capacity is too small for this configuration",
                    cfg.slot_nodes[tree],
                    cfg.tree_levels()
                ),
            )
            .expect(format!("at least {needed} nodes"), format!("{} nodes", cfg.slot_nodes[tree]))
            .at(|l| {
                l.tree = Some(tn.into());
                l.byte_offset = Some(lay.slot_off[tree]);
                l.field = Some(format!("merkle_nodes.{slot}"));
            }),
        ),
        TreeFault::Root => (
            Error::Merkle,
            Failure::new(
                Stage::Merkle,
                "merkle-root",
                format!("the {tn} multiproof recomputes the committed {tn} root from the opened leaves"),
                format!(
                    "proof bytes were altered after proving: the {tn} Merkle paths of the opened queries do not reach the committed root; the opened values pass the fold checks, so a salt or a multiproof node was changed (a multiproof shares nodes between queries, so the one changed item cannot be located from the proof alone)"
                ),
            )
            .at(|l| {
                l.tree = Some(tn.into());
                l.byte_offset = Some(lay.slot_off[tree]);
                l.field = Some(format!("merkle_nodes.{slot}"));
            }),
        ),
        TreeFault::Padding(off) => (
            Error::Parse,
            Failure::new(
                Stage::Merkle,
                "multiproof-padding",
                format!("the unused part of the {tn} multiproof slot is zero"),
                format!("proof bytes were altered after proving: byte {off} in the unused part of the {tn} slot is not zero"),
            )
            .expect("0", c.proof[off].to_string())
            .at(c.locate(off))
            .at(|l| l.tree = Some(tn.into())),
        ),
    }
}
