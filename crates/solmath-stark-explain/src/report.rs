//! The report type shared by proof and description diagnostics, with its text and JSON forms.

use crate::json::Json;
use std::collections::BTreeMap;
use std::fmt::Write;

/// Pipeline stage of a failed check, in verification order.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum Stage {
    /// Validity rules 1 to 13 of the description (AIR-FORMAT.md section 5).
    Description,
    /// Registration rules S1 to S7 and 14 (AIR-FORMAT.md section 5.1).
    Registration,
    /// The verifier configuration (`Config::validate`) or the seed limits.
    Configuration,
    /// Proof length and header.
    Parse,
    /// Canonical encoding of a field element outside the semantic section.
    Encoding,
    /// Framing of a semantic transcript record (tag, size) or the ZK mask-sum row.
    Transcript,
    /// Encoding of a sumcheck round coefficient.
    Sumcheck,
    /// Encoding of the claimed column values.
    Claims,
    /// The constraint evaluator rejected its inputs (for an AIR: the public input).
    ConstraintEvaluation,
    /// The final sumcheck claim against the constraint value at the sumcheck point.
    TerminalRelation,
    /// The out-of-domain point sampler.
    OutOfDomain,
    /// The query position sampler.
    QuerySampling,
    /// The per-query geometry hints.
    Geometry,
    /// The first four-to-one fold, checked against the folded values at the query positions.
    FirstFold,
    /// The second fold, the final message and the final sumcheck (one relation).
    FinalRelation,
    /// Merkle authentication of the opened leaves.
    Merkle,
    /// A fallible allocation failed.
    Allocation,
}

impl Stage {
    /// Stable lower-case name (used in the JSON output).
    pub fn name(self) -> &'static str {
        match self {
            Stage::Description => "description",
            Stage::Registration => "registration",
            Stage::Configuration => "configuration",
            Stage::Parse => "parse",
            Stage::Encoding => "encoding",
            Stage::Transcript => "transcript",
            Stage::Sumcheck => "sumcheck",
            Stage::Claims => "claims",
            Stage::ConstraintEvaluation => "constraint-evaluation",
            Stage::TerminalRelation => "terminal-relation",
            Stage::OutOfDomain => "out-of-domain",
            Stage::QuerySampling => "query-sampling",
            Stage::Geometry => "geometry",
            Stage::FirstFold => "first-fold",
            Stage::FinalRelation => "final-relation",
            Stage::Merkle => "merkle",
            Stage::Allocation => "allocation",
        }
    }
}

/// Where a failed check is, as far as it can be located. Every field is optional.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Location {
    /// Byte offset in the proof or description.
    pub byte_offset: Option<usize>,
    /// Name of the field at `byte_offset`, in the layout of PROOF-LAYOUT / AIR-FORMAT.md.
    pub field: Option<String>,
    /// Semantic transcript row.
    pub transcript_row: Option<usize>,
    /// Sumcheck round (zerocheck rounds, or final-sumcheck rounds for the certificate).
    pub round: Option<usize>,
    /// Query index (position in the sampled order).
    pub query: Option<usize>,
    /// Merkle tree: `C1`, `C2` or `folded`.
    pub tree: Option<String>,
    /// Leaf index (fibre index for C1 and C2, folded index for the folded tree).
    pub leaf: Option<u64>,
    /// Fold level, 1 or 2.
    pub fold_level: Option<usize>,
    /// Constraint lane (index of the `EMIT`).
    pub constraint: Option<usize>,
    /// Instruction index in the program.
    pub instruction: Option<usize>,
    /// Register.
    pub register: Option<usize>,
    /// Public input index.
    pub public_input: Option<usize>,
    /// LogUp table or row set index.
    pub table: Option<usize>,
    pub entry: Option<usize>,
    pub row_set: Option<usize>,
}

/// A name and source location for a constraint lane or an instruction, supplied by a
/// circuit-writing front end.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SourceName {
    pub name: String,
    /// Free-form source location, for example `src/circuit.rs:42`.
    pub location: Option<String>,
}

/// Optional names for constraint lanes, sum terms and instructions, keyed by index.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct SourceMap {
    pub constraints: BTreeMap<usize, SourceName>,
    pub sums: BTreeMap<usize, SourceName>,
    pub instructions: BTreeMap<usize, SourceName>,
}

impl SourceMap {
    fn describe(m: &BTreeMap<usize, SourceName>, i: usize) -> Option<String> {
        m.get(&i).map(|s| match &s.location {
            Some(l) => format!("{} ({l})", s.name),
            None => s.name.clone(),
        })
    }
    pub fn constraint(&self, i: usize) -> Option<String> {
        Self::describe(&self.constraints, i)
    }
    pub fn sum(&self, i: usize) -> Option<String> {
        Self::describe(&self.sums, i)
    }
    pub fn instruction(&self, i: usize) -> Option<String> {
        Self::describe(&self.instructions, i)
    }
}

/// One failed check.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Failure {
    pub stage: Stage,
    /// Stable identifier of the check, for example `proof-length` or `rule-6-undefined-register`.
    pub check: String,
    /// The rule of AIR-FORMAT.md section 5 or 5.1, for description failures (`rule 6`, `S3`, `rule 14`).
    pub rule: Option<String>,
    /// The check that failed, in one sentence.
    pub message: String,
    pub location: Location,
    pub expected: Option<String>,
    pub actual: Option<String>,
    /// The likely cause, in one plain-English sentence.
    pub cause: String,
    /// What to change, when it can be computed.
    pub suggestions: Vec<String>,
    /// Further facts (for example the largest CU contributors), one per line.
    pub details: Vec<String>,
    /// Names from a [`SourceMap`] for the constraint or instruction in `location`.
    pub names: Vec<String>,
}

impl Failure {
    pub fn new(stage: Stage, check: &str, message: impl Into<String>, cause: impl Into<String>) -> Failure {
        Failure {
            stage,
            check: check.to_string(),
            rule: None,
            message: message.into(),
            location: Location::default(),
            expected: None,
            actual: None,
            cause: cause.into(),
            suggestions: Vec::new(),
            details: Vec::new(),
            names: Vec::new(),
        }
    }
    pub fn at(mut self, f: impl FnOnce(&mut Location)) -> Failure {
        f(&mut self.location);
        self
    }
    pub fn expect(mut self, expected: impl Into<String>, actual: impl Into<String>) -> Failure {
        self.expected = Some(expected.into());
        self.actual = Some(actual.into());
        self
    }
    pub fn rule(mut self, r: &str) -> Failure {
        self.rule = Some(r.to_string());
        self
    }
    pub fn suggest(mut self, s: impl Into<String>) -> Failure {
        self.suggestions.push(s.into());
        self
    }
    pub fn detail(mut self, s: impl Into<String>) -> Failure {
        self.details.push(s.into());
        self
    }
    /// Resolves constraint and instruction names of the location through `names`.
    pub fn attach_names(&mut self, names: Option<&SourceMap>) {
        let Some(m) = names else { return };
        if let Some(c) = self.location.constraint {
            if let Some(n) = m.constraint(c) {
                self.names.push(format!("constraint {c}: {n}"));
            }
        }
        if let Some(i) = self.location.instruction {
            if let Some(n) = m.instruction(i) {
                self.names.push(format!("instruction {i}: {n}"));
            }
        }
    }
}

/// What was checked: a proof or a circuit description.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Subject {
    Proof,
    Description,
}

/// The result of [`crate::explain_proof`] or [`crate::explain_description`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Report {
    pub subject: Subject,
    /// The verdict of the reference function (`solmath_stark::verify`, `solmath_stark_air::validate`
    /// or `register`), never of the diagnostic walk.
    pub accepted: bool,
    /// The reference function's error value, `Debug`-formatted (`Parse`, `Undefined`, ...).
    pub reference_error: Option<String>,
    /// Which reference function gave the verdict.
    pub reference: String,
    /// The first failed check found by the stage-by-stage walk.
    pub failure: Option<Failure>,
    /// Whether the walk reached the same verdict and error variant as the reference.
    pub consistent: bool,
    /// Facts about the inputs (configuration, sizes, identifiers), as `(key, value)`.
    pub facts: Vec<(String, String)>,
    /// Observations that are not the failure (for example: the description would not register).
    pub notes: Vec<String>,
}

impl Report {
    pub fn accepted(&self) -> bool {
        self.accepted
    }

    /// Human-readable text.
    pub fn to_text(&self) -> String {
        let mut s = String::new();
        let what = match self.subject {
            Subject::Proof => "proof",
            Subject::Description => "description",
        };
        match &self.reference_error {
            None => {
                let _ = writeln!(s, "{what}: accepted ({})", self.reference);
            }
            Some(e) => {
                let _ = writeln!(s, "{what}: rejected ({} returned {e})", self.reference);
            }
        }
        for (k, v) in &self.facts {
            let _ = writeln!(s, "  {k}: {v}");
        }
        if let Some(f) = &self.failure {
            let _ = writeln!(s, "stage:    {}", f.stage.name());
            match &f.rule {
                Some(r) => {
                    let _ = writeln!(s, "check:    {} ({r})", f.check);
                }
                None => {
                    let _ = writeln!(s, "check:    {}", f.check);
                }
            }
            let _ = writeln!(s, "failed:   {}", f.message);
            let w = location_text(&f.location);
            if !w.is_empty() {
                let _ = writeln!(s, "where:    {w}");
            }
            if let Some(e) = &f.expected {
                let _ = writeln!(s, "expected: {e}");
            }
            if let Some(a) = &f.actual {
                let _ = writeln!(s, "actual:   {a}");
            }
            let _ = writeln!(s, "cause:    {}", f.cause);
            for n in &f.names {
                let _ = writeln!(s, "name:     {n}");
            }
            for d in &f.suggestions {
                let _ = writeln!(s, "change:   {d}");
            }
            for d in &f.details {
                let _ = writeln!(s, "  {d}");
            }
        }
        for n in &self.notes {
            let _ = writeln!(s, "note: {n}");
        }
        if !self.consistent {
            let _ = writeln!(s, "note: the diagnostic walk and the reference verdict disagree; the verdict above is the reference's");
        }
        s
    }

    /// JSON object; field names are listed in README.md ("JSON output").
    pub fn to_json(&self) -> Json {
        let mut o = Json::obj()
            .with("subject", match self.subject {
                Subject::Proof => "proof",
                Subject::Description => "description",
            }.into())
            .with("accepted", self.accepted.into())
            .with("reference", (&self.reference).into())
            .with("reference_error", match &self.reference_error {
                Some(e) => e.into(),
                None => Json::Null,
            })
            .with("consistent", self.consistent.into());
        o = o.with(
            "facts",
            Json::Obj(self.facts.iter().map(|(k, v)| (k.clone(), Json::Str(v.clone()))).collect()),
        );
        o = o.with(
            "failure",
            match &self.failure {
                None => Json::Null,
                Some(f) => failure_json(f),
            },
        );
        o.with("notes", Json::Arr(self.notes.iter().map(|n| n.into()).collect()))
    }
}

fn failure_json(f: &Failure) -> Json {
    let l = &f.location;
    let loc = Json::obj()
        .with_opt("byte_offset", l.byte_offset)
        .with_opt("field", l.field.as_ref())
        .with_opt("transcript_row", l.transcript_row)
        .with_opt("round", l.round)
        .with_opt("query", l.query)
        .with_opt("tree", l.tree.as_ref())
        .with_opt("leaf", l.leaf)
        .with_opt("fold_level", l.fold_level)
        .with_opt("constraint", l.constraint)
        .with_opt("instruction", l.instruction)
        .with_opt("register", l.register)
        .with_opt("public_input", l.public_input)
        .with_opt("table", l.table)
        .with_opt("entry", l.entry)
        .with_opt("row_set", l.row_set);
    Json::obj()
        .with("stage", f.stage.name().into())
        .with("check", (&f.check).into())
        .with("rule", match &f.rule {
            Some(r) => r.into(),
            None => Json::Null,
        })
        .with("message", (&f.message).into())
        .with("location", loc)
        .with("expected", match &f.expected {
            Some(v) => v.into(),
            None => Json::Null,
        })
        .with("actual", match &f.actual {
            Some(v) => v.into(),
            None => Json::Null,
        })
        .with("cause", (&f.cause).into())
        .with("suggestions", Json::Arr(f.suggestions.iter().map(|x| x.into()).collect()))
        .with("details", Json::Arr(f.details.iter().map(|x| x.into()).collect()))
        .with("names", Json::Arr(f.names.iter().map(|x| x.into()).collect()))
}

fn location_text(l: &Location) -> String {
    let mut parts: Vec<String> = Vec::new();
    if let Some(b) = l.byte_offset {
        parts.push(format!("byte {b}"));
    }
    if let Some(f) = &l.field {
        parts.push(format!("field {f}"));
    }
    if let Some(r) = l.transcript_row {
        parts.push(format!("transcript row {r}"));
    }
    if let Some(r) = l.round {
        parts.push(format!("round {r}"));
    }
    if let Some(q) = l.query {
        parts.push(format!("query {q}"));
    }
    if let Some(t) = &l.tree {
        parts.push(format!("tree {t}"));
    }
    if let Some(x) = l.leaf {
        parts.push(format!("leaf {x}"));
    }
    if let Some(x) = l.fold_level {
        parts.push(format!("fold level {x}"));
    }
    if let Some(x) = l.constraint {
        parts.push(format!("constraint {x}"));
    }
    if let Some(x) = l.instruction {
        parts.push(format!("instruction {x}"));
    }
    if let Some(x) = l.register {
        parts.push(format!("register {x}"));
    }
    if let Some(x) = l.public_input {
        parts.push(format!("public input {x}"));
    }
    if let Some(x) = l.row_set {
        parts.push(format!("row set {x}"));
    }
    if let Some(x) = l.table {
        parts.push(format!("table {x}"));
    }
    if let Some(x) = l.entry {
        parts.push(format!("entry {x}"));
    }
    parts.join(", ")
}
