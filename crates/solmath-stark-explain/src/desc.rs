//! `explain_description`: which validity or registration rule a circuit description breaks,
//! where, and what to change.
//!
//! The verdict is `solmath_stark_air::validate` (or `register`). The validator returns a unit
//! error variant, so this module mirrors `view`, `validate` and `register::scope` check for
//! check, in the same order, adding the location (byte offset, section, instruction, field)
//! and the values involved; `tests/` checks that the mirror returns the validator's variant on
//! every rule example and on thousands of random mutations.

use crate::report::{Failure, Report, Stage, Subject};
use solmath_stark_air::air::{Air, Error};
use solmath_stark_air::cu;
use solmath_stark_air::format::*;
use solmath_stark_air::ok128;

/// Plain-English meaning of each rule of AIR-FORMAT.md sections 5 and 5.1.
pub fn rule_meaning(rule: &str) -> &'static str {
    match rule {
        "rule 1" => "the header, the total length and the section directory describe the bytes exactly",
        "rule 2" => "every field of every section is in its allowed range, ordered and canonical",
        "rule 3" => "every instruction has a known opcode and its operands fit inside the program",
        "rule 4" => "every register operand and register block lies below n_regs",
        "rule 5" => "no instruction writes register 0 (the constant 0) or register 1 (the constant 1)",
        "rule 6" => "every register is written before it is read",
        "rule 7" => "the output block of a multi-output instruction does not overlap its inputs",
        "rule 8" => "column, opening, challenge, public-input, row-set, table, constant and row indices are in range and of the right type",
        "rule 9" => "POS2 is used only when the description has a Poseidon2 section",
        "rule 10" => "the program emits between 1 and 1024 constraints and at most 64 sum terms",
        "rule 11" => "sumcheck_degree is at least the static degree bound of the constraints",
        "rule 12" => "the static compute-unit ceiling of one evaluation is at most 1,400,000 CU (Solana's per-transaction limit)",
        "rule 13" => "the declared soundness counts (lanes, helpers, links, link_degree) equal the counts computed from the program and tables",
        "S1" => "zero knowledge on, one C1 column, and the mask column is the last column",
        "S2" => "at most 64 helper sums",
        "S3" => "the challenge roles are the proved layout: copy pairs at rows 0-3, theta at row 4, the zerocheck point from row 5, then mu and the mask challenge",
        "S4" => "the copy argument has the proved shape: at most one table, one LOGUP with k = 2, windows from base columns, helpers from C2 columns, both outputs emitted, entries paired",
        "S5" => "the two entries of a copy pair carry the same condition",
        "S7" => "links is below p",
        "S8" => "every constraint lane depends only on base columns, public inputs, constants and row selectors, and the two LOGUP outputs are the last two emitted lanes",
        "S9" => "the sum terms are empty without a copy table, or consist solely of the seven-instruction LogUp helper tail",
        "S10" => "LOGUP reads the table's row selector blocks and an activity selector covering every table entry row",
        "S11" => "no constraint or sum-term degree reaches 255 where static degree arithmetic saturates",
        "S12" => "seed and opening transcript initialisations are separated from short stream requests, framed absorptions, Merkle nodes, and each other",
        "masking" => "masking requires ordered active intervals, XOR offsets preserving each interval, active table endpoints and enough padding in each query channel",
        "rule 14" => "the configuration meets the 128-bit soundness bound of the Lean model (config_ok128)",
        _ => "",
    }
}

fn rule_of(e: Error) -> &'static str {
    match e {
        Error::Truncated | Error::Length | Error::Magic | Error::Version | Error::Reserved | Error::TotalLen => "rule 1",
        Error::Shape
        | Error::Protocol
        | Error::PublicTypes
        | Error::Constant
        | Error::Poseidon
        | Error::RowSet
        | Error::LogUp
        | Error::ProgramHeader
        | Error::Operand => "rule 2",
        Error::Opcode => "rule 3",
        Error::Register => "rule 4",
        Error::ConstantRegister => "rule 5",
        Error::Undefined => "rule 6",
        Error::Alias => "rule 7",
        Error::Index => "rule 8",
        Error::NoPoseidon => "rule 9",
        Error::EmitCount => "rule 10",
        Error::Degree => "rule 11",
        Error::DegreeSaturated => "S11",
        Error::Ceiling => "rule 12",
        Error::Counts => "rule 13",
        Error::ScopeShape => "S1",
        Error::ScopeOutputs => "S2",
        Error::ScopeChallenges => "S3",
        Error::ScopeCopy => "S4",
        Error::ScopeConditions => "S5",
        Error::ScopeLanes => "S8",
        Error::ScopeSums | Error::ScopeHelperAlias => "S9",
        Error::ScopeSelectors => "S10",
        Error::ScopeDomains => "S12",
        Error::Masking => "masking",
        Error::Security => "rule 14",
        Error::Input => "input",
    }
}

const SECTION_NAMES: [&str; 8] = ["Shape", "Protocol", "PublicInputs", "Constants", "Poseidon2", "RowSets", "LogUpTables", "Program"];

/// Mnemonic of an opcode.
pub fn opcode_name(op: u8) -> &'static str {
    match op {
        OP_ADD => "ADD",
        OP_SUB => "SUB",
        OP_MUL => "MUL",
        OP_SQR => "SQR",
        OP_MULC => "MULC",
        OP_ADDC => "ADDC",
        OP_FMA => "FMA",
        OP_SQSUB => "SQSUB",
        OP_PACK4 => "PACK4",
        OP_PMA => "PMA",
        OP_SUM => "SUM",
        OP_LINC => "LINC",
        OP_LDCOL => "LDCOL",
        OP_LDCOLS => "LDCOLS",
        OP_LDPUB => "LDPUB",
        OP_LDCH => "LDCH",
        OP_LDCHS => "LDCHS",
        OP_LDK => "LDK",
        OP_MULP => "MULP",
        OP_SEL => "SEL",
        OP_EMIT => "EMIT",
        OP_EMITSUM => "EMITSUM",
        OP_SELPROD => "SELPROD",
        OP_ROWSEL => "ROWSEL",
        OP_SELSUM => "SELSUM",
        OP_DOTS => "DOTS",
        OP_POS2 => "POS2",
        OP_LOGUP => "LOGUP",
        OP_LANES => "LANES",
        _ => "unknown",
    }
}

/// A failure of the mirror, with the validator variant it predicts.
pub(crate) struct DFail {
    pub err: Error,
    pub f: Failure,
}

type R<T> = Result<T, Box<DFail>>;

fn df(err: Error, check: &str, msg: impl Into<String>, cause: impl Into<String>) -> Box<DFail> {
    let rule = rule_of(err);
    let stage = if rule.starts_with('S') || rule == "rule 14" { Stage::Registration } else { Stage::Description };
    Box::new(DFail { err, f: Failure::new(stage, check, msg, cause).rule(rule) })
}

trait At {
    fn off(self, off: usize, field: &str) -> Self;
    fn ins(self, i: usize, op: u8) -> Self;
    fn val(self, expected: impl Into<String>, actual: impl Into<String>) -> Self;
    fn sug(self, s: impl Into<String>) -> Self;
    fn with(self, f: impl FnOnce(&mut Failure)) -> Self;
}

impl At for Box<DFail> {
    fn off(mut self, off: usize, field: &str) -> Self {
        self.f.location.byte_offset = Some(off);
        self.f.location.field = Some(field.to_string());
        self
    }
    fn ins(mut self, i: usize, op: u8) -> Self {
        self.f.location.instruction = Some(i);
        if self.f.location.field.is_none() {
            self.f.location.field = Some(format!("program.instruction[{i}] {}", opcode_name(op)));
        }
        self
    }
    fn val(mut self, expected: impl Into<String>, actual: impl Into<String>) -> Self {
        self.f.expected = Some(expected.into());
        self.f.actual = Some(actual.into());
        self
    }
    fn sug(mut self, s: impl Into<String>) -> Self {
        self.f.suggestions.push(s.into());
        self
    }
    fn with(mut self, f: impl FnOnce(&mut Failure)) -> Self {
        f(&mut self.f);
        self
    }
}

/// Explains why a description is accepted or refused: by `validate` when `registration` is
/// false, by `register` (validate, S1 to S7, rule 14) when it is true.
pub fn explain_description(bytes: &[u8], registration: bool) -> Report {
    explain_description_named(bytes, registration, None)
}

/// [`explain_description`] with an optional map naming instructions and constraint lanes
/// (for example from a circuit-writing front end); the names of the located instruction and
/// lane are attached to the failure.
pub fn explain_description_named(bytes: &[u8], registration: bool, names: Option<&crate::report::SourceMap>) -> Report {
    let reference = if registration { solmath_stark_air::register(bytes) } else { solmath_stark_air::validate(bytes) };
    let mut report = Report {
        subject: Subject::Description,
        accepted: reference.is_ok(),
        reference_error: reference.err().map(|e| format!("{e:?}")),
        reference: if registration { "solmath_stark_air::register".into() } else { "solmath_stark_air::validate".into() },
        failure: None,
        consistent: true,
        facts: Vec::new(),
        notes: Vec::new(),
    };
    let walked = walk(bytes, registration, &mut report);
    let predicted = walked.as_ref().err().map(|d| d.err);
    report.consistent = predicted == reference.err();
    if let Err(d) = walked {
        let mut f = d.f;
        f.attach_names(names);
        if let Some(r) = &f.rule {
            let m = rule_meaning(r);
            if !m.is_empty() {
                f.details.insert(0, format!("{r}: {m}"));
            }
        }
        report.failure = Some(f);
    }
    report
}

fn walk(b: &[u8], registration: bool, report: &mut Report) -> R<()> {
    let air = view(b)?;
    let info = validate(&air)?;
    report.facts.push(("length".into(), format!("{} bytes", b.len())));
    report.facts.push(("constraints".into(), format!("{} lanes, {} sum terms", info.n_emit, info.n_sum)));
    report.facts.push(("degree bound".into(), format!("{} (sumcheck_degree {})", info.degree, air.sumcheck_degree)));
    report.facts.push(("static CU ceiling".into(), format!("{} (limit {})", group(info.cu), group(CU_LIMIT))));
    let p = solmath_stark_air::register::model_params(&air);
    if let Some(c) = ok128::derive(&p) {
        if ok128::wf(&c) && ok128::side(&c) {
            report.facts.push(("soundness".into(), format!("{} bits by the Lean model bound", bits(&c))));
        }
    }
    if !registration {
        return Ok(());
    }
    scope(&air)?;
    scope_lanes(&air)?;
    security(&air)
}

fn group(v: u64) -> String {
    let s = v.to_string();
    let mut out = String::new();
    for (i, ch) in s.chars().enumerate() {
        if i > 0 && (s.len() - i) % 3 == 0 {
            out.push(',');
        }
        out.push(ch);
    }
    out
}

// ------------------------------------------------------------------------------------------
// view (mirror of `solmath_stark_air::air::view`).

fn view(b: &[u8]) -> R<Air<'_>> {
    if b.len() < PREFIX_BYTES {
        return Err(df(Error::Truncated, "prefix", "the description holds the 16-byte header and the 32-byte directory", format!("the description is {} bytes, shorter than the 48-byte header and directory", b.len()))
            .val("at least 48 bytes", format!("{} bytes", b.len())));
    }
    if b[..8] != MAGIC {
        let at = (0..8).find(|&i| b[i] != MAGIC[i]).unwrap_or(0);
        return Err(df(Error::Magic, "magic", "the description starts with the magic ASPISAIR", "these bytes are not a solmath-stark circuit description (or the magic was altered)")
            .off(at, "header.magic")
            .val("ASPISAIR", String::from_utf8_lossy(&b[..8]).into_owned()));
    }
    let version = rd_u16(b, 8);
    if version != VERSION_1 && version != VERSION_2 {
        return Err(df(Error::Version, "version", "the format version is 1 or 2", "the description uses a format version this validator does not know")
            .off(8, "header.version")
            .val("1 or 2", version.to_string()));
    }
    let flags = rd_u16(b, 10);
    if version == VERSION_1 && flags != 0 {
        return Err(df(Error::Reserved, "reserved", "the reserved header field is 0 in version 1", "version 1 descriptions must have flags = 0").off(10, "header.reserved").val("0", flags.to_string()));
    }
    if version == VERSION_2 && !valid_v2_flags(flags) {
        return Err(df(Error::Reserved, "flags", "version 2 sets at least one known flag (FLAG_PREFIX=1, FLAG_LANES=2, FLAG_RUNS=4, FLAG_INTERVAL=8, FLAG_ACTIVE_RUNS=16, FLAG_DECLARED=32)", format!("version 2 header flags 0x{flags:04x} are invalid")).off(10, "header.flags").val("non-zero subset of 0x003f", format!("0x{flags:04x}")));
    }
    let total = rd_u32(b, 12) as usize;
    if total != b.len() || total > MAX_TOTAL_LEN {
        let cause = if total > MAX_TOTAL_LEN {
            format!("total_len {total} exceeds the 65,536-byte limit")
        } else {
            format!("total_len says {total} bytes but the description has {} bytes (truncated or extended after encoding)", b.len())
        };
        return Err(df(Error::TotalLen, "total-len", "total_len equals the byte length and is at most 65,536", cause).off(12, "header.total_len").val(b.len().to_string(), total.to_string()));
    }
    let mut sec_start = [0usize; N_SECTIONS];
    let mut sec_len = [0usize; N_SECTIONS];
    let mut at = PREFIX_BYTES;
    for s in 0..N_SECTIONS {
        let len = rd_u32(b, HEADER_BYTES + 4 * s) as usize;
        sec_start[s] = at;
        sec_len[s] = len;
        if len > b.len() || at + len > b.len() {
            return Err(df(Error::Length, "directory", format!("the {} section fits inside the description", SECTION_NAMES[s]), format!("the directory gives the {} section {len} bytes at offset {at}, past the end of the {}-byte description", SECTION_NAMES[s], b.len()))
                .off(HEADER_BYTES + 4 * s, &format!("directory.{}", SECTION_NAMES[s])));
        }
        at += len;
    }
    if at != b.len() {
        return Err(df(Error::Length, "directory-sum", "48 plus the eight section lengths equals the total length", format!("the sections end at byte {at} but the description has {} bytes", b.len()))
            .off(HEADER_BYTES, "directory")
            .val(b.len().to_string(), at.to_string()));
    }
    let sh = sec_start[SEC_SHAPE];
    if sec_len[SEC_SHAPE] < SHAPE_FIXED {
        return Err(df(Error::Truncated, "shape-length", "the Shape section holds its 8 fixed bytes", "the Shape section is shorter than its fixed part").off(sh, "shape"));
    }
    let log_rows = b[sh] as u32;
    let n_base = rd_u16(b, sh + 1) as u32;
    let n_c2 = rd_u16(b, sh + 3) as u32;
    let n_c1 = rd_u16(b, sh + 5) as u32;
    let n_open = b[sh + 7] as u32;
    let pr = sec_start[SEC_PROTOCOL];
    let pl = sec_len[SEC_PROTOCOL];
    if pl < PROTOCOL_FIXED + 2 {
        return Err(df(Error::Truncated, "protocol-length", "the Protocol section holds its 41 fixed bytes and the seed length", "the Protocol section is too short").off(pr, "protocol"));
    }
    let seed_len = rd_u16(b, pr + PROTOCOL_FIXED) as usize;
    if pl < PROTOCOL_FIXED + 2 + seed_len + 2 {
        return Err(df(Error::Truncated, "protocol-length", "the Protocol section holds the seed domain and the opening length", format!("the seed domain of {seed_len} bytes runs past the Protocol section")).off(pr + PROTOCOL_FIXED, "protocol.seed_len"));
    }
    let opening_len = rd_u16(b, pr + PROTOCOL_FIXED + 2 + seed_len) as usize;
    if pl != PROTOCOL_FIXED + 4 + seed_len + opening_len {
        return Err(df(Error::Length, "protocol-length", "the Protocol section length is 45 + seed_len + opening_len", "the Protocol section length does not match its domain strings")
            .off(HEADER_BYTES + 4, "directory.Protocol")
            .val((PROTOCOL_FIXED + 4 + seed_len + opening_len).to_string(), pl.to_string()));
    }
    let pu = sec_start[SEC_PUBLIC];
    if sec_len[SEC_PUBLIC] < 2 {
        return Err(df(Error::Truncated, "public-length", "the PublicInputs section holds n_pub", "the PublicInputs section is too short").off(pu, "public_inputs"));
    }
    let n_pub = rd_u16(b, pu) as usize;
    if sec_len[SEC_PUBLIC] != 2 + n_pub {
        return Err(df(Error::Length, "public-length", "the PublicInputs section is 2 + n_pub bytes", format!("n_pub is {n_pub} but the section has {} type bytes", sec_len[SEC_PUBLIC].saturating_sub(2)))
            .off(pu, "public_inputs.n_pub"));
    }
    let co = sec_start[SEC_CONST];
    if sec_len[SEC_CONST] < 2 {
        return Err(df(Error::Truncated, "constants-length", "the Constants section holds n_const", "the Constants section is too short").off(co, "constants"));
    }
    let n_const = rd_u16(b, co) as usize;
    if sec_len[SEC_CONST] != 2 + 4 * n_const {
        return Err(df(Error::Length, "constants-length", "the Constants section is 2 + 4 n_const bytes", format!("n_const is {n_const} but the section has {} bytes", sec_len[SEC_CONST])).off(co, "constants.n_const"));
    }
    let po = sec_start[SEC_POSEIDON];
    if sec_len[SEC_POSEIDON] < 1 {
        return Err(df(Error::Truncated, "poseidon-length", "the Poseidon2 section holds the present byte", "the Poseidon2 section is empty").off(po, "poseidon2"));
    }
    let want = if b[po] == 1 { 1 + POSEIDON_BODY_BYTES } else { 1 };
    if sec_len[SEC_POSEIDON] != want {
        return Err(df(Error::Length, "poseidon-length", format!("the Poseidon2 section is {want} bytes"), "the Poseidon2 section length does not match its present byte").off(po, "poseidon2.present").val(want.to_string(), sec_len[SEC_POSEIDON].to_string()));
    }
    let rs = sec_start[SEC_ROWSETS];
    let rs_end = rs + sec_len[SEC_ROWSETS];
    if sec_len[SEC_ROWSETS] < 1 {
        return Err(df(Error::Truncated, "rowsets-length", "the RowSets section holds n_sets", "the RowSets section is empty").off(rs, "row_sets"));
    }
    let n_sets = b[rs] as usize;
    if n_sets as u32 > MAX_ROWSETS {
        return Err(df(Error::RowSet, "rowsets-count", "at most 16 row sets", format!("the description declares {n_sets} row sets")).off(rs, "row_sets.n_sets").val("at most 16", n_sets.to_string()));
    }
    let mut p = rs + 1;
    for i in 0..n_sets {
        match solmath_stark_air::air::rowset_len(&b[..rs_end], p) {
            Ok(l) => p += l,
            Err(_) => return Err(df(Error::Truncated, "rowset-length", format!("row set {i} fits inside the RowSets section"), format!("row set {i} runs past the end of the RowSets section")).off(p, &format!("row_sets[{i}]"))),
        }
    }
    if p != rs_end {
        return Err(df(Error::Length, "rowsets-length", "the row sets fill the RowSets section exactly", format!("the row sets end at byte {p} but the section ends at {rs_end}")).off(p, "row_sets"));
    }
    let lu = sec_start[SEC_LOGUP];
    let lu_end = lu + sec_len[SEC_LOGUP];
    if sec_len[SEC_LOGUP] < 1 {
        return Err(df(Error::Truncated, "tables-length", "the LogUpTables section holds n_tables", "the LogUpTables section is empty").off(lu, "logup_tables"));
    }
    let n_tables = b[lu] as usize;
    if n_tables as u32 > MAX_TABLES {
        return Err(df(Error::LogUp, "tables-count", "at most 4 LogUp tables", format!("the description declares {n_tables} tables")).off(lu, "logup_tables.n_tables").val("at most 4", n_tables.to_string()));
    }
    let mut p = lu + 1;
    for i in 0..n_tables {
        match solmath_stark_air::air::table_view(&b[..lu_end], p) {
            Ok(t) => p = t.end,
            Err(_) => return Err(df(Error::Truncated, "table-length", format!("table {i} fits inside the LogUpTables section"), format!("table {i} runs past the end of the LogUpTables section")).off(p, &format!("logup_tables[{i}]"))),
        }
    }
    if p != lu_end {
        return Err(df(Error::Length, "tables-length", "the tables fill the LogUpTables section exactly", format!("the tables end at byte {p} but the section ends at {lu_end}")).off(p, "logup_tables"));
    }
    let pg = sec_start[SEC_PROGRAM];
    if sec_len[SEC_PROGRAM] < 4 {
        return Err(df(Error::Truncated, "program-length", "the Program section holds n_regs and n_instr", "the Program section is too short").off(pg, "program"));
    }
    let _ = (log_rows, n_base, n_c2, n_c1, n_open);
    // Everything `view` checks is now checked; the original builds the structure.
    solmath_stark_air::view(b).map_err(|e| df(e, "view", "view accepts the description", "not located"))
}

// ------------------------------------------------------------------------------------------
// validate (mirror of `solmath_stark_air::validate::validate`).

type Deg = [u8; 28];
const ZD: Deg = [0u8; 28];

fn dmax(a: &Deg, b: &Deg) -> Deg {
    let mut o = ZD;
    for j in 0..28 {
        o[j] = a[j].max(b[j]);
    }
    o
}
fn dadd(a: &Deg, b: &Deg) -> Deg {
    let mut o = ZD;
    for j in 0..28 {
        o[j] = a[j].saturating_add(b[j]);
    }
    o
}
fn dscale(a: &Deg, k: u8) -> Deg {
    let mut o = ZD;
    for j in 0..28 {
        o[j] = a[j].saturating_mul(k);
    }
    o
}

fn opening_degree(kind: u8, n: usize) -> Deg {
    let mut o = ZD;
    for j in 0..n {
        o[j] = if kind == OPEN_SUCCESSOR { (j + 1) as u8 } else { 1 };
    }
    o
}

const P_M31: u32 = 0x7fff_ffff;

pub(crate) struct Info {
    n_emit: u32,
    n_sum: u32,
    degree: u32,
    cu: u64,
}

fn check_rowset(air: &Air, s: usize, at: usize) -> R<()> {
    let b = air.bytes;
    let n = air.log_rows;
    let e = |check: &str, msg: String, off: usize, field: String| df(Error::RowSet, check, msg.clone(), format!("row set {s}: {msg} does not hold")).off(off, &field).with(|f| f.location.row_set = Some(s));
    let nl = b[at] as u32;
    if nl > n || nl > MAX_SEL_BITS || n - nl > MAX_SEL_BITS {
        return Err(e("rowset-nl", format!("nl = {nl} satisfies nl <= n = {n}, nl <= 10 and n - nl <= 10"), at, format!("row_sets[{s}].nl")));
    }
    let n_groups = b[at + 1] as usize;
    if n_groups < 1 || n_groups as u32 > MAX_GROUPS {
        return Err(e("rowset-groups", format!("1 <= n_groups = {n_groups} <= 64"), at + 1, format!("row_sets[{s}].n_groups")));
    }
    let lo_lim = 1u32 << nl;
    let hi_lim = 1u32 << (n - nl);
    let mut goff = vec![0usize; n_groups];
    let mut p = at + 2;
    for g in 0..n_groups {
        goff[g] = p;
        let n_lo = b[p] as usize;
        if n_lo < 1 {
            return Err(e("rowset-lo", format!("group {g} has at least one lo value"), p, format!("row_sets[{s}].group[{g}].n_lo")));
        }
        for i in 0..n_lo {
            let v = b[p + 1 + i] as u32;
            if v >= lo_lim || (i > 0 && v <= b[p + i] as u32) {
                return Err(e("rowset-lo", format!("lo values of group {g} are strictly increasing and below 2^nl = {lo_lim} (value {i} is {v})"), p + 1 + i, format!("row_sets[{s}].group[{g}].lo[{i}]")));
            }
        }
        p += 1 + n_lo;
        let n_hi = rd_u16(b, p) as usize;
        if n_hi < 1 {
            return Err(e("rowset-hi", format!("group {g} has at least one hi value"), p, format!("row_sets[{s}].group[{g}].n_hi")));
        }
        for i in 0..n_hi {
            let v = rd_u16(b, p + 2 + 2 * i) as u32;
            if v >= hi_lim || (i > 0 && v <= rd_u16(b, p + 2 * i) as u32) {
                return Err(e("rowset-hi", format!("hi values of group {g} are strictly increasing and below 2^(n-nl) = {hi_lim} (value {i} is {v})"), p + 2 + 2 * i, format!("row_sets[{s}].group[{g}].hi[{i}]")));
            }
        }
        p += 2 + 2 * n_hi;
    }
    for g in 1..n_groups {
        let (a, c) = (goff[g - 1], goff[g]);
        let la = b[a] as usize;
        let lc = b[c] as usize;
        let mut ordered = la < lc;
        for i in 0..la.min(lc) {
            if b[a + 1 + i] != b[c + 1 + i] {
                ordered = b[a + 1 + i] < b[c + 1 + i];
                break;
            }
        }
        if !ordered {
            return Err(e("rowset-order", format!("groups {} and {g} are in strictly increasing order of their lo lists", g - 1), c, format!("row_sets[{s}].group[{g}]")));
        }
    }
    for g1 in 0..n_groups {
        for g2 in g1 + 1..n_groups {
            let lo1: Vec<u8> = b[goff[g1] + 1..goff[g1] + 1 + b[goff[g1]] as usize].to_vec();
            let lo2: Vec<u8> = b[goff[g2] + 1..goff[g2] + 1 + b[goff[g2]] as usize].to_vec();
            if lo1.iter().any(|x| lo2.contains(x)) {
                let h1 = goff[g1] + 1 + lo1.len();
                let h2 = goff[g2] + 1 + lo2.len();
                let hi1: Vec<u16> = (0..rd_u16(b, h1) as usize).map(|i| rd_u16(b, h1 + 2 + 2 * i)).collect();
                let hi2: Vec<u16> = (0..rd_u16(b, h2) as usize).map(|i| rd_u16(b, h2 + 2 + 2 * i)).collect();
                if hi1.iter().any(|x| hi2.contains(x)) {
                    return Err(e("rowset-disjoint", format!("groups {g1} and {g2} share no row"), goff[g2], format!("row_sets[{s}].group[{g2}]")));
                }
            }
        }
    }
    Ok(())
}

fn check_table(air: &Air, ti: usize, t: &solmath_stark_air::air::TableView, at: usize) -> R<()> {
    let b = air.bytes;
    let n = air.log_rows;
    let e = |check: &str, msg: String, off: usize, field: String| df(Error::LogUp, check, msg.clone(), format!("table {ti}: {msg} does not hold")).off(off, &field).with(|f| f.location.table = Some(ti));
    if t.n_p < 1 || t.n_p > MAX_SIDES_EACH || t.n_c < 1 || t.n_c > MAX_SIDES_EACH {
        return Err(e("table-sides", format!("1 <= n_p = {} <= 4 and 1 <= n_c = {} <= 4", t.n_p, t.n_c), at, format!("logup_tables[{ti}].n_p")));
    }
    if t.nl > n || t.nl > MAX_SEL_BITS || n - t.nl > MAX_SEL_BITS {
        return Err(e("table-nl", format!("nl = {} satisfies nl <= n, nl <= 10, n - nl <= 10", t.nl), at + 2, format!("logup_tables[{ti}].nl")));
    }
    if t.n_lanes < 1 || t.n_lanes > MAX_LANES || t.tag_base >= P_M31 {
        return Err(e("table-lanes", format!("1 <= n_lanes = {} <= 64 and tag_base = {} below p", t.n_lanes, t.tag_base), at + 3, format!("logup_tables[{ti}].n_lanes")));
    }
    if t.n_windows < 1 || t.n_windows > MAX_WINDOWS {
        return Err(e("table-windows", format!("1 <= n_windows = {} <= 64", t.n_windows), at + 8, format!("logup_tables[{ti}].n_windows")));
    }
    let mut start = [0u32; 64];
    let mut len = [0u32; 64];
    for w in 0..t.n_windows as usize {
        let wa = t.windows_at + 3 * w;
        let kind = b[wa];
        let a = b[wa + 1] as u32;
        let c = b[wa + 2] as u32;
        let fld = format!("logup_tables[{ti}].window[{w}]");
        if kind == WINDOW_DIRECT {
            if c < 1 || a + c > t.n_lanes {
                return Err(e("window", format!("direct window {w} (start {a}, length {c}) lies inside the {} lanes", t.n_lanes), wa, fld));
            }
            start[w] = a;
            len[w] = c;
        } else if kind == WINDOW_CONCAT {
            if a as usize >= w || c as usize >= w || start[c as usize] != start[a as usize] + len[a as usize] {
                return Err(e("window", format!("concatenation window {w} joins earlier adjacent windows {a} and {c}"), wa, fld));
            }
            start[w] = start[a as usize];
            len[w] = len[a as usize] + len[c as usize];
        } else {
            return Err(e("window", format!("window {w} has kind 0 or 1 (it has {kind})"), wa, fld));
        }
        if len[w] > MAX_WINDOW_LEN {
            return Err(e("window", format!("window {w} is at most 64 lanes long"), wa, fld));
        }
    }
    if t.n_entries < 1 || t.n_entries > MAX_ENTRIES {
        let off = if t.runs { t.entries_at - 4 } else { t.entries_at - 2 };
        return Err(e("table-entries", format!("1 <= n_entries = {} <= 4096", t.n_entries), off, format!("logup_tables[{ti}].n_entries")));
    }
    let n_sides = t.n_p + t.n_c;
    let hi_lim = 1u32 << (n - t.nl);
    let lo_lim = 1u32 << t.nl;
    if t.runs {
        if t.n_runs < 1 {
            return Err(e("table-runs", "n_runs >= 1 in a run-encoded table".into(), t.entries_at - 2, format!("logup_tables[{ti}].n_runs")));
        }
        let mut p = t.entries_at;
        let mut total = 0u32;
        let mut prev_key: u64 = 0;
        let mut group_key: u64 = u64::MAX;
        let mut group_count = 0u32;
        let mut seen = [0u64; 16];
        for r in 0..t.n_runs as usize {
            if p + RUN_BYTES > t.end {
                return Err(e("run-truncated", format!("run {r} fits inside table {ti}"), p, format!("logup_tables[{ti}].run[{r}]")));
            }
            let side = b[p] as u32;
            let lo = b[p + 1] as u32;
            let win = b[p + 2] as u32;
            let cond = b[p + 3];
            let cp = rd_u16(b, p + 4) as u32;
            let count = rd_u16(b, p + 6) as u32;
            let run_at = p;
            p += RUN_BYTES;
            if count < 1 || p + RUN_ENTRY_BYTES * count as usize > t.end {
                return Err(e("run-count", format!("run {r} has count >= 1 and fits inside table {ti}"), run_at + 6, format!("logup_tables[{ti}].run[{r}].count")));
            }
            let key = ((side as u64) << 48) | ((lo as u64) << 40) | ((win as u64) << 32) | ((cond as u64) << 16) | cp as u64;
            if r > 0 && key <= prev_key {
                return Err(e("run-order", format!("run {r} follows run {} in strictly increasing (side, lo, window, cond, cond_pub) order", r - 1), run_at, format!("logup_tables[{ti}].run[{r}]")));
            }
            prev_key = key;
            let gk = key >> 40;
            if gk != group_key {
                group_key = gk;
                group_count = 0;
                seen = [0u64; 16];
            }
            let mut prev_block = 0u32;
            for i in 0..count as usize {
                let block = rd_u16(b, p) as u32;
                let delta = rd_u32(b, p + 2);
                let fld = format!("logup_tables[{ti}].run[{r}].entry[{i}]");
                let ee = |check: &str, msg: String| e(check, msg, p, fld.clone()).with(|f| f.location.entry = Some((total as usize) + i));
                if side >= n_sides || block >= hi_lim || lo >= lo_lim {
                    return Err(ee("entry-range", format!("run {r} entry {i}: side {side} < {n_sides}, block {block} < {hi_lim}, lo {lo} < {lo_lim}")));
                }
                if delta >= TAG_DELTA_LIMIT || t.tag_base as u64 + delta as u64 >= P_M31 as u64 {
                    return Err(ee("entry-tag", format!("run {r} entry {i}: tag_delta {delta} < 2^24 and tag_base + tag_delta < p")));
                }
                if win >= t.n_windows {
                    return Err(ee("entry-window", format!("run {r} entry {i}: window {win} < n_windows {}", t.n_windows)));
                }
                if cond == COND_ALWAYS {
                    if cp != 0 {
                        return Err(ee("entry-cond", format!("run {r}: cond_pub is 0 when cond is 0")));
                    }
                } else if cond == COND_SET || cond == COND_CLEAR {
                    if cp >= air.n_pub || b[air.pub_types + cp as usize] != PUB_BIT {
                        return Err(ee("entry-cond", format!("run {r}: cond_pub {cp} names a bit-typed public input")));
                    }
                } else {
                    return Err(ee("entry-cond", format!("run {r}: cond is 0, 1 or 2 (it is {cond})")));
                }
                if i > 0 && block <= prev_block {
                    return Err(ee("run-block-order", format!("run {r} entry {i} has strictly increasing block {block} > {prev_block}")));
                }
                prev_block = block;
                let (word, bit) = ((block >> 6) as usize, block & 63);
                if (seen[word] >> bit) & 1 == 1 {
                    return Err(ee("entry-dup-block", format!("duplicate (side {side}, lo {lo}, block {block}) across runs")));
                }
                seen[word] |= 1u64 << bit;
                p += RUN_ENTRY_BYTES;
            }
            group_count += count;
            if group_count > MAX_GROUP_ENTRIES {
                return Err(e("entry-group", format!("at most 256 entries share (side {side}, lo {lo})"), run_at, format!("logup_tables[{ti}].run[{r}]")));
            }
            total += count;
        }
        if total != t.n_entries || p != t.end {
            return Err(e("run-total", format!("run entry counts sum to n_entries = {} (got {total})", t.n_entries), t.entries_at - 4, format!("logup_tables[{ti}].n_entries")));
        }
        return Ok(());
    }
    let mut prev: u64 = 0;
    let mut group_key: u64 = u64::MAX;
    let mut group_count = 0u32;
    for en in 0..t.n_entries as usize {
        let ea = t.entries_at + ENTRY_BYTES * en;
        let side = b[ea] as u32;
        let block = rd_u16(b, ea + 1) as u32;
        let lo = b[ea + 3] as u32;
        let delta = rd_u32(b, ea + 4);
        let win = b[ea + 8] as u32;
        let cond = b[ea + 9];
        let cp = rd_u16(b, ea + 10) as u32;
        let fld = format!("logup_tables[{ti}].entry[{en}]");
        let ee = |check: &str, msg: String| e(check, msg, ea, fld.clone()).with(|f| f.location.entry = Some(en));
        if side >= n_sides || block >= hi_lim || lo >= lo_lim {
            return Err(ee("entry-range", format!("entry {en}: side {side} < {n_sides}, block {block} < {hi_lim}, lo {lo} < {lo_lim}")));
        }
        if delta >= TAG_DELTA_LIMIT || t.tag_base as u64 + delta as u64 >= P_M31 as u64 {
            return Err(ee("entry-tag", format!("entry {en}: tag_delta {delta} < 2^24 and tag_base + tag_delta < p")));
        }
        if win >= t.n_windows {
            return Err(ee("entry-window", format!("entry {en}: window {win} < n_windows {}", t.n_windows)));
        }
        if cond == COND_ALWAYS {
            if cp != 0 {
                return Err(ee("entry-cond", format!("entry {en}: cond_pub is 0 when cond is 0")));
            }
        } else if cond == COND_SET || cond == COND_CLEAR {
            if cp >= air.n_pub || b[air.pub_types + cp as usize] != PUB_BIT {
                return Err(ee("entry-cond", format!("entry {en}: cond_pub {cp} names a bit-typed public input")));
            }
        } else {
            return Err(ee("entry-cond", format!("entry {en}: cond is 0, 1 or 2 (it is {cond})")));
        }
        let key = ((side as u64) << 40) | ((lo as u64) << 20) | block as u64;
        if en > 0 && key <= prev {
            return Err(ee("entry-order", format!("entry {en} follows entry {} in strictly increasing (side, lo, block) order", en - 1)));
        }
        prev = key;
        let gk = key >> 20;
        if gk == group_key {
            group_count += 1;
        } else {
            group_key = gk;
            group_count = 1;
        }
        if group_count > MAX_GROUP_ENTRIES {
            return Err(ee("entry-group", format!("at most 256 entries share (side {side}, lo {lo})")));
        }
    }
    Ok(())
}

struct Ck {
    n_regs: usize,
    def: Vec<bool>,
    deg: Vec<Deg>,
    i: usize,
    op: u8,
    pc_abs: usize,
}

impl Ck {
    fn at(&self, d: Box<DFail>) -> Box<DFail> {
        d.off(self.pc_abs, &format!("program.instruction[{}] {}", self.i, opcode_name(self.op))).ins(self.i, self.op)
    }
    fn read(&self, r: u16) -> R<Deg> {
        let r = r as usize;
        let (i, op) = (self.i, opcode_name(self.op));
        if r >= self.n_regs {
            return Err(self.at(df(Error::Register, "register-range", format!("instruction {i} ({op}) reads registers below n_regs = {}", self.n_regs), format!("instruction {i} ({op}) reads register {r}, but the program has {} registers", self.n_regs)).with(|f| f.location.register = Some(r))).sug(format!("raise n_regs to at least {}", r + 1)));
        }
        if !self.def[r] {
            return Err(self.at(df(Error::Undefined, "undefined-register", format!("instruction {i} ({op}) reads only registers written earlier"), format!("instruction {i} ({op}) reads register {r} before it is written")).with(|f| f.location.register = Some(r))).sug(format!("write register {r} before instruction {i}, or read the register that holds the intended value")));
        }
        Ok(self.deg[r])
    }
    fn read_block(&self, x: u16, m: usize) -> R<Deg> {
        let x = x as usize;
        let (i, op) = (self.i, opcode_name(self.op));
        if m == 0 || x + m > self.n_regs {
            return Err(self.at(df(Error::Register, "register-range", format!("instruction {i} ({op}) reads a block inside the register file"), format!("instruction {i} ({op}) reads registers {x}..{} but the program has {} registers", x + m, self.n_regs)).with(|f| f.location.register = Some(x))).sug(format!("raise n_regs to at least {}", x + m)));
        }
        let mut d = ZD;
        for k in 0..m {
            if !self.def[x + k] {
                let r = x + k;
                return Err(self.at(df(Error::Undefined, "undefined-register", format!("instruction {i} ({op}) reads only registers written earlier"), format!("instruction {i} ({op}) reads register {r} (element {k} of the block at {x}) before it is written")).with(|f| f.location.register = Some(r))));
            }
            d = dmax(&d, &self.deg[x + k]);
        }
        Ok(d)
    }
    fn check_out(&self, d: u16, m: usize) -> R<()> {
        let d = d as usize;
        let (i, op) = (self.i, opcode_name(self.op));
        if m == 0 || d + m > self.n_regs {
            return Err(self.at(df(Error::Register, "register-range", format!("instruction {i} ({op}) writes inside the register file"), format!("instruction {i} ({op}) writes registers {d}..{} but the program has {} registers", d + m, self.n_regs)).with(|f| f.location.register = Some(d))).sug(format!("raise n_regs to at least {}", d + m)));
        }
        if d < 2 {
            let x = self.at(df(Error::ConstantRegister, "write-constant-register", format!("instruction {i} ({op}) does not write register 0 or 1"), format!("instruction {i} ({op}) writes register {d}, which holds the constant {d}")).with(|f| f.location.register = Some(d)));
            return Err(x.sug("write to a register numbered 2 or more"));
        }
        Ok(())
    }
    fn write(&mut self, d: u16, deg: Deg) -> R<()> {
        self.check_out(d, 1)?;
        self.def[d as usize] = true;
        self.deg[d as usize] = deg;
        Ok(())
    }
    fn write_block(&mut self, d: u16, m: usize, deg: Deg) -> R<()> {
        self.check_out(d, m)?;
        for k in 0..m {
            self.def[d as usize + k] = true;
            self.deg[d as usize + k] = deg;
        }
        Ok(())
    }
    fn err(&self, e: Error, check: &str, msg: String, cause: String) -> Box<DFail> {
        self.at(df(e, check, msg, cause))
    }
    fn alias(&self, d: u16, outs: usize, x: u16, k: usize) -> Box<DFail> {
        let (i, op) = (self.i, opcode_name(self.op));
        self.err(Error::Alias, "output-alias", format!("the outputs of instruction {i} ({op}) are disjoint from its inputs"), format!("instruction {i} ({op}) writes registers {d}..{} which overlap its input registers {x}..{}", d as usize + outs, x as usize + k))
            .sug("move the output block to registers not read by this instruction")
    }
}

fn overlaps(d: u16, m: usize, x: u16, k: usize) -> bool {
    let (d, x) = (d as usize, x as usize);
    d < x + k && x < d + m
}

fn pos2_degree(zall: &Deg, z0: &Deg, xr: &Deg, sall: &Deg, u: &[Deg], blk: &Deg, loc: &[Deg]) -> [Deg; 7] {
    let lmax = |idx: &[usize]| -> Deg {
        let mut m = ZD;
        for &i in idx {
            m = dmax(&m, &loc[i]);
        }
        m
    };
    let a = dscale(&dmax(zall, xr), 5);
    let lead = dscale(&a, 5);
    let cf = lmax(&[1, 9, 10]);
    let m = dscale(&dmax(zall, &cf), 5);
    let full = dscale(&dmax(&m, &cf), 5);
    let cq = lmax(&[2, 3, 4, 5]);
    let t0 = dscale(&dmax(z0, &cq), 5);
    let after1 = dmax(&t0, zall);
    let r1 = dmax(&u[0], &after1);
    let t1 = dscale(&dmax(&u[0], &cq), 5);
    let after2 = dmax(&t1, &after1);
    let r2 = dmax(&u[1], &after2);
    let t2 = dscale(&dmax(&u[1], &cq), 5);
    let after3 = dmax(&t2, &after2);
    let r3 = dmax(&u[2], &after3);
    let t3 = dscale(&dmax(&u[2], &cq), 5);
    let quad = dmax(&t3, &after3);
    let cd = lmax(&[6, 7, 8]);
    let e0 = dscale(&dmax(z0, &cd), 5);
    let afterd = dmax(&e0, zall);
    let dbl = dmax(&dscale(&dmax(&afterd, &cd), 5), &afterd);
    let mut km = dadd(&loc[0], &dmax(sall, &lead));
    km = dmax(&km, &dadd(&cf, &dmax(sall, &full)));
    km = dmax(&km, &dadd(&cq, &dmax(sall, &quad)));
    km = dmax(&km, &dadd(&cd, &dmax(sall, &dbl)));
    let mut out = [ZD; 7];
    for g in 0..6 {
        out[g] = dadd(blk, &km);
    }
    out[6] = dadd(blk, &dadd(&cq, &dmax(&r1, &dmax(&r2, &r3))));
    out
}

fn validate(air: &Air) -> R<Info> {
    let b = air.bytes;
    let n = air.log_rows;
    let sh = air.sec_start[SEC_SHAPE];
    let pr = air.sec_start[SEC_PROTOCOL];
    let shape = |check: &str, msg: String, off: usize, field: &str| df(Error::Shape, check, msg.clone(), format!("the Shape section breaks a field rule: {msg}")).off(off, field);
    if n < MIN_LOG_ROWS || n > MAX_LOG_ROWS || n % 2 != 0 {
        return Err(shape("log-rows", format!("log_rows = {n} is even and from 8 to 20"), sh, "shape.log_rows").sug("use an even log_rows from 8 to 20 (pad the trace to that many rows)"));
    }
    if air.n_base < 1 || air.n_c2 < 1 || air.n_cols > MAX_COLS {
        return Err(shape("columns", format!("n_base = {} >= 1, n_c2 = {} >= 1 and n_base + n_c2 + n_c1 = {} <= 255", air.n_base, air.n_c2, air.n_cols), sh + 1, "shape.n_base"));
    }
    if air.n_open < 1 || air.n_open as usize > MAX_OPEN {
        return Err(shape("openings-count", format!("1 <= n_open = {} <= 4", air.n_open), sh + 7, "shape.n_open"));
    }
    let digits = (n / 2) as usize;
    let want = SHAPE_FIXED + 5 * air.n_open as usize + digits;
    if !air.layout_length_ok() {
        return Err(df(Error::Length, "shape-length", format!("the Shape section needs {want} fixed bytes and the declared layout"), format!("the Shape section has {} bytes", air.sec_len[SEC_SHAPE])).off(HEADER_BYTES, "directory.Shape").val(want.to_string(), air.sec_len[SEC_SHAPE].to_string()));
    }
    let mut open_kind = [0u8; MAX_OPEN];
    for o in 0..air.n_open as usize {
        let oa = sh + SHAPE_FIXED + 5 * o;
        let kind = b[oa];
        let param = rd_u32(b, oa + 1);
        let ok = match kind {
            OPEN_IDENTITY | OPEN_SUCCESSOR => param == 0,
            OPEN_XOR => param >= 1 && (param as u64) < (1u64 << n),
            _ => false,
        };
        if !ok || (o == 0 && kind != OPEN_IDENTITY) {
            let msg = if o == 0 && kind != OPEN_IDENTITY && ok {
                "opening 0 is the identity".to_string()
            } else {
                format!("opening {o} (kind {kind}, parameter {param}) is identity or successor with parameter 0, or xor with 1 <= mask < 2^n")
            };
            return Err(shape("opening", msg, oa, &format!("shape.openings[{o}]")));
        }
        for q in 0..o {
            let qa = sh + SHAPE_FIXED + 5 * q;
            if b[qa] == kind && rd_u32(b, qa + 1) == param {
                return Err(shape("opening-duplicate", format!("openings {q} and {o} differ"), oa, &format!("shape.openings[{o}]")).sug(format!("remove opening {o} and read opening {q} instead")));
            }
        }
        if air.masked && kind == OPEN_XOR && param >= air.alignment() {
            return Err(df(Error::Masking, "masking-xor", format!("masked XOR opening {o} mask {param} preserves blocks of size {}", air.alignment()), format!("masked XOR opening {o} has mask {param} >= alignment = {}", air.alignment())).off(oa, &format!("shape.openings[{o}]")));
        }
        open_kind[o] = kind;
    }
    let tau_at = sh + SHAPE_FIXED + 5 * air.n_open as usize;
    let mut seen = 0u32;
    for k in 0..digits {
        let t = b[tau_at + k] as u32;
        if t as usize >= digits || seen & (1 << t) != 0 {
            return Err(shape("tau", format!("tau is a permutation of 0..{digits} (entry {k} is {t})"), tau_at + k, &format!("shape.tau[{k}]")));
        }
        seen |= 1 << t;
    }
    // Protocol.
    let log_blowup = b[pr] as u32;
    let queries = b[pr + 1];
    let query_blocks = b[pr + 2] as u32;
    let query_draws = rd_u16(b, pr + 3) as u32;
    let ood_points = b[pr + 5];
    let ood_attempts = b[pr + 6];
    let zk_byte = b[pr + 10];
    let proto = |check: &str, msg: String, off: usize, field: &str| df(Error::Protocol, check, msg.clone(), format!("the Protocol section breaks a field rule: {msg}")).off(off, field);
    if log_blowup < 1 || n + log_blowup > MAX_DOMAIN_LOG {
        return Err(proto("log-blowup", format!("log_blowup = {log_blowup} >= 1 and log_rows + log_blowup = {} <= 28", n + log_blowup), pr, "protocol.log_blowup").sug(format!("use log_blowup at most {}", MAX_DOMAIN_LOG.saturating_sub(n))));
    }
    if queries < 1 || queries > MAX_QUERIES {
        return Err(proto("queries", format!("1 <= queries = {queries} <= 64"), pr + 1, "protocol.queries"));
    }
    if query_blocks < 1 || query_draws > 8 * query_blocks || query_draws < queries as u32 {
        return Err(proto("query-draws", format!("queries = {queries} <= query_draws = {query_draws} <= 8 query_blocks = {}", 8 * query_blocks), pr + 2, "protocol.query_blocks").sug(format!("set query_blocks to at least {} and query_draws between {queries} and 8 query_blocks", (queries as u32).div_ceil(8).max(1))));
    }
    if ood_points < 1 || ood_points > MAX_OOD || ood_attempts < 1 {
        return Err(proto("ood", format!("1 <= ood_points = {ood_points} <= 4 and ood_max_attempts = {ood_attempts} >= 1"), pr + 5, "protocol.ood_points"));
    }
    if air.sumcheck_degree < 2 {
        return Err(proto("sumcheck-degree-min", format!("sumcheck_degree = {} >= 2", air.sumcheck_degree), pr + 7, "protocol.sumcheck_degree"));
    }
    if air.post_c2 < 1 || air.n_ch + n + 1 > MAX_SEMANTIC_ROWS {
        return Err(proto("transcript-rows", format!("post_c2 = {} >= 1 and n_ch + n + 1 = {} <= 64", air.post_c2, air.n_ch + n + 1), pr + 9, "protocol.post_c2"));
    }
    match zk_byte {
        0 => {
            if air.mask_col != 0 {
                return Err(proto("mask-col", format!("mask_col is 0 when zk is 0 (it is {})", air.mask_col), pr + 11, "protocol.mask_col"));
            }
        }
        1 => {
            if air.mask_col >= air.n_cols {
                return Err(proto("mask-col", format!("mask_col = {} < n_cols = {}", air.mask_col, air.n_cols), pr + 11, "protocol.mask_col"));
            }
        }
        _ => return Err(proto("zk", format!("zk is 0 or 1 (it is {zk_byte})"), pr + 10, "protocol.zk")),
    }
    if air.declared() {
        if air.check_declaration().is_err() {
            return Err(df(Error::Masking, "declared-mask", "declared mask layout requires n <= 16, zk = 1, n_c1 = 1, mask_col last, valid boundary dictionary, and disjoint in-range coefficient positions", "the description violates a declared mask layout rule").off(sh, "shape"));
        }
    }
    if air.masked {
        let rows = 1u32 << n;
        let h = n * (air.sumcheck_degree + 1);
        let points = air.n_open + 1 + ood_points as u32;
        let fibres = 4 * queries as u32;
        if !air.padding_fits(b[tau_at], queries as u32, 5 * points + fibres)
            || !air.zk || air.n_c1 != 1 || air.mask_col + 1 != air.n_cols || air.n_c2 < 2
            || rows < h + points - 1 + fibres
        {
            return Err(df(Error::Masking, "masking-shape", "prefix masking requires capacity in each query channel, zk = 1, n_c1 = 1, mask_col last, n_c2 >= 2, and sufficient padding rows for rank", "the description violates a prefix-masking shape or rank-padding condition").off(pr, "protocol"));
        }
    }
    if air.zc + n > air.n_ch || air.theta >= air.n_ch {
        return Err(proto("challenge-indices", format!("zc + n = {} <= n_ch = {} and theta_index = {} < n_ch", air.zc + n, air.n_ch, air.theta), pr + 13, "protocol.zc"));
    }
    for s in 0..3 {
        if rd_u16(b, pr + 17 + 2 * s) == 0 {
            return Err(proto("slot-nodes", format!("slot_nodes[{s}] >= 1"), pr + 17 + 2 * s, &format!("protocol.slot_nodes[{s}]")));
        }
    }
    if b[pr + 23] != 2 || b[pr + 24] != 2 {
        return Err(proto("fold-arity", format!("fold_log_arity is [2, 2] (it is [{}, {}])", b[pr + 23], b[pr + 24]), pr + 23, "protocol.fold_log_arity"));
    }
    if rd_u16(b, pr + 17) != rd_u16(b, pr + 19) {
        return Err(proto("slot-nodes-equal", format!("slot_nodes[0] = {} equals slot_nodes[1] = {}", rd_u16(b, pr + 17), rd_u16(b, pr + 19)), pr + 17, "protocol.slot_nodes"));
    }
    if air.seed_len < 1 || air.seed_len > MAX_SEED_DOMAIN_BYTES as usize || air.opening_len < 1 || air.opening_len > MAX_DOMAIN_BYTES as usize {
        return Err(proto("domains", format!("1 <= seed_len = {} <= 160 and 1 <= opening_len = {} <= 255", air.seed_len, air.opening_len), pr + PROTOCOL_FIXED, "protocol.seed_len"));
    }
    // Public inputs.
    let pu = air.sec_start[SEC_PUBLIC];
    if air.n_pub > MAX_PUB {
        return Err(df(Error::PublicTypes, "public-count", "n_pub <= 4096", format!("the description declares {} public inputs", air.n_pub)).off(pu, "public_inputs.n_pub"));
    }
    for p in 0..air.n_pub {
        let t = b[air.pub_types + p as usize];
        if t > PUB_EXT || (p >= air.n_small && t != PUB_EXT) {
            let msg = if t > PUB_EXT { format!("public input {p} has type 0, 1 or 2 (it has {t})") } else { format!("public input {p} (type {t}) precedes every extension input; extension inputs come last") };
            return Err(df(Error::PublicTypes, "public-type", msg.clone(), msg).off(air.pub_types + p as usize, &format!("public_inputs.type[{p}]")).with(|f| f.location.public_input = Some(p as usize)));
        }
    }
    // Constants.
    let co = air.sec_start[SEC_CONST];
    if air.n_const > MAX_CONST {
        return Err(df(Error::Constant, "constant-count", "n_const <= 4096", format!("the description declares {} constants", air.n_const)).off(co, "constants.n_const"));
    }
    for i in 0..air.n_const as usize {
        let v = rd_u32(b, air.const_at + 4 * i);
        if v >= P_M31 {
            return Err(df(Error::Constant, "constant-range", format!("constant {i} is below p"), format!("constant {i} is {v}, not a canonical M31 value")).off(air.const_at + 4 * i, &format!("constants[{i}]")).val("below 2147483647", v.to_string()));
        }
    }
    // Poseidon2.
    let po = air.sec_start[SEC_POSEIDON];
    if b[po] > 1 {
        return Err(df(Error::Poseidon, "poseidon-present", "the present byte is 0 or 1", format!("the Poseidon2 present byte is {}", b[po])).off(po, "poseidon2.present"));
    }
    if air.poseidon_present {
        for i in 0..2 * POSEIDON_RC_EXT + POSEIDON_RC_INT {
            if rd_u32(b, air.poseidon_at + 4 * i) >= P_M31 {
                return Err(df(Error::Poseidon, "poseidon-constant", format!("Poseidon2 round constant {i} is below p"), format!("Poseidon2 round constant {i} is not a canonical M31 value")).off(air.poseidon_at + 4 * i, &format!("poseidon2.rc[{i}]")));
            }
        }
        let sh_at = air.poseidon_at + 4 * (2 * POSEIDON_RC_EXT + POSEIDON_RC_INT);
        for i in 0..POSEIDON_SHIFTS {
            if b[sh_at + i] > MAX_SHIFT {
                return Err(df(Error::Poseidon, "poseidon-shift", format!("Poseidon2 shift {i} is at most 32"), format!("Poseidon2 shift {i} is {}", b[sh_at + i])).off(sh_at + i, &format!("poseidon2.shifts[{i}]")));
            }
        }
    }
    for s in 0..air.n_sets as usize {
        check_rowset(air, s, air.set_at[s])?;
    }
    let mut tables: Vec<solmath_stark_air::air::TableView> = Vec::new();
    for t in 0..air.n_tables as usize {
        let tv = solmath_stark_air::air::table_view(b, air.table_at[t]).map_err(|e| df(e, "table", "table_view", "not located"))?;
        check_table(air, t, &tv, air.table_at[t])?;
        tables.push(tv);
    }
    // Program.
    let pg = air.sec_start[SEC_PROGRAM];
    let n_regs = air.n_regs as usize;
    if n_regs < 2 || air.n_regs > MAX_REGS || air.n_instr < 1 || air.n_instr > MAX_INSTR {
        return Err(df(Error::ProgramHeader, "program-header", format!("2 <= n_regs = {} <= 1024 and 1 <= n_instr = {} <= 8192", air.n_regs, air.n_instr), "the program header is out of range").off(pg, "program.n_regs"));
    }
    let mut ck = Ck { n_regs, def: vec![false; n_regs], deg: vec![ZD; n_regs], i: 0, op: 0, pc_abs: air.code_at };
    ck.def[0] = true;
    ck.def[1] = true;
    let code = &b[air.code_at..air.code_end];
    let mut pc = 0usize;
    let mut n_emit = 0u32;
    let mut n_lanes_instr = 0u32;
    let mut n_sum = 0u32;
    let mut helpers = 0u32;
    let mut cdeg = ZD;
    let mut sdeg = ZD;
    let mut emit_degs: Vec<(usize, usize, Deg)> = Vec::new();
    let mut sum_degs: Vec<(usize, usize, Deg)> = Vec::new();
    let mut cu_total: u64 = 0;
    let mut ledger: Vec<[u64; 2]> = vec![[0u64; 2]; air.n_pub as usize];
    let mut contrib: Vec<(usize, u8, u64)> = Vec::new();
    let mut full_deg = ZD;
    for j in 0..n as usize {
        full_deg[j] = 1;
    }
    for idx in 0..air.n_instr as usize {
        ck.i = idx;
        ck.pc_abs = air.code_at + pc;
        if pc >= code.len() {
            return Err(df(Error::Truncated, "program-truncated", format!("the program holds n_instr = {} instructions", air.n_instr), format!("the Program section ends after {idx} instructions but n_instr is {}", air.n_instr)).off(air.code_at + pc, "program").with(|f| {
                f.location.instruction = Some(idx);
                f.rule = Some("rule 3".into());
            }).sug(format!("set n_instr to {idx} or add the missing instructions")));
        }
        let op = code[pc];
        ck.op = op;
        let need = match op {
            OP_ADD | OP_SUB | OP_MUL => 7,
            OP_SQR | OP_SQSUB | OP_LDPUB | OP_LDCH => 5,
            OP_MULC | OP_ADDC | OP_FMA | OP_SEL => 9,
            OP_PACK4 => 11,
            OP_PMA => 15,
            OP_SUM | OP_LINC => 4,
            OP_LDCOL => 6,
            OP_LDCOLS | OP_SELSUM => 8,
            OP_LDCHS | OP_LDK | OP_MULP | OP_ROWSEL => 7,
            OP_EMIT | OP_EMITSUM => 3,
            OP_SELPROD => 5,
            OP_DOTS => 6,
            OP_POS2 => 16,
            OP_LOGUP => 13,
            OP_LANES if air.flags & FLAG_LANES as u32 != 0 => 4,
            _ => {
                return Err(ck.err(Error::Opcode, "opcode", format!("instruction {idx} has a known opcode"), format!("instruction {idx} has opcode 0x{op:02x}, which is not defined")).with(|f| f.location.field = Some(format!("program.instruction[{idx}].opcode"))));
            }
        };
        let trunc = |ck: &Ck, len: usize| ck.err(Error::Truncated, "operands-truncated", format!("the operands of instruction {idx} ({}) fit inside the Program section", opcode_name(op)), format!("instruction {idx} ({}) needs {len} bytes but the Program section ends {} bytes after its opcode", opcode_name(op), code.len() - pc)).with(|f| f.rule = Some("rule 3".into()));
        if pc + need > code.len() {
            return Err(trunc(&ck, need));
        }
        let ins = &code[pc..];
        let d = rd_u16(ins, 1);
        let idx_err = |ck: &Ck, msg: String, cause: String| ck.err(Error::Index, "index", msg, cause);
        let opd_err = |ck: &Ck, msg: String, cause: String| ck.err(Error::Operand, "operand", msg, cause);
        let len: usize;
        match op {
            OP_ADD | OP_SUB | OP_MUL => {
                let a = ck.read(rd_u16(ins, 3))?;
                let c = ck.read(rd_u16(ins, 5))?;
                let deg = if op == OP_MUL { dadd(&a, &c) } else { dmax(&a, &c) };
                ck.write(d, deg)?;
                len = 7;
            }
            OP_SQR | OP_SQSUB => {
                let a = ck.read(rd_u16(ins, 3))?;
                ck.write(d, dscale(&a, 2))?;
                len = 5;
            }
            OP_MULC | OP_ADDC => {
                let a = ck.read(rd_u16(ins, 3))?;
                let k = rd_u32(ins, 5);
                if k >= P_M31 {
                    return Err(opd_err(&ck, format!("the constant k of instruction {idx} is below p"), format!("instruction {idx} ({}) has constant {k}, not a canonical M31 value", opcode_name(op))));
                }
                ck.write(d, a)?;
                len = 9;
            }
            OP_FMA => {
                let a = ck.read(rd_u16(ins, 3))?;
                let c = ck.read(rd_u16(ins, 5))?;
                let e = ck.read(rd_u16(ins, 7))?;
                ck.write(d, dmax(&dadd(&a, &c), &e))?;
                len = 9;
            }
            OP_PACK4 => {
                let mut m = ZD;
                for k in 0..4 {
                    m = dmax(&m, &ck.read(rd_u16(ins, 3 + 2 * k))?);
                }
                ck.write(d, m)?;
                len = 11;
            }
            OP_PMA => {
                let acc = ck.read(rd_u16(ins, 3))?;
                let sdg = ck.read(rd_u16(ins, 5))?;
                let mut m = ZD;
                for k in 0..4 {
                    m = dmax(&m, &ck.read(rd_u16(ins, 7 + 2 * k))?);
                }
                ck.write(d, dmax(&acc, &dadd(&sdg, &m)))?;
                len = 15;
            }
            OP_SUM => {
                let m = ins[3] as usize;
                if m < 1 {
                    return Err(opd_err(&ck, format!("SUM at instruction {idx} has at least one term"), format!("instruction {idx} (SUM) has no terms")));
                }
                len = 4 + 2 * m;
                if pc + len > code.len() {
                    return Err(trunc(&ck, len));
                }
                let mut dg = ZD;
                for t in 0..m {
                    dg = dmax(&dg, &ck.read(rd_u16(ins, 4 + 2 * t))?);
                }
                ck.write(d, dg)?;
            }
            OP_LINC => {
                let m = ins[3] as usize;
                if m < 1 {
                    return Err(opd_err(&ck, format!("LINC at instruction {idx} has at least one term"), format!("instruction {idx} (LINC) has no terms")));
                }
                len = 4 + LINC_TERM_BYTES * m;
                if pc + len > code.len() {
                    return Err(trunc(&ck, len));
                }
                let mut dg = ZD;
                for t in 0..m {
                    let at = 4 + LINC_TERM_BYTES * t;
                    dg = dmax(&dg, &ck.read(rd_u16(ins, at))?);
                    check_sref(air, &ck, rd_u32(ins, at + 2), t)?;
                }
                ck.write(d, dg)?;
            }
            OP_LANES => {
                n_lanes_instr += 1;
                let m = ins[3] as usize;
                if m < 1 {
                    return Err(opd_err(&ck, format!("LANES at instruction {idx} has at least one term"), format!("instruction {idx} (LANES) has no terms")));
                }
                len = 4 + LANES_TERM_BYTES * m;
                if pc + len > code.len() {
                    return Err(trunc(&ck, len));
                }
                let mut dg = ZD;
                let mut bound: u128 = 0;
                for t in 0..m {
                    let at = 4 + LANES_TERM_BYTES * t;
                    dg = dmax(&dg, &ck.read(rd_u16(ins, at))?);
                    let sr = rd_u32(ins, at + 2);
                    check_sref(air, &ck, sr, t)?;
                    let smax: u128 = if sr < P_M31 {
                        sr as u128
                    } else if air.bytes[air.pub_types + (sr - PUB_REF) as usize] == PUB_BIT {
                        1
                    } else {
                        (P_M31 - 1) as u128
                    };
                    bound += smax * (P_M31 - 1) as u128;
                    let gate = ins[at + 6];
                    let gp = rd_u16(ins, at + 7) as u32;
                    if gate == 0 {
                        if gp != 0 {
                            return Err(opd_err(&ck, format!("term {t} of LANES at instruction {idx} has gate_pub 0 when its gate is 0"), format!("instruction {idx} (LANES) term {t} has gate 0 and gate_pub {gp}")));
                        }
                    } else if gate <= 2 {
                        check_bit_pub(air, &ck, gp)?;
                    } else {
                        return Err(opd_err(&ck, format!("term {t} of LANES at instruction {idx} has gate 0, 1 or 2"), format!("instruction {idx} (LANES) term {t} has gate {gate}")));
                    }
                }
                if bound > u64::MAX as u128 {
                    return Err(opd_err(&ck, format!("LANES at instruction {idx} satisfies the 64-bit accumulator bound sum (p-1)*max(sr) <= u64::MAX"), format!("instruction {idx} (LANES) worst-case accumulator {bound} exceeds u64::MAX")));
                }
                ck.write(d, dg)?;
            }
            OP_LDCOL => {
                let col = rd_u16(ins, 3) as u32;
                let o = ins[5] as u32;
                if col >= air.n_cols || o >= air.n_open {
                    return Err(idx_err(&ck, format!("instruction {idx} (LDCOL) reads a column below n_cols = {} at an opening below n_open = {}", air.n_cols, air.n_open), format!("instruction {idx} (LDCOL) reads column {col} at opening {o}; the circuit has {} columns and {} openings", air.n_cols, air.n_open)));
                }
                if (air.masked && col + 1 > air.n_cols - 3) || (air.declared() && col + 1 > air.mask_col) {
                    return Err(ck.err(Error::Masking, "masking-reserved-col", format!("instruction {idx} (LDCOL) does not read a reserved masking column"), format!("instruction {idx} (LDCOL) reads reserved masking column {col} (n_cols = {})", air.n_cols)));
                }
                ck.write(d, opening_degree(open_kind[o as usize], n as usize))?;
                len = 6;
            }
            OP_LDCOLS => {
                let col = rd_u16(ins, 3) as u32;
                let m = rd_u16(ins, 5) as u32;
                let o = ins[7] as u32;
                if m < 1 {
                    return Err(opd_err(&ck, format!("LDCOLS at instruction {idx} loads at least one column"), format!("instruction {idx} (LDCOLS) loads 0 columns")));
                }
                if col + m > air.n_cols || o >= air.n_open {
                    return Err(idx_err(&ck, format!("instruction {idx} (LDCOLS) reads columns below n_cols = {} at an opening below n_open = {}", air.n_cols, air.n_open), format!("instruction {idx} (LDCOLS) reads columns {col}..{} at opening {o}; the circuit has {} columns and {} openings", col + m, air.n_cols, air.n_open)));
                }
                if (air.masked && col + m > air.n_cols - 3) || (air.declared() && col + m > air.mask_col) {
                    return Err(ck.err(Error::Masking, "masking-reserved-col", format!("instruction {idx} (LDCOLS) does not read a reserved masking column"), format!("instruction {idx} (LDCOLS) reads columns {col}..{}, which enter a reserved masking column (n_cols = {})", col + m, air.n_cols)));
                }
                ck.write_block(d, m as usize, opening_degree(open_kind[o as usize], n as usize))?;
                len = 8;
            }
            OP_LDPUB => {
                let p = rd_u16(ins, 3) as u32;
                if p >= air.n_pub {
                    return Err(idx_err(&ck, format!("instruction {idx} (LDPUB) reads a public input below n_pub = {}", air.n_pub), format!("instruction {idx} (LDPUB) reads public input {p}; the circuit declares {} public inputs", air.n_pub)).with(|f| f.location.public_input = Some(p as usize)));
                }
                ck.write(d, ZD)?;
                len = 5;
            }
            OP_LDCH => {
                let i = rd_u16(ins, 3) as u32;
                if i >= air.n_ch {
                    return Err(idx_err(&ck, format!("instruction {idx} (LDCH) reads a challenge below n_ch = {}", air.n_ch), format!("instruction {idx} (LDCH) reads challenge {i}; the transcript has {} challenges (pre_c2 + post_c2 + zk)", air.n_ch)));
                }
                ck.write(d, ZD)?;
                len = 5;
            }
            OP_LDCHS => {
                let i = rd_u16(ins, 3) as u32;
                let m = rd_u16(ins, 5) as u32;
                if m < 1 {
                    return Err(opd_err(&ck, format!("LDCHS at instruction {idx} loads at least one challenge"), format!("instruction {idx} (LDCHS) loads 0 challenges")));
                }
                if i + m > air.n_ch {
                    return Err(idx_err(&ck, format!("instruction {idx} (LDCHS) reads challenges below n_ch = {}", air.n_ch), format!("instruction {idx} (LDCHS) reads challenges {i}..{}; the transcript has {} challenges", i + m, air.n_ch)));
                }
                ck.write_block(d, m as usize, ZD)?;
                len = 7;
            }
            OP_LDK => {
                let k = rd_u32(ins, 3);
                if k >= P_M31 {
                    return Err(opd_err(&ck, format!("the constant of instruction {idx} (LDK) is below p"), format!("instruction {idx} (LDK) loads {k}, not a canonical M31 value")));
                }
                ck.write(d, ZD)?;
                len = 7;
            }
            OP_MULP => {
                let a = ck.read(rd_u16(ins, 3))?;
                check_sref(air, &ck, PUB_REF + rd_u16(ins, 5) as u32, 0)?;
                ck.write(d, a)?;
                len = 7;
            }
            OP_SEL => {
                check_bit_pub(air, &ck, rd_u16(ins, 3) as u32)?;
                let a = ck.read(rd_u16(ins, 5))?;
                let c = ck.read(rd_u16(ins, 7))?;
                ck.write(d, dmax(&a, &c))?;
                len = 9;
            }
            OP_EMIT | OP_EMITSUM => {
                let a = ck.read(d)?;
                if op == OP_EMIT {
                    cdeg = dmax(&cdeg, &a);
                    emit_degs.push((n_emit as usize, idx, a));
                    n_emit += 1;
                } else {
                    sdeg = dmax(&sdeg, &a);
                    sum_degs.push((n_sum as usize, idx, a));
                    n_sum += 1;
                }
                len = 3;
            }
            OP_SELPROD => {
                let first = ins[3] as u32;
                let l = ins[4] as u32;
                if l < 1 || l > MAX_SEL_BITS || first + l > n {
                    return Err(opd_err(&ck, format!("SELPROD at instruction {idx} has 1 <= len <= 10 and first + len <= n = {n}"), format!("instruction {idx} (SELPROD) has first {first}, len {l}")));
                }
                let mut dg = ZD;
                for j in first..first + l {
                    dg[j as usize] = 1;
                }
                ck.write_block(d, 1usize << l, dg)?;
                len = 5;
            }
            OP_ROWSEL => {
                let r = rd_u32(ins, 3);
                if r as u64 >= (1u64 << n) {
                    return Err(idx_err(&ck, format!("instruction {idx} (ROWSEL) selects a row below 2^n = {}", 1u64 << n), format!("instruction {idx} (ROWSEL) selects row {r}; the trace has {} rows", 1u64 << n)));
                }
                ck.write(d, full_deg)?;
                len = 7;
            }
            OP_SELSUM => {
                let set = ins[3] as u32;
                if set >= air.n_sets {
                    return Err(idx_err(&ck, format!("instruction {idx} (SELSUM) names a row set below n_sets = {}", air.n_sets), format!("instruction {idx} (SELSUM) names row set {set}; the description has {} row sets", air.n_sets)));
                }
                let at = air.set_at[set as usize];
                let nl = b[at] as u32;
                let hd = ck.read_block(rd_u16(ins, 4), 1usize << (n - nl))?;
                let ld = ck.read_block(rd_u16(ins, 6), 1usize << nl)?;
                ck.write(d, dadd(&hd, &ld))?;
                len = 8;
            }
            OP_DOTS => {
                let m = ins[3] as usize;
                let k = ins[4] as u32;
                let flags = ins[5];
                if m < 1 || k < 1 || k > MAX_DOT_K || flags > 1 {
                    return Err(opd_err(&ck, format!("DOTS at instruction {idx} has m >= 1, 1 <= k <= 16, flags 0 or 1"), format!("instruction {idx} (DOTS) has m {m}, k {k}, flags {flags}")));
                }
                len = 6 + DOTS_TERM_BYTES * m;
                if pc + len > code.len() {
                    return Err(trunc(&ck, len));
                }
                let outs = k as usize + flags as usize;
                ck.check_out(d, outs)?;
                let mut dg = ZD;
                for t in 0..m {
                    let at = 6 + DOTS_TERM_BYTES * t;
                    let src = rd_u16(ins, at);
                    dg = dmax(&dg, &ck.read(src)?);
                    if overlaps(d, outs, src, 1) {
                        return Err(ck.alias(d, outs, src, 1));
                    }
                    check_bref(air, &ck, rd_u32(ins, at + 2), k, t)?;
                    let gate = ins[at + 6];
                    let gp = rd_u16(ins, at + 7) as u32;
                    if gate == 0 {
                        if gp != 0 {
                            return Err(opd_err(&ck, format!("term {t} of DOTS at instruction {idx} has gate_pub 0 when its gate is 0"), format!("instruction {idx} (DOTS) term {t} has gate 0 and gate_pub {gp}")));
                        }
                    } else if gate <= 2 {
                        check_bit_pub(air, &ck, gp)?;
                    } else {
                        return Err(opd_err(&ck, format!("term {t} of DOTS at instruction {idx} has gate 0, 1 or 2"), format!("instruction {idx} (DOTS) term {t} has gate {gate}")));
                    }
                }
                ck.write_block(d, outs, dg)?;
            }
            OP_POS2 => {
                if !air.poseidon_present {
                    let mut x = ck.err(Error::NoPoseidon, "pos2-without-poseidon", format!("instruction {idx} (POS2) appears only with a Poseidon2 section"), format!("instruction {idx} is POS2 but the description has no Poseidon2 section")).sug("add the Poseidon2 parameters (present = 1) or remove the POS2 instruction");
                    x.f.rule = Some("rule 9".into());
                    return Err(x);
                }
                let regs_in = [(rd_u16(ins, 3), 24usize), (rd_u16(ins, 5), 24), (rd_u16(ins, 7), 24), (rd_u16(ins, 9), 3), (rd_u16(ins, 11), 1), (rd_u16(ins, 13), 16)];
                let rate = ins[15] as usize;
                if rate > 24 {
                    return Err(opd_err(&ck, format!("POS2 at instruction {idx} has rate <= 24"), format!("instruction {idx} (POS2) has rate {rate}")));
                }
                ck.check_out(d, 7)?;
                for (x, k) in regs_in {
                    ck.read_block(x, k)?;
                    if overlaps(d, 7, x, k) {
                        return Err(ck.alias(d, 7, x, k));
                    }
                }
                let zall = ck.read_block(regs_in[0].0, 24)?;
                let sall = ck.read_block(regs_in[1].0, 24)?;
                let xr = if rate == 0 { ZD } else { ck.read_block(regs_in[2].0, rate)? };
                let z0 = ck.deg[regs_in[0].0 as usize];
                let blk = ck.deg[regs_in[4].0 as usize];
                let ub = regs_in[3].0 as usize;
                let lb = regs_in[5].0 as usize;
                let od = pos2_degree(&zall, &z0, &xr, &sall, &ck.deg[ub..ub + 3].to_vec(), &blk, &ck.deg[lb..lb + 16].to_vec());
                for g in 0..7 {
                    ck.write(d + g as u16, od[g])?;
                }
                len = 16;
            }
            OP_LOGUP => {
                let tbl = ins[3] as u32;
                let k = ins[4] as usize;
                if tbl >= air.n_tables {
                    return Err(idx_err(&ck, format!("instruction {idx} (LOGUP) names a table below n_tables = {}", air.n_tables), format!("instruction {idx} (LOGUP) names table {tbl}; the description has {} tables", air.n_tables)));
                }
                if k < 1 || k as u32 > MAX_LOGUP_K {
                    return Err(opd_err(&ck, format!("LOGUP at instruction {idx} has 1 <= k <= 4"), format!("instruction {idx} (LOGUP) has k {k}")));
                }
                helpers += 2 * k as u32;
                len = 13 + 6 * k;
                if pc + len > code.len() {
                    return Err(trunc(&ck, len));
                }
                let tv = tables[tbl as usize];
                ck.check_out(d, k)?;
                let z = rd_u16(ins, 5);
                let hi = rd_u16(ins, 7);
                let lo = rd_u16(ins, 9);
                let act = rd_u16(ins, 11);
                let nh = 1usize << (n - tv.nl);
                let nlo = 1usize << tv.nl;
                for (x, m) in [(z, tv.n_lanes as usize), (hi, nh), (lo, nlo), (act, 1)] {
                    ck.read_block(x, m)?;
                    if overlaps(d, k, x, m) {
                        return Err(ck.alias(d, k, x, m));
                    }
                }
                let zd = ck.read_block(z, tv.n_lanes as usize)?;
                let rho = dadd(&ck.read_block(hi, nh)?, &ck.read_block(lo, nlo)?);
                let actd = ck.read(act)?;
                let mut hmax = ZD;
                for j in 0..k {
                    let at = 13 + 6 * j;
                    for q in 0..3 {
                        let r = rd_u16(ins, at + 2 * q);
                        let dg = ck.read(r)?;
                        if overlaps(d, k, r, 1) {
                            return Err(ck.alias(d, k, r, 1));
                        }
                        if q == 2 {
                            hmax = dmax(&hmax, &dg);
                        }
                    }
                }
                let mut chd = ZD;
                for j in 0..k {
                    let at = 13 + 6 * j;
                    chd = dmax(&chd, &ck.read(rd_u16(ins, at))?);
                    chd = dmax(&chd, &ck.read(rd_u16(ins, at + 2))?);
                }
                let lam_pow = dscale(&chd, MAX_WINDOW_LEN as u8);
                let v = dadd(&rho, &dmax(&dadd(&lam_pow, &zd), &ZD));
                let delta = dmax(&v, &chd);
                let np = tv.n_p as u8;
                let nc = tv.n_c as u8;
                let dp = dscale(&delta, np);
                let dc = dscale(&delta, nc);
                let npd = dadd(&rho, &dscale(&delta, np - 1));
                let ncd = dadd(&rho, &dscale(&delta, nc - 1));
                let inner = dmax(&dadd(&dp, &dmax(&dadd(&hmax, &dc), &ncd)), &dadd(&dc, &npd));
                let od = dadd(&actd, &dadd(&dadd(&dp, &dc), &inner));
                ck.write_block(d, k, od)?;
            }
            _ => unreachable!(),
        }
        cu_total += cu::instruction_parts(air, ins, &mut |p, gate, e| {
            ledger[p as usize][if gate == 1 { 0 } else { 1 }] += e;
        });
        contrib.push((idx, op, cu::instruction(air, ins)));
        pc += len;
    }
    if pc != code.len() {
        return Err(df(Error::Length, "program-trailing", format!("the Program section ends after instruction {}", air.n_instr - 1), format!("{} bytes follow the last of the n_instr = {} instructions", code.len() - pc, air.n_instr)).off(air.code_at + pc, "program").with(|f| f.rule = Some("rule 3".into())).sug("set n_instr to the number of encoded instructions, or remove the trailing bytes"));
    }
    if (air.flags & FLAG_LANES as u32 != 0) != (n_lanes_instr > 0) {
        return Err(df(Error::Reserved, "flag-lanes", "FLAG_LANES is set if and only if the program contains a LANES instruction", format!("FLAG_LANES is {} but the program has {n_lanes_instr} LANES instruction(s)", (air.flags & FLAG_LANES as u32) != 0)).off(10, "header.flags"));
    }
    if air.flags & FLAG_RUNS as u32 != 0 && air.n_tables == 0 {
        return Err(df(Error::Reserved, "flag-runs", "FLAG_RUNS requires at least one LogUp table", "FLAG_RUNS is set in header.flags but the description has 0 tables").off(10, "header.flags"));
    }
    if n_emit < 1 || n_emit > MAX_EMIT || n_sum > MAX_SUM_TERMS {
        return Err(df(Error::EmitCount, "emit-count", "the program emits 1 to 1024 constraints and at most 64 sum terms", format!("the program emits {n_emit} constraints and {n_sum} sum terms")).off(pg, "program").val("1..=1024 EMIT, at most 64 EMITSUM", format!("{n_emit} EMIT, {n_sum} EMITSUM")));
    }
    let mut degree = 0u32;
    let mut saturated = false;
    let mut arg = (0usize, false);
    for j in 0..n as usize {
        if cdeg[j] == 255 || sdeg[j] == 255 {
            saturated = true;
        }
        let c = cdeg[j] as u32 + 1;
        let s = sdeg[j] as u32;
        let m = c.max(s) + (air.masked && j < (n - air.alignment().trailing_zeros()) as usize) as u32;
        if m > degree {
            degree = m;
            arg = (j, s > c);
        }
    }
    if degree > air.sumcheck_degree {
        let (j, is_sum) = arg;
        let mut x = df(Error::Degree, "degree-bound", format!("sumcheck_degree is at least the static degree bound {degree}"), format!("sumcheck_degree {} is below the static degree bound {degree} of the constraints", air.sumcheck_degree))
            .off(pr + 7, "protocol.sumcheck_degree")
            .val(format!("at least {degree}"), air.sumcheck_degree.to_string())
            .sug(format!("set sumcheck_degree to {degree} (each round then sends {degree} coefficients), or lower the degree of the constraint that reaches it"));
        let mask_extra = (air.masked && j < (n - air.alignment().trailing_zeros()) as usize) as u32;
        let who = if is_sum {
            sum_degs.iter().find(|(_, _, dg)| dg[j] as u32 + mask_extra == degree).map(|&(k, ins, _)| (format!("sum term {k}"), ins, None))
        } else {
            emit_degs.iter().find(|(_, _, dg)| dg[j] as u32 + 1 + mask_extra == degree).map(|&(k, ins, _)| (format!("constraint {k}"), ins, Some(k)))
        };
        if let Some((what, ins, lane)) = who {
            let extra = if is_sum { "" } else { " plus 1 for the eq(zeta, alpha) factor" };
            x = x.with(|f| {
                f.location.instruction = Some(ins);
                f.location.constraint = lane;
                f.details.push(format!("{what} (emitted by instruction {ins}) has degree {} in alpha_{j}{extra}", if is_sum { degree - mask_extra } else { degree - 1 - mask_extra }));
            });
        }
        return Err(x);
    }
    cu_total += cu::gated_worst(&ledger) + cu::epilogue(air);
    if cu_total > CU_LIMIT {
        let mut top = contrib.clone();
        top.sort_by(|a, b| b.2.cmp(&a.2).then(a.0.cmp(&b.0)));
        let mut per_op: Vec<(u8, u64, usize)> = Vec::new();
        for &(_, op, c) in &contrib {
            match per_op.iter_mut().find(|e| e.0 == op) {
                Some(e) => {
                    e.1 += c;
                    e.2 += 1
                }
                None => per_op.push((op, c, 1)),
            }
        }
        per_op.sort_by(|a, b| b.1.cmp(&a.1));
        let list: Vec<String> = per_op.iter().take(3).map(|(op, c, k)| format!("{k} x {} = {} CU", opcode_name(*op), group(*c))).collect();
        let mut x = df(Error::Ceiling, "cu-ceiling", "the static compute-unit ceiling is at most 1,400,000 CU", format!("static compute ceiling {} CU exceeds Solana's 1,400,000 per-transaction limit; the largest contributors are {}", group(cu_total), list.join(", ")))
            .off(pg, "program")
            .val("at most 1,400,000 CU", format!("{} CU", group(cu_total)))
            .sug(format!("remove at least {} CU of instructions, or split the constraints across fewer macro-instructions", group(cu_total - CU_LIMIT)));
        for (i, op, c) in top.iter().take(5) {
            x = x.with(|f| f.details.push(format!("instruction {i} ({}): {} CU", opcode_name(*op), group(*c))));
        }
        return Err(x);
    }
    let mut links = 0u32;
    let mut link_degree = 0u32;
    for (ti, tv) in tables.iter().enumerate() {
        for (ei, e) in solmath_stark_air::air::table_entries(b, tv).into_iter().enumerate() {
            let row = ((e.block as usize) << tv.nl) | e.lo as usize;
            if air.masked && !air.is_active(row as u32) {
                return Err(df(Error::Masking, "masking-table-row", format!("table {ti} entry {ei} row {row} lies in the active set"), format!("masked table {ti} entry {ei} addresses inactive row {row}")).off(air.table_at[ti], &format!("logup_tables[{ti}]")).with(|f| {
                    f.location.table = Some(ti);
                    f.location.entry = Some(ei);
                }));
            }
            if (e.side as u32) < tv.n_p {
                links += 1;
            }
        }
        link_degree = link_degree.max(tv.n_lanes);
    }
    let pc_at = pr + PROTOCOL_COUNTS;
    let declared = [rd_u16(b, pc_at) as u32, rd_u16(b, pc_at + 2) as u32, rd_u16(b, pc_at + 4) as u32, b[pc_at + 6] as u32];
    let computed = [n_emit, helpers, links, link_degree];
    let names = ["lanes", "helpers", "links", "link_degree"];
    let offs = [0usize, 2, 4, 6];
    for k in 0..4 {
        if declared[k] != computed[k] {
            return Err(df(Error::Counts, "soundness-counts", format!("the declared {} equals the count computed from the description", names[k]), format!("the Protocol section declares {} = {} but the description has {}", names[k], declared[k], computed[k]))
                .off(pc_at + offs[k], &format!("protocol.{}", names[k]))
                .val(computed[k].to_string(), declared[k].to_string())
                .sug(format!("set {} to {}", names[k], computed[k])));
        }
    }
    if saturated {
        return Err(df(Error::DegreeSaturated, "degree-saturated", "static per-coordinate degree stays below 255", "a constraint or sum term reached degree 255 where static u8 degree arithmetic saturates").off(pg, "program"));
    }
    if solmath_stark_air::register::scope_domains(air).is_err() {
        let pr = air.sec_start[SEC_PROTOCOL];
        return Err(df(
            Error::ScopeDomains,
            "scope-domains",
            "seed and opening domains avoid short requests, framed absorption lengths, Merkle node prefixes, and each other",
            format!(
                "transcript domains (seed_len = {}, opening_len = {}) violate S12 domain separation",
                air.seed_len, air.opening_len
            ),
        )
        .off(pr, "protocol.domains")
        .sug("choose distinct seed_domain (1..=160 B) and opening_domain (5..=255 B) that avoid framed lengths and Merkle node tags"));
    }
    Ok(Info { n_emit, n_sum, degree, cu: cu_total })
}

fn check_sref(air: &Air, ck: &Ck, sr: u32, term: usize) -> R<()> {
    if sr < P_M31 {
        return Ok(());
    }
    let i = ck.i;
    if sr < PUB_REF {
        return Err(ck.err(Error::Operand, "operand", format!("scalar reference {term} of instruction {i} is a constant below p or 0x80000000 + public index"), format!("instruction {i} ({}) has scalar reference 0x{sr:08x}, which names neither a constant nor a public input", opcode_name(ck.op))));
    }
    let p = sr - PUB_REF;
    if p >= air.n_pub || air.bytes[air.pub_types + p as usize] == PUB_EXT {
        return Err(ck.err(Error::Index, "index", format!("scalar reference {term} of instruction {i} names a base or bit public input"), format!("instruction {i} ({}) reads public input {p} as a scalar; it {}", opcode_name(ck.op), if p >= air.n_pub { format!("does not exist (n_pub = {})", air.n_pub) } else { "is an extension input".into() })).with(|f| f.location.public_input = Some(p as usize)));
    }
    Ok(())
}

fn check_bref(air: &Air, ck: &Ck, br: u32, k: u32, term: usize) -> R<()> {
    let i = ck.i;
    if br < PUB_REF {
        if br as u64 + k as u64 > air.n_const as u64 {
            return Err(ck.err(Error::Index, "index", format!("the scalar block of term {term} of instruction {i} lies inside the constant pool"), format!("instruction {i} (DOTS) term {term} reads constants {br}..{} but the pool has {}", br as u64 + k as u64, air.n_const)));
        }
        return Ok(());
    }
    let p = br - PUB_REF;
    if p as u64 + k as u64 > air.n_pub as u64 {
        return Err(ck.err(Error::Index, "index", format!("the scalar block of term {term} of instruction {i} lies inside the public inputs"), format!("instruction {i} (DOTS) term {term} reads public inputs {p}..{} but there are {}", p as u64 + k as u64, air.n_pub)));
    }
    for q in 0..k {
        if air.bytes[air.pub_types + (p + q) as usize] == PUB_EXT {
            return Err(ck.err(Error::Index, "index", format!("the scalar block of term {term} of instruction {i} holds only base or bit public inputs"), format!("instruction {i} (DOTS) term {term} reads extension public input {} as a scalar", p + q)).with(|f| f.location.public_input = Some((p + q) as usize)));
        }
    }
    Ok(())
}

fn check_bit_pub(air: &Air, ck: &Ck, p: u32) -> R<()> {
    if p >= air.n_pub || air.bytes[air.pub_types + p as usize] != PUB_BIT {
        let i = ck.i;
        return Err(ck.err(Error::Index, "index", format!("instruction {i} ({}) names a bit-typed public input", opcode_name(ck.op)), format!("instruction {i} ({}) uses public input {p} as a bit; it {}", opcode_name(ck.op), if p >= air.n_pub { format!("does not exist (n_pub = {})", air.n_pub) } else { "is not bit-typed".into() })).with(|f| f.location.public_input = Some(p as usize)));
    }
    Ok(())
}

// ------------------------------------------------------------------------------------------
// Registration (mirror of `register::scope`), then rule 14.

fn scope(air: &Air) -> R<()> {
    let b = air.bytes;
    let n = air.log_rows;
    let pr = air.sec_start[SEC_PROTOCOL];
    if !air.zk || air.n_c1 != 1 || air.mask_col != air.n_base + air.n_c2 {
        return Err(df(Error::ScopeShape, "scope-shape", "zk = 1, n_c1 = 1 and mask_col = n_base + n_c2 (the mask column is the last column)", format!("the description has zk = {}, n_c1 = {}, mask_col = {} (the proved layout needs 1, 1, {})", air.zk as u8, air.n_c1, air.mask_col, air.n_base + air.n_c2)).off(pr + 10, "protocol.zk").sug(format!("enable zero knowledge with one C1 column as the mask: zk = 1, n_c1 = 1, mask_col = {}", air.n_base + air.n_c2)));
    }
    let pc = pr + PROTOCOL_COUNTS;
    let links = rd_u16(b, pc + 4) as u32;
    if rd_u16(b, pc + 2) > 64 {
        return Err(df(Error::ScopeOutputs, "scope-helpers", "at most 64 helper sums", format!("the description declares {} helper sums", rd_u16(b, pc + 2))).off(pc + 2, "protocol.helpers"));
    }
    if air.pre_c2 != 4 || air.theta != 4 || air.zc != 5 || air.post_c2 + air.zk as u32 != n + 3 {
        let mut bad = Vec::new();
        if air.pre_c2 != 4 {
            bad.push(format!("pre_c2 = {} (needs 4)", air.pre_c2));
        }
        if air.theta != 4 {
            bad.push(format!("theta_index = {} (needs 4)", air.theta));
        }
        if air.zc != 5 {
            bad.push(format!("zc = {} (needs 5)", air.zc));
        }
        if air.post_c2 + air.zk as u32 != n + 3 {
            bad.push(format!("post_c2 + zk = {} (needs n + 3 = {})", air.post_c2 + air.zk as u32, n + 3));
        }
        return Err(df(Error::ScopeChallenges, "scope-challenges", "pre_c2 = 4, theta_index = 4, zc = 5 and post_c2 + zk = n + 3", format!("the transcript schedule is not the proved layout: {}", bad.join(", "))).off(pr + 8, "protocol.pre_c2").sug(format!("set pre_c2 = 4, theta_index = 4, zc = 5, post_c2 = {}", n + 2)));
    }
    if air.n_tables > 1 {
        return Err(df(Error::ScopeCopy, "scope-tables", "at most one LogUp table", format!("the description has {} tables", air.n_tables)).off(air.sec_start[SEC_LOGUP], "logup_tables.n_tables"));
    }
    let cp = solmath_stark_air::interface::config_params(air);
    let identity = |o: u32| matches!(cp.points[o as usize], solmath_stark_air::interface::RowOffset::Current);
    const OTHER: u32 = 0;
    const COL: u32 = 1 << 28;
    const CH: u32 = 2 << 28;
    const LOG: u32 = 3 << 28;
    const KIND: u32 = 0xf << 28;
    const VAL: u32 = (1 << 28) - 1;
    let mut prov = vec![OTHER; air.n_regs as usize];
    let code = &b[air.code_at..air.code_end];
    let mut pc_i = 0usize;
    let mut n_logup = 0u32;
    let mut logup_at = 0usize;
    let mut emitted = [false; 2];
    let mut idx = 0usize;
    while pc_i < code.len() {
        let ins = &code[pc_i..];
        let op = ins[0];
        let d = rd_u16(ins, 1) as usize;
        let at_abs = air.code_at + pc_i;
        let here = |x: Box<DFail>| x.off(at_abs, &format!("program.instruction[{idx}] {}", opcode_name(op))).ins(idx, op);
        let (len, outs): (usize, usize) = match op {
            OP_ADD | OP_SUB | OP_MUL => (7, 1),
            OP_SQR | OP_SQSUB | OP_LDPUB => (5, 1),
            OP_MULC | OP_ADDC | OP_FMA | OP_SEL => (9, 1),
            OP_PACK4 => (11, 1),
            OP_PMA => (15, 1),
            OP_SUM => (4 + 2 * ins[3] as usize, 1),
            OP_LINC => (4 + LINC_TERM_BYTES * ins[3] as usize, 1),
            OP_LDK | OP_MULP | OP_ROWSEL => (7, 1),
            OP_SELSUM => (8, 1),
            OP_SELPROD => (5, 1usize << ins[4]),
            OP_DOTS => (6 + DOTS_TERM_BYTES * ins[3] as usize, ins[4] as usize + ins[5] as usize),
            OP_POS2 => (16, 7),
            OP_LANES => (4 + LANES_TERM_BYTES * ins[3] as usize, 1),
            OP_EMIT | OP_EMITSUM => (3, 0),
            OP_LDCOL | OP_LDCOLS | OP_LDCH | OP_LDCHS | OP_LOGUP => (0, 0),
            _ => return Err(df(Error::Opcode, "opcode", "known opcode", "not located")),
        };
        let len = match op {
            OP_LDCOL | OP_LDCOLS => {
                let (col, m, open, l) = if op == OP_LDCOL { (rd_u16(ins, 3) as u32, 1usize, ins[5] as u32, 6usize) } else { (rd_u16(ins, 3) as u32, rd_u16(ins, 5) as usize, ins[7] as u32, 8usize) };
                for i in 0..m {
                    prov[d + i] = if identity(open) { COL | (col + i as u32) } else { OTHER };
                }
                l
            }
            OP_LDCH | OP_LDCHS => {
                let (i0, m, l) = if op == OP_LDCH { (rd_u16(ins, 3) as u32, 1usize, 5usize) } else { (rd_u16(ins, 3) as u32, rd_u16(ins, 5) as usize, 7usize) };
                for i in 0..m {
                    prov[d + i] = CH | (i0 + i as u32);
                }
                l
            }
            OP_LOGUP => {
                n_logup += 1;
                let k = ins[4] as usize;
                if n_logup > 1 {
                    return Err(here(df(Error::ScopeCopy, "scope-one-logup", "the program has one LOGUP instruction", format!("instruction {idx} is a second LOGUP (the first is instruction {logup_at})"))));
                }
                logup_at = idx;
                if k != 2 {
                    return Err(here(df(Error::ScopeCopy, "scope-logup-k", "the LOGUP instruction has k = 2 (two copy trials)", format!("instruction {idx} (LOGUP) has k = {k}"))));
                }
                let tv = solmath_stark_air::air::table_view(b, air.table_at[ins[3] as usize]).map_err(|e| df(e, "table", "table", "not located"))?;
                let z = rd_u16(ins, 5) as usize;
                for i in 0..tv.n_lanes as usize {
                    let p = prov[z + i];
                    if p & KIND != COL || p & VAL >= air.n_base {
                        return Err(here(df(Error::ScopeCopy, "scope-window-provenance", "every window register of LOGUP was last written by LDCOL/LDCOLS of a base column at an identity opening", format!("window register {} (lane {i}) of instruction {idx} (LOGUP) does not hold a base column at an identity opening", z + i)).with(|f| f.location.register = Some(z + i))));
                    }
                }
                for j in 0..k {
                    let at = 13 + 6 * j;
                    let (rl, rc) = (rd_u16(ins, at) as usize, rd_u16(ins, at + 2) as usize);
                    if prov[rl] != CH | (2 * j as u32) || prov[rc] != CH | (2 * j as u32 + 1) {
                        return Err(here(df(Error::ScopeChallenges, "scope-logup-challenges", format!("repetition {j} of LOGUP reads lambda and chi from challenges {} and {}", 2 * j, 2 * j + 1), format!("repetition {j} of instruction {idx} (LOGUP) reads registers {rl} and {rc}, which were not last loaded from challenges {} and {}", 2 * j, 2 * j + 1))));
                    }
                    let rh = rd_u16(ins, at + 4) as usize;
                    let h = prov[rh];
                    let hc = h & VAL;
                    if h & KIND != COL || hc < air.n_base || hc >= air.n_base + air.n_c2 {
                        return Err(here(df(Error::ScopeCopy, "scope-helper-provenance", format!("the helper register of repetition {j} holds a C2 (helper) column at an identity opening"), format!("register {rh}, the helper of repetition {j} of instruction {idx} (LOGUP), does not hold a C2 column at an identity opening")).with(|f| f.location.register = Some(rh))));
                    }
                }
                for j in 0..k {
                    prov[d + j] = LOG | j as u32;
                }
                13 + 6 * k
            }
            OP_EMIT => {
                let p = prov[d];
                if p & KIND == LOG {
                    emitted[(p & VAL) as usize] = true;
                }
                len
            }
            _ => {
                for i in 0..outs {
                    prov[d + i] = OTHER;
                }
                len
            }
        };
        pc_i += len;
        idx += 1;
    }
    if air.n_tables == 1 && (n_logup != 1 || !emitted[0] || !emitted[1]) {
        let cause = if n_logup != 1 { "the description has a table but no LOGUP instruction".to_string() } else { format!("output {} of instruction {logup_at} (LOGUP) is not EMITted while it holds the LOGUP value", if !emitted[0] { 0 } else { 1 }) };
        return Err(df(Error::ScopeCopy, "scope-logup-emitted", "with a table, one LOGUP whose two outputs are both emitted", cause).with(|f| if n_logup == 1 { f.location.instruction = Some(logup_at) }));
    }
    if air.n_tables == 1 {
        let tv = solmath_stark_air::air::table_view(b, air.table_at[0]).map_err(|e| df(e, "table", "table", "not located"))?;
        let mut e: Vec<(u32, bool, u8, u16, usize)> = solmath_stark_air::air::table_entries(b, &tv)
            .into_iter()
            .enumerate()
            .map(|(i, x)| (x.tag_delta, (x.side as u32) < tv.n_p, x.cond, x.cond_pub, i))
            .collect();
        e.sort_unstable_by(|x, y| (x.0, x.1, x.2, x.3).cmp(&(y.0, y.1, y.2, y.3)));
        let ent = |i: usize| if tv.runs { air.table_at[0] } else { tv.entries_at + ENTRY_BYTES * i };
        if e.len() % 2 != 0 {
            return Err(df(Error::ScopeCopy, "scope-pairs", "the table entries pair up (one producer and one consumer per tag_delta)", format!("the table has an odd number of entries ({})", e.len())).with(|f| f.location.table = Some(0)));
        }
        let mut i = 0;
        while i < e.len() {
            let (c, p) = (e[i], e[i + 1]);
            if c.0 != p.0 || c.1 || !p.1 || (i + 2 < e.len() && e[i + 2].0 == p.0) {
                let culprit = if c.0 != p.0 || c.1 { c } else { p };
                return Err(df(Error::ScopeCopy, "scope-pairs", "every tag_delta occurs on exactly one producer entry and one consumer entry", format!("tag_delta {} (entry {}) does not have exactly one producer and one consumer", culprit.0, culprit.4)).off(ent(culprit.4), &format!("logup_tables[0].entry[{}]", culprit.4)).with(|f| {
                    f.location.table = Some(0);
                    f.location.entry = Some(culprit.4);
                }));
            }
            if c.2 != p.2 || c.3 != p.3 {
                return Err(df(Error::ScopeConditions, "scope-conditions", "the two entries of a copy pair carry the same cond and cond_pub", format!("entries {} and {} (tag_delta {}) carry conditions ({}, {}) and ({}, {})", c.4, p.4, c.0, c.2, c.3, p.2, p.3)).off(ent(p.4), &format!("logup_tables[0].entry[{}]", p.4)).with(|f| {
                    f.location.table = Some(0);
                    f.location.entry = Some(p.4);
                }).sug(format!("give entries {} and {} the same condition", c.4, p.4)));
            }
            i += 2;
        }
    }
    if links >= 0x7fff_ffff {
        return Err(df(Error::ScopeCopy, "scope-links", "links < p", "links is too large"));
    }
    Ok(())
}

fn scope_lanes(air: &Air) -> R<()> {
    match solmath_stark_air::register::scope_lanes(air) {
        Ok(()) => Ok(()),
        Err(Error::ScopeLanes) => Err(df(
            Error::ScopeLanes,
            "scope-lanes",
            "every emitted lane depends only on base columns, public inputs, constants and row selectors, and the two LOGUP outputs are the last two EMITs",
            "an emitted constraint lane depends on a challenge or non-base column, or the two LOGUP outputs are not the final two EMIT instructions",
        )
        .off(air.code_at, "program")),
        Err(Error::ScopeSums) => Err(df(
            Error::ScopeSums,
            "scope-sums",
            "without a copy table there are no EMITSUM instructions; with a table the final seven instructions are the LogUp helper tail",
            if air.n_tables == 0 {
                "the program has EMITSUM instructions without a LogUp table"
            } else {
                "the program does not end with the exact seven-instruction LogUp helper tail (LDCH mu; SQR; SUB; FMA; FMA; MUL; EMITSUM) or mutates act/h1/h2 after LOGUP"
            },
        )
        .off(air.code_at, "program")),
        Err(Error::ScopeHelperAlias) => Err(df(
            Error::ScopeHelperAlias,
            "scope-helper-alias",
            "the two LOGUP helper operands h1 and h2 are loaded at an identity opening from two distinct helper columns",
            "the two LOGUP helper operands h1 and h2 alias the same helper column or were not loaded at an identity opening from distinct C2 helper columns",
        )
        .off(air.code_at, "program")),
        Err(Error::ScopeSelectors) => Err(df(
            Error::ScopeSelectors,
            "scope-selectors",
            "LOGUP reads the table's SELPROD hi/lo blocks and an activity selector (register 1 or a SELSUM) covering every table entry row",
            "LOGUP's hi, lo, act or window inputs do not satisfy rule S10",
        )
        .off(air.code_at, "program")),
        Err(e) => Err(df(e, "scope-lanes", "registration scope S8-S10", format!("scope_lanes failed with {e:?}")).off(air.code_at, "program")),
    }
}

/// `-log2 upper` rounded down, by the exact integer test `upper <= 2^-e` (shared from `ok128::bits`).
pub use solmath_stark_air::ok128::bits;

fn wf_failing(c: &ok128::ModelConfig) -> Option<&'static str> {
    let s = |a: u128, b: u128| a.saturating_sub(b);
    let conds: [(bool, &'static str); 10] = [
        (c.lanes >= 1, "at least one constraint lane"),
        (c.cols >= 1, "at least one column"),
        (c.q >= 1, "at least one query"),
        (c.base + 2 <= c.cols, "at least two columns besides the base columns (helpers and mask)"),
        (4 <= c.n, "n >= 4"),
        (c.d_o <= c.t0, "dO <= T0"),
        (c.n0 * c.d_o < c.t0 * c.t0, "N0 dO < T0^2"),
        (1 <= c.d2, "d2 >= 1 (log_rows >= 6)"),
        (c.d_o <= s(c.n0, 2), "dO <= N0 - 2"),
        (c.t0 * c.t0 <= c.n0 * c.d_o || c.n0 * s(c.t0, c.d_o) / (c.t0 * c.t0 - c.n0 * c.d_o) <= c.l, "the list bound L"),
    ];
    conds.iter().find(|x| !x.0).map(|x| x.1)
}

fn security(air: &Air) -> R<()> {
    if solmath_stark_air::config_ok128(air) {
        return Ok(());
    }
    let p = solmath_stark_air::register::model_params(air);
    let pr = air.sec_start[SEC_PROTOCOL];
    let mut x = df(Error::Security, "config-ok128", "config_ok128: the Lean model's error bound is at most 2^-128", "");
    x = x.off(pr, "protocol (log_blowup, queries, ood_points)");
    let Some(c) = ok128::derive(&p) else {
        x.f.cause = "the model configuration cannot be derived from log_rows and log_blowup".into();
        return Err(x);
    };
    if !ok128::wf(&c) {
        x.f.cause = format!("the configuration violates the model's well-formedness conditions: {}", wf_failing(&c).unwrap_or("a numeric condition of Config.WFc"));
        return Err(x);
    }
    if !ok128::side(&c) {
        x.f.cause = format!("the query count violates the side condition q <= T1 - 1 = {} of the query bound", c.t1.saturating_sub(1));
        return Err(x);
    }
    let have = bits(&c);
    x.f.expected = Some("at least 128 bits".into());
    x.f.actual = Some(format!("{have} bits"));
    // Neighbours, through `config_ok128` on patched descriptions.
    let patch = |off: usize, v: u8| -> bool {
        let mut nb = air.bytes.to_vec();
        nb[off] = v;
        match solmath_stark_air::view(&nb) {
            Ok(a) => solmath_stark_air::config_ok128(&a),
            Err(_) => false,
        }
    };
    let bits_with = |f: &dyn Fn(&mut ok128::Params)| -> u32 {
        let mut q = p;
        f(&mut q);
        ok128::derive(&q).filter(|c| ok128::wf(c) && ok128::side(c)).map(|c| bits(&c)).unwrap_or(0)
    };
    let mut options: Vec<String> = Vec::new();
    let q0 = p.queries;
    if let Some(q) = (q0 + 1..=64).find(|&q| patch(pr + 1, q as u8)) {
        options.push(format!("{q} queries instead of {q0} ({} bits; query_draws must then be at least {q})", bits_with(&|z| z.queries = q)));
    }
    let b0 = p.log_blowup;
    if let Some(bb) = (b0 + 1..=MAX_DOMAIN_LOG.saturating_sub(p.n)).find(|&bb| patch(pr, bb as u8)) {
        options.push(format!("log_blowup {bb} instead of {b0} ({} bits)", bits_with(&|z| z.log_blowup = bb)));
    }
    let o0 = p.ood_points;
    if let Some(o) = (1..=4u32).filter(|&o| o != o0).find(|&o| patch(pr + 5, o as u8)) {
        options.push(format!("ood_points {o} instead of {o0} ({} bits)", bits_with(&|z| z.ood_points = o)));
    }
    x.f.cause = match options.first() {
        Some(o) => format!("the configuration reaches {have} bits; the smallest change that clears 128 is {o}"),
        None => format!("the configuration reaches {have} bits and no single change of queries, log_blowup or ood_points clears 128"),
    };
    for o in options {
        x = x.sug(o);
    }
    Err(x)
}
