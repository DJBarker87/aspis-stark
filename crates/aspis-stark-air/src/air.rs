//! Light structural view of a description: section offsets and the header
//! fields the interpreter reads. `view` is the verification-time entry; it
//! does not re-run the validation of `validate`.

use crate::format::*;

/// Reasons a description or an evaluation input is rejected.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Error {
    /// Shorter than the fixed prefix, or a section runs past the end.
    Truncated,
    /// Bytes remain after the Program section, or a directory length is wrong.
    Length,
    Magic,
    Version,
    Reserved,
    TotalLen,
    /// A field of the Shape section is out of range or openings are invalid.
    Shape,
    Protocol,
    PublicTypes,
    Constant,
    Poseidon,
    RowSet,
    LogUp,
    /// Program header (`n_regs`, `n_instr`) out of range.
    ProgramHeader,
    Opcode,
    /// A register operand or block is out of range, or writes register 0 or 1.
    Register,
    /// A register is read before it is written.
    Undefined,
    /// The output block of a multi-output instruction overlaps an input.
    Alias,
    /// A column, opening, challenge, public, set, table, row or constant index
    /// is out of range or has the wrong type.
    Index,
    /// An instruction operand other than an index is out of range.
    Operand,
    /// Too few or too many `EMIT`, or too many `EMITSUM`.
    EmitCount,
    /// The declared `sumcheck_degree` is below the static degree bound.
    Degree,
    /// The static CU ceiling exceeds the transaction limit.
    Ceiling,
    /// A declared soundness count (lanes, helpers, links, link degree) differs from the description.
    Counts,
    /// `config_ok128` rejects the verifier parameters (registration rule R8).
    Security,
    /// Registration rule S1: mask slots enabled, one C1 column, mask column last.
    ScopeShape,
    /// Registration rule S2: more than 64 helper sums.
    ScopeOutputs,
    /// Registration rule S3: challenge roles (copy pairs, theta, zerocheck point, mu, eta).
    ScopeChallenges,
    /// Registration rule S4: copy argument shape (one table, one `LOGUP` with k = 2,
    /// paired entries, base-column windows, helper columns, emitted outputs).
    ScopeCopy,
    /// Registration rule S5: the two entries of a pair have different conditions.
    ScopeConditions,
    /// Run-time input of the wrong length or non-canonical.
    Input,
    /// Registration rule S8: an emitted value depends on a challenge or a
    /// non-base column, or the two `LOGUP` outputs are not the last two `EMIT`s.
    ScopeLanes,
    /// Registration rule S9: the sum terms are not the LogUp helper term.
    ScopeSums,
    /// Registration rule S10: `LOGUP`'s `hi`, `lo` or `act` are not the table's
    /// row selectors and an activity covering every entry row.
    ScopeSelectors,
    /// Rule 11 (S11): a constraint or sum-term degree reaches 255, where the
    /// degree arithmetic saturates.
    DegreeSaturated,
    /// Rule 5: an instruction writes register 0 or 1.
    ConstantRegister,
    /// Rule 9: `POS2` without the Poseidon2 section.
    NoPoseidon,
    /// Prefix masking shape, padding, or reserved columns.
    Masking,
}

#[derive(Clone, Copy, Debug)]
pub struct Air<'a> {
    pub bytes: &'a [u8],
    /// Format version, 1 or 2.
    pub version: u32,
    /// Version-2 feature flags (`FLAG_PREFIX`, `FLAG_LANES`, `FLAG_RUNS`).
    pub flags: u32,
    pub masked: bool,
    pub sec_start: [usize; N_SECTIONS],
    pub sec_len: [usize; N_SECTIONS],
    pub log_rows: u32,
    pub n_base: u32,
    /// Extension columns committed in tree C2 (columns `n_base .. n_base + n_c2`).
    pub n_c2: u32,
    /// Extension columns committed in tree C1 after the base lanes (the last columns).
    pub n_c1: u32,
    pub n_cols: u32,
    pub n_open: u32,
    pub sumcheck_degree: u32,
    pub pre_c2: u32,
    pub post_c2: u32,
    pub zk: bool,
    pub mask_col: u32,
    /// Challenges handed to an evaluation: `pre_c2 + post_c2 + zk`.
    pub n_ch: u32,
    pub zc: u32,
    pub theta: u32,
    /// Offset and length of the seed domain and the opening domain.
    pub seed_at: usize,
    pub seed_len: usize,
    pub opening_at: usize,
    pub opening_len: usize,
    pub n_pub: u32,
    /// Number of base and bit inputs (all of them precede the extension inputs).
    pub n_small: u32,
    /// Offset of the public type bytes.
    pub pub_types: usize,
    pub n_const: u32,
    pub const_at: usize,
    pub poseidon_present: bool,
    /// Offset of `rc_initial` when present.
    pub poseidon_at: usize,
    pub n_sets: u32,
    pub set_at: [usize; 16],
    pub n_tables: u32,
    pub table_at: [usize; 4],
    pub n_regs: u32,
    pub n_instr: u32,
    pub code_at: usize,
    pub code_end: usize,
}

impl Air<'_> {
    /// Select opening weights from the frozen description.
    pub fn weights(&self) -> aspis_stark::masking::AirWeights {
        use aspis_stark::masking::AirWeights;
        if self.masked { AirWeights::Prefix } else { AirWeights::Disabled }
    }

    pub fn active_rows(&self) -> usize {
        1usize << (self.log_rows - self.masked as u32)
    }
}

/// Offsets of the parts of one LogUp table.
///
/// Version 1 stores `n_entries` entries of `ENTRY_BYTES` at `entries_at`.
/// Version 2 stores `n_runs` runs at `entries_at`: each a `RUN_BYTES` header
/// followed by its `count` entries of `RUN_ENTRY_BYTES`; `n_entries` is the
/// total over all runs.
#[derive(Clone, Copy, Debug)]
pub struct TableView {
    pub n_p: u32,
    pub n_c: u32,
    pub nl: u32,
    pub n_lanes: u32,
    pub tag_base: u32,
    pub n_windows: u32,
    pub windows_at: usize,
    pub n_entries: u32,
    pub entries_at: usize,
    pub end: usize,
    /// Version-2 (run) encoding.
    pub runs: bool,
    /// Number of runs (version 2; 0 in version 1).
    pub n_runs: u32,
}

/// The table at byte `at` of the description `b` (whose header carries the version).
pub fn table_view(b: &[u8], at: usize) -> Result<TableView, Error> {
    if b.len() < 10 || at + 9 > b.len() {
        return Err(Error::Truncated);
    }
    let runs = rd_u16(b, 8) == VERSION_2 && rd_u16(b, 10) & FLAG_RUNS != 0;
    let n_p = rd_u8(b, at) as u32;
    let n_c = rd_u8(b, at + 1) as u32;
    let nl = rd_u8(b, at + 2) as u32;
    let n_lanes = rd_u8(b, at + 3) as u32;
    let tag_base = rd_u32(b, at + 4);
    let n_windows = rd_u8(b, at + 8) as u32;
    let windows_at = at + 9;
    let after_w = windows_at + 3 * n_windows as usize;
    if runs {
        if after_w + 4 > b.len() {
            return Err(Error::Truncated);
        }
        let n_entries = rd_u16(b, after_w) as u32;
        let n_runs = rd_u16(b, after_w + 2) as u32;
        let entries_at = after_w + 4;
        let end = entries_at + RUN_BYTES * n_runs as usize + RUN_ENTRY_BYTES * n_entries as usize;
        if end > b.len() {
            return Err(Error::Truncated);
        }
        return Ok(TableView { n_p, n_c, nl, n_lanes, tag_base, n_windows, windows_at, n_entries, entries_at, end, runs, n_runs });
    }
    if after_w + 2 > b.len() {
        return Err(Error::Truncated);
    }
    let n_entries = rd_u16(b, after_w) as u32;
    let entries_at = after_w + 2;
    let end = entries_at + ENTRY_BYTES * n_entries as usize;
    if end > b.len() {
        return Err(Error::Truncated);
    }
    Ok(TableView { n_p, n_c, nl, n_lanes, tag_base, n_windows, windows_at, n_entries, entries_at, end, runs, n_runs: 0 })
}

/// One decoded table entry (the declared link set, independent of encoding).
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub struct EntryRec {
    pub side: u8,
    pub block: u16,
    pub lo: u8,
    pub tag_delta: u32,
    pub window: u8,
    pub cond: u8,
    pub cond_pub: u16,
}

/// The entries of a table in encoding order. For version 2 the runs are
/// expanded; a run header whose entries run past the table end stops the
/// expansion (the validator rejects such a table).
pub fn table_entries(b: &[u8], t: &TableView) -> alloc::vec::Vec<EntryRec> {
    let mut out = alloc::vec::Vec::with_capacity(t.n_entries as usize);
    if !t.runs {
        let mut e = 0usize;
        while e < t.n_entries as usize {
            let at = t.entries_at + ENTRY_BYTES * e;
            out.push(EntryRec {
                side: rd_u8(b, at),
                block: rd_u16(b, at + 1),
                lo: rd_u8(b, at + 3),
                tag_delta: rd_u32(b, at + 4),
                window: rd_u8(b, at + 8),
                cond: rd_u8(b, at + 9),
                cond_pub: rd_u16(b, at + 10),
            });
            e += 1;
        }
        return out;
    }
    let mut p = t.entries_at;
    let mut r = 0usize;
    while r < t.n_runs as usize {
        if p + RUN_BYTES > t.end {
            break;
        }
        let side = rd_u8(b, p);
        let lo = rd_u8(b, p + 1);
        let window = rd_u8(b, p + 2);
        let cond = rd_u8(b, p + 3);
        let cond_pub = rd_u16(b, p + 4);
        let count = rd_u16(b, p + 6) as usize;
        p += RUN_BYTES;
        if p + RUN_ENTRY_BYTES * count > t.end {
            break;
        }
        let mut i = 0usize;
        while i < count {
            out.push(EntryRec { side, block: rd_u16(b, p), lo, tag_delta: rd_u32(b, p + 2), window, cond, cond_pub });
            p += RUN_ENTRY_BYTES;
            i += 1;
        }
        r += 1;
    }
    out
}

/// Compile a declared entry list into the version-2 run encoding: the bytes
/// after `n_entries` (that is `n_runs` u16 followed by the runs). Entries are
/// ordered by `(side, lo, window, cond, cond_pub, block)` and every maximal
/// stretch with the same `(side, lo, window, cond, cond_pub)` becomes one run.
/// For a valid entry list this is the only encoding `validate` accepts.
pub fn compile_runs(entries: &[EntryRec]) -> alloc::vec::Vec<u8> {
    let key = |e: &EntryRec| (e.side, e.lo, e.window, e.cond, e.cond_pub, e.block);
    let mut es: alloc::vec::Vec<EntryRec> = entries.to_vec();
    es.sort_unstable_by_key(key);
    let mut out = alloc::vec::Vec::with_capacity(2 + RUN_BYTES * es.len() + RUN_ENTRY_BYTES * es.len());
    out.extend_from_slice(&[0, 0]);
    let mut n_runs = 0u16;
    let mut i = 0usize;
    while i < es.len() {
        let e = es[i];
        let mut j = i;
        while j < es.len() && (es[j].side, es[j].lo, es[j].window, es[j].cond, es[j].cond_pub) == (e.side, e.lo, e.window, e.cond, e.cond_pub) {
            j += 1;
        }
        out.extend_from_slice(&[e.side, e.lo, e.window, e.cond]);
        out.extend_from_slice(&e.cond_pub.to_le_bytes());
        out.extend_from_slice(&((j - i) as u16).to_le_bytes());
        while i < j {
            out.extend_from_slice(&es[i].block.to_le_bytes());
            out.extend_from_slice(&es[i].tag_delta.to_le_bytes());
            i += 1;
        }
        n_runs += 1;
    }
    out[0..2].copy_from_slice(&n_runs.to_le_bytes());
    out
}

/// Byte length of the row set starting at `at`, or an error if it is truncated.
pub fn rowset_len(b: &[u8], at: usize) -> Result<usize, Error> {
    if at + 2 > b.len() {
        return Err(Error::Truncated);
    }
    let n_groups = rd_u8(b, at + 1) as usize;
    let mut p = at + 2;
    let mut g = 0usize;
    while g < n_groups {
        if p + 1 > b.len() {
            return Err(Error::Truncated);
        }
        let n_lo = rd_u8(b, p) as usize;
        p += 1 + n_lo;
        if p + 2 > b.len() {
            return Err(Error::Truncated);
        }
        let n_hi = rd_u16(b, p) as usize;
        p += 2 + 2 * n_hi;
        if p > b.len() {
            return Err(Error::Truncated);
        }
        g += 1;
    }
    Ok(p - at)
}

/// Structural view of a description. Checks only what is needed to locate
/// the sections; `validate` performs the full check at registration.
pub fn view(bytes: &[u8]) -> Result<Air<'_>, Error> {
    let b = bytes;
    if b.len() < PREFIX_BYTES {
        return Err(Error::Truncated);
    }
    let mut m = 0usize;
    while m < 8 {
        if b[m] != MAGIC[m] {
            return Err(Error::Magic);
        }
        m += 1;
    }
    let version = rd_u16(b, 8);
    if version != VERSION_1 && version != VERSION_2 {
        return Err(Error::Version);
    }
    // Version 1 has no flags; version 2 has at least one known flag.
    let flags = rd_u16(b, 10);
    if (version == VERSION_1 && flags != 0) || (version == VERSION_2 && (flags == 0 || flags & !FLAGS_ALL != 0)) {
        return Err(Error::Reserved);
    }
    let total = rd_u32(b, 12) as usize;
    if total != b.len() || total > MAX_TOTAL_LEN {
        return Err(Error::TotalLen);
    }
    let mut sec_start = [0usize; N_SECTIONS];
    let mut sec_len = [0usize; N_SECTIONS];
    let mut at = PREFIX_BYTES;
    let mut s = 0usize;
    while s < N_SECTIONS {
        let len = rd_u32(b, HEADER_BYTES + 4 * s) as usize;
        sec_start[s] = at;
        sec_len[s] = len;
        if len > b.len() || at + len > b.len() {
            return Err(Error::Length);
        }
        at += len;
        s += 1;
    }
    if at != b.len() {
        return Err(Error::Length);
    }

    // Shape.
    let sh = sec_start[SEC_SHAPE];
    if sec_len[SEC_SHAPE] < SHAPE_FIXED {
        return Err(Error::Truncated);
    }
    let log_rows = rd_u8(b, sh) as u32;
    let n_base = rd_u16(b, sh + 1) as u32;
    let n_c2 = rd_u16(b, sh + 3) as u32;
    let n_c1 = rd_u16(b, sh + 5) as u32;
    let n_open = rd_u8(b, sh + 7) as u32;

    // Protocol: fixed part, then two length-prefixed domain strings.
    let pr = sec_start[SEC_PROTOCOL];
    let pl = sec_len[SEC_PROTOCOL];
    if pl < PROTOCOL_FIXED + 2 {
        return Err(Error::Truncated);
    }
    let sumcheck_degree = rd_u8(b, pr + 7) as u32;
    let pre_c2 = rd_u8(b, pr + 8) as u32;
    let post_c2 = rd_u8(b, pr + 9) as u32;
    let zk_byte = rd_u8(b, pr + 10);
    let mask_col = rd_u16(b, pr + 11) as u32;
    let zc = rd_u16(b, pr + 13) as u32;
    let theta = rd_u16(b, pr + 15) as u32;
    let seed_len = rd_u16(b, pr + PROTOCOL_FIXED) as usize;
    if pl < PROTOCOL_FIXED + 2 + seed_len + 2 {
        return Err(Error::Truncated);
    }
    let opening_len = rd_u16(b, pr + PROTOCOL_FIXED + 2 + seed_len) as usize;
    if pl != PROTOCOL_FIXED + 4 + seed_len + opening_len {
        return Err(Error::Length);
    }
    let seed_at = pr + PROTOCOL_FIXED + 2;
    let opening_at = seed_at + seed_len + 2;
    let zk = zk_byte == 1;
    let n_ch = pre_c2 + post_c2 + zk as u32;

    // Public inputs.
    let pu = sec_start[SEC_PUBLIC];
    if sec_len[SEC_PUBLIC] < 2 {
        return Err(Error::Truncated);
    }
    let n_pub = rd_u16(b, pu) as u32;
    if sec_len[SEC_PUBLIC] != 2 + n_pub as usize {
        return Err(Error::Length);
    }
    let pub_types = pu + 2;
    let mut n_small = 0u32;
    while n_small < n_pub && b[pub_types + n_small as usize] != PUB_EXT {
        n_small += 1;
    }

    // Constants.
    let co = sec_start[SEC_CONST];
    if sec_len[SEC_CONST] < 2 {
        return Err(Error::Truncated);
    }
    let n_const = rd_u16(b, co) as u32;
    if sec_len[SEC_CONST] != 2 + 4 * n_const as usize {
        return Err(Error::Length);
    }

    // Poseidon2.
    let po = sec_start[SEC_POSEIDON];
    if sec_len[SEC_POSEIDON] < 1 {
        return Err(Error::Truncated);
    }
    let poseidon_present = b[po] == 1;
    let want = if poseidon_present { 1 + POSEIDON_BODY_BYTES } else { 1 };
    if sec_len[SEC_POSEIDON] != want {
        return Err(Error::Length);
    }

    // Row sets.
    let rs = sec_start[SEC_ROWSETS];
    let rs_end = rs + sec_len[SEC_ROWSETS];
    if sec_len[SEC_ROWSETS] < 1 {
        return Err(Error::Truncated);
    }
    let n_sets = rd_u8(b, rs) as u32;
    if n_sets > MAX_ROWSETS {
        return Err(Error::RowSet);
    }
    let mut set_at = [0usize; 16];
    let mut p = rs + 1;
    let mut i = 0usize;
    while i < n_sets as usize {
        set_at[i] = p;
        p += rowset_len(&b[..rs_end], p)?;
        i += 1;
    }
    if p != rs_end {
        return Err(Error::Length);
    }

    // LogUp tables.
    let lu = sec_start[SEC_LOGUP];
    let lu_end = lu + sec_len[SEC_LOGUP];
    if sec_len[SEC_LOGUP] < 1 {
        return Err(Error::Truncated);
    }
    let n_tables = rd_u8(b, lu) as u32;
    if n_tables > MAX_TABLES {
        return Err(Error::LogUp);
    }
    let mut table_at = [0usize; 4];
    let mut p = lu + 1;
    let mut i = 0usize;
    while i < n_tables as usize {
        table_at[i] = p;
        p = table_view(&b[..lu_end], p)?.end;
        i += 1;
    }
    if p != lu_end {
        return Err(Error::Length);
    }

    // Program.
    let pg = sec_start[SEC_PROGRAM];
    if sec_len[SEC_PROGRAM] < 4 {
        return Err(Error::Truncated);
    }
    let n_regs = rd_u16(b, pg) as u32;
    let n_instr = rd_u16(b, pg + 2) as u32;

    Ok(Air {
        bytes,
        version: version as u32,
        flags: flags as u32,
        masked: flags & FLAG_PREFIX != 0,
        sec_start,
        sec_len,
        log_rows,
        n_base,
        n_c2,
        n_c1,
        n_cols: n_base + n_c2 + n_c1,
        n_open,
        sumcheck_degree,
        pre_c2,
        post_c2,
        zk,
        mask_col,
        n_ch,
        zc,
        theta,
        seed_at,
        seed_len,
        opening_at,
        opening_len,
        n_pub,
        n_small,
        pub_types,
        n_const,
        const_at: co + 2,
        poseidon_present,
        poseidon_at: po + 1,
        n_sets,
        set_at,
        n_tables,
        table_at,
        n_regs,
        n_instr,
        code_at: pg + 4,
        code_end: pg + sec_len[SEC_PROGRAM],
    })
}

/// Byte size of the public-input buffer a description expects.
pub fn public_buffer_len(air: &Air) -> usize {
    4 * air.n_small as usize + 20 * (air.n_pub - air.n_small) as usize
}

/// Byte offset of public input `p` inside the public-input buffer.
#[inline(always)]
pub fn pub_offset(air: &Air, p: u32) -> usize {
    if p < air.n_small {
        4 * p as usize
    } else {
        4 * air.n_small as usize + 20 * (p - air.n_small) as usize
    }
}

/// Length in bytes of the instruction at the start of `ins`, or `None` for an
/// unknown opcode or operands past the end of `ins`.
pub fn instr_len(ins: &[u8]) -> Option<usize> {
    if ins.is_empty() {
        return None;
    }
    let count = |at: usize| if ins.len() > at { Some(ins[at] as usize) } else { None };
    let l = match ins[0] {
        OP_ADD | OP_SUB | OP_MUL => 7,
        OP_SQR | OP_SQSUB | OP_LDPUB | OP_LDCH | OP_SELPROD => 5,
        OP_MULC | OP_ADDC | OP_FMA | OP_SEL => 9,
        OP_PACK4 => 11,
        OP_PMA => 15,
        OP_SUM => 4 + 2 * count(3)?,
        OP_LINC => 4 + LINC_TERM_BYTES * count(3)?,
        OP_LDCOL => 6,
        OP_LDCOLS | OP_SELSUM => 8,
        OP_LDCHS | OP_LDK | OP_MULP | OP_ROWSEL => 7,
        OP_EMIT | OP_EMITSUM => 3,
        OP_DOTS => 6 + DOTS_TERM_BYTES * count(3)?,
        OP_POS2 => 16,
        OP_LOGUP => 13 + 6 * count(4)?,
        OP_LANES => 4 + LANES_TERM_BYTES * count(3)?,
        _ => return None,
    };
    if l > ins.len() {
        return None;
    }
    Some(l)
}
