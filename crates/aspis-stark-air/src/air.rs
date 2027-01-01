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
    /// Registration rule S1: zero knowledge on, one C1 column, mask column last.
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
}

#[derive(Clone, Copy, Debug)]
pub struct Air<'a> {
    pub bytes: &'a [u8],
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

/// Offsets of the parts of one LogUp table.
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
}

pub fn table_view(b: &[u8], at: usize) -> Result<TableView, Error> {
    if at + 9 > b.len() {
        return Err(Error::Truncated);
    }
    let n_p = rd_u8(b, at) as u32;
    let n_c = rd_u8(b, at + 1) as u32;
    let nl = rd_u8(b, at + 2) as u32;
    let n_lanes = rd_u8(b, at + 3) as u32;
    let tag_base = rd_u32(b, at + 4);
    let n_windows = rd_u8(b, at + 8) as u32;
    let windows_at = at + 9;
    let after_w = windows_at + 3 * n_windows as usize;
    if after_w + 2 > b.len() {
        return Err(Error::Truncated);
    }
    let n_entries = rd_u16(b, after_w) as u32;
    let entries_at = after_w + 2;
    let end = entries_at + ENTRY_BYTES * n_entries as usize;
    if end > b.len() {
        return Err(Error::Truncated);
    }
    Ok(TableView { n_p, n_c, nl, n_lanes, tag_base, n_windows, windows_at, n_entries, entries_at, end })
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
    if rd_u16(b, 8) != VERSION {
        return Err(Error::Version);
    }
    if rd_u16(b, 10) != 0 {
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
