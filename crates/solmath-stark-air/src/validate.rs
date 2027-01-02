//! Registration-time validation (section 5 of `AIR-FORMAT.md`), the static
//! degree bound (section 6) and the static CU ceiling (section 7).

use crate::air::{table_entries, table_view, view, Air, Error, TableView};
use crate::cu;
use crate::format::*;
use alloc::vec;
use alloc::vec::Vec;

/// What validation learned about a description.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Info {
    pub n_emit: u32,
    pub n_sum: u32,
    /// Static per-coordinate degree bound of the evaluation result.
    pub degree: u32,
    /// Static compute-unit ceiling of one evaluation.
    pub cu_ceiling: u64,
}

/// Byte and program location of a validation failure returned by [`validate_located`].
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Located {
    pub offset: Option<usize>,
    pub section: Option<&'static str>,
    pub instr: Option<u32>,
    pub register: Option<u16>,
}

/// Per-coordinate degree bounds: byte lane `j` of the four words is the bound
/// in `alpha_j` (`j < 32`), packed so that the coordinate-wise maximum and the
/// saturating sum run on whole words.
type Deg = [u64; 4];
const ZERO_DEG: Deg = [0u64; 4];
const HI: u64 = 0x8080_8080_8080_8080;
const P_M31: u32 = 0x7fff_ffff;

const EMPTY_TABLE_VIEW: TableView = TableView {
    n_p: 0,
    n_c: 0,
    nl: 0,
    n_lanes: 0,
    tag_base: 0,
    n_windows: 0,
    windows_at: 0,
    n_entries: 0,
    entries_at: 0,
    end: 0,
    runs: false,
    n_runs: 0,
};

/// Borrow-free snapshot of the parsed header and section offsets of an [`Air`],
/// passed to loop helpers alongside `bytes: &[u8]` so no loop carries a borrow
/// to a struct containing borrows.
#[derive(Clone, Copy)]
struct AirMeta {
    flags: u32,
    log_rows: u32,
    n_base: u32,
    n_c2: u32,
    n_c1: u32,
    n_cols: u32,
    n_open: u32,
    sumcheck_degree: u32,
    post_c2: u32,
    n_ch: u32,
    zk: bool,
    mask_col: u32,
    zc: u32,
    theta: u32,
    masked: bool,
    declared: bool,
    seed_at: usize,
    seed_len: usize,
    opening_at: usize,
    opening_len: usize,
    n_pub: u32,
    n_small: u32,
    pub_types: usize,
    n_const: u32,
    const_at: usize,
    poseidon_present: bool,
    poseidon_at: usize,
    n_sets: u32,
    set_at: [usize; 16],
    n_tables: u32,
    table_at: [usize; 4],
    n_regs: u32,
    n_instr: u32,
    code_at: usize,
    code_end: usize,
    sec_start: [usize; N_SECTIONS],
    sec_shape_len: usize,
    fixed_shape: usize,
}

impl AirMeta {
    fn from_air(air: &Air) -> Self {
        let fixed_shape = SHAPE_FIXED + 5 * air.n_open as usize + air.log_rows as usize / 2;
        AirMeta {
            flags: air.flags,
            log_rows: air.log_rows,
            n_base: air.n_base,
            n_c2: air.n_c2,
            n_c1: air.n_c1,
            n_cols: air.n_cols,
            n_open: air.n_open,
            sumcheck_degree: air.sumcheck_degree,
            post_c2: air.post_c2,
            n_ch: air.n_ch,
            zk: air.zk,
            mask_col: air.mask_col,
            zc: air.zc,
            theta: air.theta,
            masked: air.masked,
            declared: air.declared(),
            seed_at: air.seed_at,
            seed_len: air.seed_len,
            opening_at: air.opening_at,
            opening_len: air.opening_len,
            n_pub: air.n_pub,
            n_small: air.n_small,
            pub_types: air.pub_types,
            n_const: air.n_const,
            const_at: air.const_at,
            poseidon_present: air.poseidon_present,
            poseidon_at: air.poseidon_at,
            n_sets: air.n_sets,
            set_at: air.set_at,
            n_tables: air.n_tables,
            table_at: air.table_at,
            n_regs: air.n_regs,
            n_instr: air.n_instr,
            code_at: air.code_at,
            code_end: air.code_end,
            sec_start: air.sec_start,
            sec_shape_len: air.sec_len[SEC_SHAPE],
            fixed_shape,
        }
    }
}

#[inline(always)]
fn dget(a: &Deg, j: usize) -> u8 {
    (a[j >> 3] >> (8 * (j & 7))) as u8
}

#[inline(always)]
fn dset(a: &mut Deg, j: usize, v: u8) {
    let sh = 8 * (j & 7);
    a[j >> 3] = (a[j >> 3] & !(0xffu64 << sh)) | ((v as u64) << sh);
}

/// Bytewise unsigned maximum of two words.
#[inline(always)]
fn max8(a: u64, b: u64) -> u64 {
    // High bit of each byte of `ge` is set exactly when that byte of `a` is
    // at least that byte of `b` (Hacker's Delight, section 2-18).
    let d = (a | HI) - (b & !HI);
    let ge = ((a & !b) | (!(a ^ b) & d)) & HI;
    let m = (ge >> 7) * 0xff;
    (a & m) | (b & !m)
}

/// Bytewise saturating sum of two words.
#[inline(always)]
fn sadd8(a: u64, b: u64) -> u64 {
    let s = ((a & !HI) + (b & !HI)) ^ ((a ^ b) & HI);
    let carry = ((a & b) | ((a | b) & !s)) & HI;
    s | ((carry >> 7) * 0xff)
}

#[inline(always)]
fn dmax(a: &Deg, b: &Deg) -> Deg {
    [max8(a[0], b[0]), max8(a[1], b[1]), max8(a[2], b[2]), max8(a[3], b[3])]
}

#[inline(always)]
fn dadd(a: &Deg, b: &Deg) -> Deg {
    [sadd8(a[0], b[0]), sadd8(a[1], b[1]), sadd8(a[2], b[2]), sadd8(a[3], b[3])]
}

#[inline(always)]
fn dscale(a: &Deg, k: u8) -> Deg {
    let mut o = ZERO_DEG;
    let mut j = 0usize;
    while j < 32 {
        let p = (dget(a, j) as u16) * (k as u16);
        let v = if p > 255 { 255u8 } else { p as u8 };
        dset(&mut o, j, v);
        j += 1;
    }
    o
}

fn opening_degree(kind: u8, n: usize) -> Deg {
    let mut o = ZERO_DEG;
    let mut j = 0usize;
    while j < n {
        dset(&mut o, j, if kind == OPEN_SUCCESSOR { (j + 1) as u8 } else { 1 });
        j += 1;
    }
    o
}

fn full_degree(n: usize) -> Deg {
    let mut d = ZERO_DEG;
    let mut j = 0usize;
    while j < n {
        dset(&mut d, j, 1);
        j += 1;
    }
    d
}

fn selprod_degree(first: u32, l: u32) -> Deg {
    let mut dg = ZERO_DEG;
    let mut j = first;
    while j < first + l {
        dset(&mut dg, j as usize, 1);
        j += 1;
    }
    dg
}

#[inline(always)]
fn overlaps(d: u16, m: usize, x: u16, k: usize) -> bool {
    let (d, x) = (d as usize, x as usize);
    d < x + k && x < d + m
}

/// Active-row interval alignment (mirrors `Air::alignment` without iterators).
fn active_alignment(b: &[u8], m: &AirMeta) -> u32 {
    let kind = (m.flags as u16) & (FLAG_INTERVAL | FLAG_ACTIVE_RUNS);
    let at = m.sec_start[SEC_SHAPE] + m.fixed_shape;
    let bits = if kind == FLAG_ACTIVE_RUNS {
        let count = (m.sec_shape_len - m.fixed_shape) / 8;
        let mut acc = 0u32;
        let mut i = 0usize;
        while i < count {
            acc |= rd_u32(b, at + 8 * i) | rd_u32(b, at + 8 * i + 4);
            i += 1;
        }
        acc
    } else if kind == FLAG_INTERVAL {
        rd_u32(b, at)
    } else {
        1u32 << (m.log_rows - m.masked as u32)
    };
    bits & bits.wrapping_neg()
}

/// Active-row membership check (mirrors `Air::is_active` without iterators).
fn row_is_active(b: &[u8], m: &AirMeta, row: u32) -> bool {
    let kind = (m.flags as u16) & (FLAG_INTERVAL | FLAG_ACTIVE_RUNS);
    let at = m.sec_start[SEC_SHAPE] + m.fixed_shape;
    if kind == FLAG_ACTIVE_RUNS {
        let count = (m.sec_shape_len - m.fixed_shape) / 8;
        let mut found = false;
        let mut i = 0usize;
        while i < count && !found {
            let a = rd_u32(b, at + 8 * i);
            let e = rd_u32(b, at + 8 * i + 4);
            if a <= row && row < e {
                found = true;
            }
            i += 1;
        }
        found
    } else if kind == FLAG_INTERVAL {
        row < rd_u32(b, at)
    } else {
        row < (1u32 << (m.log_rows - m.masked as u32))
    }
}

// ---------------------------------------------------------------------------
// Row sets (rule 2, section 3.7; Lean `rowSetOk`, `splitOk`, `strictInc`, `lexLt`)
// ---------------------------------------------------------------------------

fn lists_intersect_u8(b: &[u8], a: usize, c: usize) -> bool {
    let la = rd_u8(b, a) as usize;
    let lc = rd_u8(b, c) as usize;
    let (mut i, mut j) = (0usize, 0usize);
    while i < la && j < lc {
        let va = rd_u8(b, a + 1 + i);
        let vc = rd_u8(b, c + 1 + j);
        if va == vc {
            return true;
        }
        if va < vc {
            i += 1;
        } else {
            j += 1;
        }
    }
    false
}

fn lists_intersect_u16(b: &[u8], a: usize, c: usize) -> bool {
    let la = rd_u16(b, a) as usize;
    let lc = rd_u16(b, c) as usize;
    let (mut i, mut j) = (0usize, 0usize);
    while i < la && j < lc {
        let va = rd_u16(b, a + 2 + 2 * i);
        let vc = rd_u16(b, c + 2 + 2 * j);
        if va == vc {
            return true;
        }
        if va < vc {
            i += 1;
        } else {
            j += 1;
        }
    }
    false
}

/// Strictly increasing check for one row-set group's `lo` list.
fn check_rowset_lo(b: &[u8], p: usize, lo_lim: u32) -> Result<usize, Error> {
    let n_lo = rd_u8(b, p) as usize;
    if n_lo < 1 {
        return Err(Error::RowSet);
    }
    let mut ok = true;
    let mut i = 0usize;
    while i < n_lo && ok {
        let v = rd_u8(b, p + 1 + i) as u32;
        if v >= lo_lim || (i > 0 && v <= rd_u8(b, p + i) as u32) {
            ok = false;
        }
        i += 1;
    }
    if !ok {
        return Err(Error::RowSet);
    }
    Ok(p + 1 + n_lo)
}

/// Strictly increasing check for one row-set group's `hi` list.
fn check_rowset_hi(b: &[u8], p: usize, hi_lim: u32) -> Result<usize, Error> {
    let n_hi = rd_u16(b, p) as usize;
    if n_hi < 1 {
        return Err(Error::RowSet);
    }
    let mut ok = true;
    let mut i = 0usize;
    while i < n_hi && ok {
        let v = rd_u16(b, p + 2 + 2 * i) as u32;
        if v >= hi_lim || (i > 0 && v <= rd_u16(b, p + 2 * i) as u32) {
            ok = false;
        }
        i += 1;
    }
    if !ok {
        return Err(Error::RowSet);
    }
    Ok(p + 2 + 2 * n_hi)
}

/// Validate every group's `lo` and `hi` lists and record group byte offsets.
fn check_rowset_groups(
    b: &[u8],
    at: usize,
    n_groups: usize,
    lo_lim: u32,
    hi_lim: u32,
    goff: &mut [usize; 64],
) -> Result<(), Error> {
    let mut p = at + 2;
    let mut g = 0usize;
    while g < n_groups {
        goff[g] = p;
        let p_hi = check_rowset_lo(b, p, lo_lim)?;
        p = check_rowset_hi(b, p_hi, hi_lim)?;
        g += 1;
    }
    Ok(())
}

/// Lexicographic order of two `lo` lists, proper prefix first (Lean `lexLt`).
fn lo_lex_lt(b: &[u8], a: usize, c: usize) -> bool {
    let la = rd_u8(b, a) as usize;
    let lc = rd_u8(b, c) as usize;
    let mut i = 0usize;
    while i < la && i < lc {
        let va = rd_u8(b, a + 1 + i);
        let vc = rd_u8(b, c + 1 + i);
        if va != vc {
            return va < vc;
        }
        i += 1;
    }
    la < lc
}

/// Check that group `lo` lists are strictly lexicographically increasing.
fn check_rowset_order(b: &[u8], goff: &[usize; 64], n_groups: usize) -> Result<(), Error> {
    let mut g = 1usize;
    while g < n_groups {
        if !lo_lex_lt(b, goff[g - 1], goff[g]) {
            return Err(Error::RowSet);
        }
        g += 1;
    }
    Ok(())
}

/// Check disjointness of group `g1` against all later groups `g2 > g1`.
fn check_rowset_disjoint_from(
    b: &[u8],
    goff: &[usize; 64],
    n_groups: usize,
    g1: usize,
) -> Result<(), Error> {
    let a = goff[g1];
    let h1 = a + 1 + rd_u8(b, a) as usize;
    let mut g2 = g1 + 1;
    while g2 < n_groups {
        let c = goff[g2];
        if lists_intersect_u8(b, a, c) {
            let h2 = c + 1 + rd_u8(b, c) as usize;
            if lists_intersect_u16(b, h1, h2) {
                return Err(Error::RowSet);
            }
        }
        g2 += 1;
    }
    Ok(())
}

/// Check pairwise disjointness of all row-set groups (Lean `RowSet.rows.Nodup`).
fn check_rowset_disjoint(b: &[u8], goff: &[usize; 64], n_groups: usize) -> Result<(), Error> {
    let mut g1 = 0usize;
    while g1 < n_groups {
        check_rowset_disjoint_from(b, goff, n_groups, g1)?;
        g1 += 1;
    }
    Ok(())
}

/// Validate one row set at byte offset `at` (Lean `rowSetOk`).
fn check_rowset(b: &[u8], n: u32, at: usize) -> Result<(), Error> {
    let nl = rd_u8(b, at) as u32;
    if nl > n || nl > MAX_SEL_BITS || n - nl > MAX_SEL_BITS {
        return Err(Error::RowSet);
    }
    let n_groups = rd_u8(b, at + 1) as usize;
    if n_groups < 1 || n_groups as u32 > MAX_GROUPS {
        return Err(Error::RowSet);
    }
    let lo_lim = 1u32 << nl;
    let hi_lim = 1u32 << (n - nl);
    let mut goff = [0usize; 64];
    check_rowset_groups(b, at, n_groups, lo_lim, hi_lim, &mut goff)?;
    check_rowset_order(b, &goff, n_groups)?;
    check_rowset_disjoint(b, &goff, n_groups)
}

// ---------------------------------------------------------------------------
// LogUp tables (rule 2, section 3.8; Lean `tableOk`, `windowsOk`, `entryOk`)
// ---------------------------------------------------------------------------

/// Validate window definitions of a LogUp table (Lean `windowsOk`).
fn check_windows(b: &[u8], t: &TableView) -> Result<(), Error> {
    let mut start = [0u32; 64];
    let mut len = [0u32; 64];
    let mut w = 0usize;
    while w < t.n_windows as usize {
        let at = t.windows_at + 3 * w;
        let kind = rd_u8(b, at);
        let a = rd_u8(b, at + 1) as u32;
        let c = rd_u8(b, at + 2) as u32;
        if kind == WINDOW_DIRECT {
            if c < 1 || a + c > t.n_lanes {
                return Err(Error::LogUp);
            }
            start[w] = a;
            len[w] = c;
        } else if kind == WINDOW_CONCAT {
            if a as usize >= w
                || c as usize >= w
                || start[c as usize] != start[a as usize] + len[a as usize]
            {
                return Err(Error::LogUp);
            }
            start[w] = start[a as usize];
            len[w] = len[a as usize] + len[c as usize];
        } else {
            return Err(Error::LogUp);
        }
        if len[w] > MAX_WINDOW_LEN {
            return Err(Error::LogUp);
        }
        w += 1;
    }
    Ok(())
}

/// Field rules of one entry (section 3.8; Lean `entryOk`), shared by both encodings.
#[allow(clippy::too_many_arguments)]
fn check_entry(
    b: &[u8],
    m: &AirMeta,
    t: &TableView,
    side: u32,
    block: u32,
    lo: u32,
    delta: u32,
    win: u32,
    cond: u8,
    cp: u32,
) -> Result<(), Error> {
    let n = m.log_rows;
    if side >= t.n_p + t.n_c || block >= 1u32 << (n - t.nl) || lo >= 1u32 << t.nl {
        return Err(Error::LogUp);
    }
    if delta >= TAG_DELTA_LIMIT || t.tag_base as u64 + delta as u64 >= P_M31 as u64 {
        return Err(Error::LogUp);
    }
    if win >= t.n_windows {
        return Err(Error::LogUp);
    }
    if cond == COND_ALWAYS {
        if cp != 0 {
            return Err(Error::LogUp);
        }
    } else if cond == COND_SET || cond == COND_CLEAR {
        if cp >= m.n_pub || b[m.pub_types + cp as usize] != PUB_BIT {
            return Err(Error::LogUp);
        }
    } else {
        return Err(Error::LogUp);
    }
    Ok(())
}

/// Version-1 entry list validation: entry rules, strict `(side, lo, block)` order,
/// and group-size cap (`MAX_GROUP_ENTRIES`).
fn check_table_entries(b: &[u8], m: &AirMeta, t: &TableView) -> Result<(), Error> {
    let mut prev: u64 = 0;
    let mut group_key: u64 = u64::MAX;
    let mut group_count = 0u32;
    let mut e = 0usize;
    while e < t.n_entries as usize {
        let at = t.entries_at + ENTRY_BYTES * e;
        let side = rd_u8(b, at) as u32;
        let block = rd_u16(b, at + 1) as u32;
        let lo = rd_u8(b, at + 3) as u32;
        check_entry(
            b,
            m,
            t,
            side,
            block,
            lo,
            rd_u32(b, at + 4),
            rd_u8(b, at + 8) as u32,
            rd_u8(b, at + 9),
            rd_u16(b, at + 10) as u32,
        )?;
        let key = ((side as u64) << 40) | ((lo as u64) << 20) | block as u64;
        if e > 0 && key <= prev {
            return Err(Error::LogUp);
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
            return Err(Error::LogUp);
        }
        e += 1;
    }
    Ok(())
}

/// Validate the entries of one version-2 run: entry rules, strict block order,
/// and distinctness within the `(side, lo)` group.
#[allow(clippy::too_many_arguments)]
fn check_run_entries(
    b: &[u8],
    m: &AirMeta,
    t: &TableView,
    side: u32,
    lo: u32,
    win: u32,
    cond: u8,
    cp: u32,
    count: u32,
    p_start: usize,
    seen: &mut [u64; 16],
) -> Result<usize, Error> {
    let mut p = p_start;
    let mut prev_block = 0u32;
    let mut i = 0u32;
    while i < count {
        let block = rd_u16(b, p) as u32;
        check_entry(b, m, t, side, block, lo, rd_u32(b, p + 2), win, cond, cp)?;
        if i > 0 && block <= prev_block {
            return Err(Error::LogUp);
        }
        prev_block = block;
        let (word, bit) = ((block >> 6) as usize, block & 63);
        if (seen[word] >> bit) & 1 == 1 {
            return Err(Error::LogUp);
        }
        seen[word] |= 1u64 << bit;
        p += RUN_ENTRY_BYTES;
        i += 1;
    }
    Ok(p)
}

/// Walk all runs of a version-2 table, returning `(total_entries, end_offset)`.
fn check_runs_loop(b: &[u8], m: &AirMeta, t: &TableView) -> Result<(u32, usize), Error> {
    let mut seen = [0u64; 16];
    let mut prev_key: u64 = 0;
    let mut group_key: u64 = u64::MAX;
    let mut group_count = 0u32;
    let mut total = 0u32;
    let mut p = t.entries_at;
    let mut r = 0usize;
    while r < t.n_runs as usize {
        if p + RUN_BYTES > t.end {
            return Err(Error::LogUp);
        }
        let side = rd_u8(b, p) as u32;
        let lo = rd_u8(b, p + 1) as u32;
        let win = rd_u8(b, p + 2) as u32;
        let cond = rd_u8(b, p + 3);
        let cp = rd_u16(b, p + 4) as u32;
        let count = rd_u16(b, p + 6) as u32;
        p += RUN_BYTES;
        if count < 1 || p + RUN_ENTRY_BYTES * count as usize > t.end {
            return Err(Error::LogUp);
        }
        let key = ((side as u64) << 48)
            | ((lo as u64) << 40)
            | ((win as u64) << 32)
            | ((cond as u64) << 16)
            | cp as u64;
        if r > 0 && key <= prev_key {
            return Err(Error::LogUp);
        }
        prev_key = key;
        let gk = key >> 40;
        if gk != group_key {
            group_key = gk;
            group_count = 0;
            seen = [0u64; 16];
        }
        p = check_run_entries(b, m, t, side, lo, win, cond, cp, count, p, &mut seen)?;
        group_count += count;
        if group_count > MAX_GROUP_ENTRIES {
            return Err(Error::LogUp);
        }
        total += count;
        r += 1;
    }
    Ok((total, p))
}

/// Version-2 run encoding (section 3.8.1): runs strictly increasing in
/// `(side, lo, window, cond, cond_pub)`, each with at least one entry, blocks
/// strictly increasing inside a run and distinct inside a `(side, lo)` group,
/// at most 256 entries per group, and the run counts summing to `n_entries`.
fn check_runs(b: &[u8], m: &AirMeta, t: &TableView) -> Result<(), Error> {
    if t.n_runs < 1 || t.n_runs > t.n_entries {
        return Err(Error::LogUp);
    }
    let (total, p) = check_runs_loop(b, m, t)?;
    if total != t.n_entries || p != t.end {
        return Err(Error::LogUp);
    }
    Ok(())
}

/// Validate one LogUp table (Lean `tableOk`).
fn check_table(b: &[u8], m: &AirMeta, t: &TableView) -> Result<(), Error> {
    let n = m.log_rows;
    if t.n_p < 1 || t.n_p > MAX_SIDES_EACH || t.n_c < 1 || t.n_c > MAX_SIDES_EACH {
        return Err(Error::LogUp);
    }
    if t.nl > n || t.nl > MAX_SEL_BITS || n - t.nl > MAX_SEL_BITS {
        return Err(Error::LogUp);
    }
    if t.n_lanes < 1 || t.n_lanes > MAX_LANES || t.tag_base >= P_M31 {
        return Err(Error::LogUp);
    }
    if t.n_windows < 1 || t.n_windows > MAX_WINDOWS {
        return Err(Error::LogUp);
    }
    check_windows(b, t)?;
    if t.n_entries < 1 || t.n_entries > MAX_ENTRIES {
        return Err(Error::LogUp);
    }
    if t.runs {
        check_runs(b, m, t)
    } else {
        check_table_entries(b, m, t)
    }
}

// ---------------------------------------------------------------------------
// Operand reference helpers (rules 2, 8, 9; Lean `srefOk`, `brefOk`, `gateOk`)
// ---------------------------------------------------------------------------

/// Check a scalar reference and return Ok if it names a constant or a base/bit public.
fn check_sref(b: &[u8], m: &AirMeta, sr: u32) -> Result<(), Error> {
    if sr < P_M31 {
        return Ok(());
    }
    if sr < PUB_REF {
        return Err(Error::Operand);
    }
    let p = sr - PUB_REF;
    if p >= m.n_pub || b[m.pub_types + p as usize] == PUB_EXT {
        return Err(Error::Index);
    }
    Ok(())
}

fn check_bref(b: &[u8], m: &AirMeta, br: u32, k: u32) -> Result<(), Error> {
    if br < PUB_REF {
        if br as u64 + k as u64 > m.n_const as u64 {
            return Err(Error::Index);
        }
        return Ok(());
    }
    let p = br - PUB_REF;
    if p as u64 + k as u64 > m.n_pub as u64 {
        return Err(Error::Index);
    }
    let mut i = 0u32;
    while i < k {
        if b[m.pub_types + (p + i) as usize] == PUB_EXT {
            return Err(Error::Index);
        }
        i += 1;
    }
    Ok(())
}

fn check_bit_pub(b: &[u8], m: &AirMeta, p: u32) -> Result<(), Error> {
    if p >= m.n_pub || b[m.pub_types + p as usize] != PUB_BIT {
        return Err(Error::Index);
    }
    Ok(())
}

fn check_gate(b: &[u8], m: &AirMeta, gate: u8, gp: u32) -> Result<(), Error> {
    if gate == 0 {
        if gp != 0 {
            return Err(Error::Operand);
        }
        Ok(())
    } else if gate <= 2 {
        check_bit_pub(b, m, gp)
    } else {
        Err(Error::Operand)
    }
}

// ---------------------------------------------------------------------------
// Section validators (rules 1 and 2; sections 3.1 to 3.8)
// ---------------------------------------------------------------------------

/// Parse header and section directory (rule 1; section 3.1).
fn parse_view<'a>(bytes: &'a [u8], track: bool, loc: &mut Located) -> Result<Air<'a>, Error> {
    match view(bytes) {
        Ok(a) => Ok(a),
        Err(e) => {
            if track {
                loc.section = Some("Header");
                loc.offset = Some(0);
            }
            Err(e)
        }
    }
}

/// Opening-kind parameter check (Lean `openingOk`).
fn opening_param_ok(kind: u8, param: u32, n: u32) -> bool {
    match kind {
        OPEN_IDENTITY | OPEN_SUCCESSOR => param == 0,
        OPEN_XOR => param >= 1 && (param as u64) < (1u64 << n),
        _ => false,
    }
}

/// Check that opening `o` is distinct from all earlier openings `0..o`.
fn check_opening_distinct(b: &[u8], sh: usize, o: usize, kind: u8, param: u32) -> Result<(), Error> {
    let mut q = 0usize;
    while q < o {
        if rd_u8(b, sh + SHAPE_FIXED + 5 * q) == kind
            && rd_u32(b, sh + SHAPE_FIXED + 1 + 5 * q) == param
        {
            return Err(Error::Shape);
        }
        q += 1;
    }
    Ok(())
}

/// Validate the openings list of Shape (Lean `shapeOk` openings + `alignedOpening`).
fn check_openings(
    b: &[u8],
    m: &AirMeta,
    align: u32,
    track: bool,
    loc: &mut Located,
) -> Result<[u8; MAX_OPEN], Error> {
    let sh = m.sec_start[SEC_SHAPE];
    let n = m.log_rows;
    let mut open_kind = [0u8; MAX_OPEN];
    let mut o = 0usize;
    while o < m.n_open as usize {
        if track {
            loc.offset = Some(sh + SHAPE_FIXED + 5 * o);
        }
        let kind = rd_u8(b, sh + SHAPE_FIXED + 5 * o);
        let param = rd_u32(b, sh + SHAPE_FIXED + 1 + 5 * o);
        if !opening_param_ok(kind, param, n) || (o == 0 && kind != OPEN_IDENTITY) {
            return Err(Error::Shape);
        }
        check_opening_distinct(b, sh, o, kind, param)?;
        if m.masked && kind == OPEN_XOR && param >= align {
            return Err(Error::Masking);
        }
        open_kind[o] = kind;
        o += 1;
    }
    Ok(open_kind)
}

/// Validate that `tau` is a permutation of `0 .. n/2` (Lean `shapeOk` tau).
fn check_tau(b: &[u8], m: &AirMeta, track: bool, loc: &mut Located) -> Result<(), Error> {
    let digits = (m.log_rows / 2) as usize;
    let tau_at = m.sec_start[SEC_SHAPE] + SHAPE_FIXED + 5 * m.n_open as usize;
    let mut seen = 0u32;
    let mut k = 0usize;
    while k < digits {
        if track {
            loc.offset = Some(tau_at + k);
        }
        let t = rd_u8(b, tau_at + k) as u32;
        if t as usize >= digits || seen & (1 << t) != 0 {
            return Err(Error::Shape);
        }
        seen |= 1 << t;
        k += 1;
    }
    Ok(())
}

/// Validate Shape section (section 3.2; Lean `shapeOk`, `layoutOk`, `alignedOpening`).
fn check_shape(
    air: &Air,
    m: &AirMeta,
    track: bool,
    loc: &mut Located,
) -> Result<[u8; MAX_OPEN], Error> {
    let sh = m.sec_start[SEC_SHAPE];
    let n = m.log_rows;
    if track {
        loc.section = Some("Shape");
        loc.offset = Some(sh);
    }
    if n < MIN_LOG_ROWS || n > MAX_LOG_ROWS || n % 2 != 0 {
        return Err(Error::Shape);
    }
    if m.n_base < 1 || m.n_c2 < 1 || m.n_cols > MAX_COLS {
        return Err(Error::Shape);
    }
    if m.n_open < 1 || m.n_open as usize > MAX_OPEN {
        return Err(Error::Shape);
    }
    if !air.layout_length_ok() {
        return Err(Error::Length);
    }
    let align = if m.masked { active_alignment(air.bytes, m) } else { 0 };
    let open_kind = check_openings(air.bytes, m, align, track, loc)?;
    check_tau(air.bytes, m, track, loc)?;
    Ok(open_kind)
}

/// Validate Protocol numeric parameters and zk/mask_col fields (Lean `protocolOk`).
fn check_protocol_core(b: &[u8], m: &AirMeta) -> Result<(), Error> {
    let n = m.log_rows;
    let pr = m.sec_start[SEC_PROTOCOL];
    let log_blowup = rd_u8(b, pr) as u32;
    let queries = rd_u8(b, pr + 1);
    let query_blocks = rd_u8(b, pr + 2) as u32;
    let query_draws = rd_u16(b, pr + 3) as u32;
    let ood_points = rd_u8(b, pr + 5);
    let ood_attempts = rd_u8(b, pr + 6);
    let zk_byte = rd_u8(b, pr + 10);
    if log_blowup < 1 || n + log_blowup > MAX_DOMAIN_LOG {
        return Err(Error::Protocol);
    }
    if queries < 1 || queries > MAX_QUERIES {
        return Err(Error::Protocol);
    }
    if query_blocks < 1 || query_draws > 8 * query_blocks || query_draws < queries as u32 {
        return Err(Error::Protocol);
    }
    if ood_points < 1 || ood_points > MAX_OOD || ood_attempts < 1 {
        return Err(Error::Protocol);
    }
    if m.sumcheck_degree < 2 {
        return Err(Error::Protocol);
    }
    if m.post_c2 < 1 || m.n_ch + n + 1 > MAX_SEMANTIC_ROWS {
        return Err(Error::Protocol);
    }
    match zk_byte {
        0 => {
            if m.mask_col != 0 {
                return Err(Error::Protocol);
            }
        }
        1 => {
            if m.mask_col >= m.n_cols {
                return Err(Error::Protocol);
            }
        }
        _ => return Err(Error::Protocol),
    }
    Ok(())
}

/// Validate declared and prefix-masked capacity rules (Lean `prefixOk`).
fn check_protocol_masking(air: &Air, m: &AirMeta) -> Result<(), Error> {
    if m.declared {
        air.check_declaration()?;
    }
    if m.masked {
        let b = air.bytes;
        let n = m.log_rows;
        let pr = m.sec_start[SEC_PROTOCOL];
        let queries = rd_u8(b, pr + 1);
        let ood_points = rd_u8(b, pr + 5);
        let tau_at = m.sec_start[SEC_SHAPE] + SHAPE_FIXED + 5 * m.n_open as usize;
        let rows = 1u32 << n;
        let h = n * (m.sumcheck_degree + 1);
        let points = m.n_open + 1 + ood_points as u32;
        let fibres = 4 * queries as u32;
        if !m.zk
            || m.n_c1 != 1
            || m.mask_col + 1 != m.n_cols
            || m.n_c2 < 2
            || rows < h + points - 1 + fibres
            || !air.padding_fits(rd_u8(b, tau_at), queries as u32, 5 * points + fibres)
        {
            return Err(Error::Masking);
        }
    }
    Ok(())
}

/// Validate Protocol challenge indices, slot sizes, fold arities and domain lengths
/// (Lean `protocolOk` + `formatOk`).
fn check_protocol_domains(b: &[u8], m: &AirMeta) -> Result<(), Error> {
    let n = m.log_rows;
    let pr = m.sec_start[SEC_PROTOCOL];
    if m.zc + n > m.n_ch || m.theta >= m.n_ch {
        return Err(Error::Protocol);
    }
    let s0 = rd_u16(b, pr + 17);
    let s1 = rd_u16(b, pr + 19);
    let s2 = rd_u16(b, pr + 21);
    if s0 == 0 || s1 == 0 || s2 == 0 {
        return Err(Error::Protocol);
    }
    if rd_u8(b, pr + 23) != 2 || rd_u8(b, pr + 24) != 2 {
        return Err(Error::Protocol);
    }
    // The two commitment trees C1 and C2 share one multiproof slot size
    // (the verifier core's parser requires it).
    if s0 != s1 {
        return Err(Error::Protocol);
    }
    if m.seed_len < 1
        || m.seed_len > MAX_SEED_DOMAIN_BYTES as usize
        || m.opening_len < 1
        || m.opening_len > MAX_DOMAIN_BYTES as usize
    {
        return Err(Error::Protocol);
    }
    Ok(())
}

/// Validate Protocol section (section 3.3; Lean `protocolOk`, `prefixOk`, `formatOk`).
fn check_protocol(air: &Air, m: &AirMeta, track: bool, loc: &mut Located) -> Result<(), Error> {
    let pr = m.sec_start[SEC_PROTOCOL];
    if track {
        loc.section = Some("Protocol");
        loc.offset = Some(pr);
    }
    check_protocol_core(air.bytes, m)?;
    check_protocol_masking(air, m)?;
    check_protocol_domains(air.bytes, m)
}

/// Validate PublicInputs types: in range and extension inputs last (Lean `pubsOk`).
fn check_public_types(b: &[u8], m: &AirMeta, track: bool, loc: &mut Located) -> Result<(), Error> {
    let mut p = 0u32;
    while p < m.n_pub {
        if track {
            loc.offset = Some(m.pub_types + p as usize);
        }
        let t = b[m.pub_types + p as usize];
        if t > PUB_EXT || (p >= m.n_small && t != PUB_EXT) {
            return Err(Error::PublicTypes);
        }
        p += 1;
    }
    Ok(())
}

/// Validate PublicInputs section (section 3.4; Lean `pubsOk`).
fn check_publics(b: &[u8], m: &AirMeta, track: bool, loc: &mut Located) -> Result<(), Error> {
    let off = m.sec_start[SEC_PUBLIC];
    if track {
        loc.section = Some("PublicInputs");
        loc.offset = Some(off);
    }
    if m.n_pub > MAX_PUB {
        return Err(Error::PublicTypes);
    }
    check_public_types(b, m, track, loc)
}

/// Validate that every pool constant is canonical `< P_M31` (Lean `constsOk`).
fn check_constant_values(
    b: &[u8],
    m: &AirMeta,
    track: bool,
    loc: &mut Located,
) -> Result<(), Error> {
    let mut i = 0usize;
    while i < m.n_const as usize {
        if track {
            loc.offset = Some(m.const_at + 4 * i);
        }
        if rd_u32(b, m.const_at + 4 * i) >= P_M31 {
            return Err(Error::Constant);
        }
        i += 1;
    }
    Ok(())
}

/// Validate Constants section (section 3.5; Lean `constsOk`).
fn check_constants(b: &[u8], m: &AirMeta, track: bool, loc: &mut Located) -> Result<(), Error> {
    let off = m.sec_start[SEC_CONST];
    if track {
        loc.section = Some("Constants");
        loc.offset = Some(off);
    }
    if m.n_const > MAX_CONST {
        return Err(Error::Constant);
    }
    check_constant_values(b, m, track, loc)
}

/// Validate Poseidon2 round constants `< P_M31` (Lean `poseidonOk`).
fn check_poseidon_rc(b: &[u8], m: &AirMeta, track: bool, loc: &mut Located) -> Result<(), Error> {
    let n_rc = 2 * POSEIDON_RC_EXT + POSEIDON_RC_INT;
    let mut i = 0usize;
    while i < n_rc {
        if track {
            loc.offset = Some(m.poseidon_at + 4 * i);
        }
        if rd_u32(b, m.poseidon_at + 4 * i) >= P_M31 {
            return Err(Error::Poseidon);
        }
        i += 1;
    }
    Ok(())
}

/// Validate Poseidon2 diagonal shifts `<= MAX_SHIFT` (Lean `poseidonOk`).
fn check_poseidon_shifts(
    b: &[u8],
    m: &AirMeta,
    track: bool,
    loc: &mut Located,
) -> Result<(), Error> {
    let sh_at = m.poseidon_at + 4 * (2 * POSEIDON_RC_EXT + POSEIDON_RC_INT);
    let mut i = 0usize;
    while i < POSEIDON_SHIFTS {
        if track {
            loc.offset = Some(sh_at + i);
        }
        if b[sh_at + i] > MAX_SHIFT {
            return Err(Error::Poseidon);
        }
        i += 1;
    }
    Ok(())
}

/// Validate Poseidon2 section (section 3.6; Lean `poseidonOk`).
fn check_poseidon(b: &[u8], m: &AirMeta, track: bool, loc: &mut Located) -> Result<(), Error> {
    let po = m.sec_start[SEC_POSEIDON];
    if track {
        loc.section = Some("Poseidon2");
        loc.offset = Some(po);
    }
    if b[po] > 1 {
        return Err(Error::Poseidon);
    }
    if m.poseidon_present {
        check_poseidon_rc(b, m, track, loc)?;
        check_poseidon_shifts(b, m, track, loc)?;
    }
    Ok(())
}

/// Validate all row sets (section 3.7; Lean `rowSets.all rowSetOk`).
fn check_rowsets(b: &[u8], m: &AirMeta, track: bool, loc: &mut Located) -> Result<(), Error> {
    let off = m.sec_start[SEC_ROWSETS];
    if track {
        loc.section = Some("RowSets");
        loc.offset = Some(off);
    }
    let mut s = 0usize;
    while s < m.n_sets as usize {
        if track {
            loc.offset = Some(m.set_at[s]);
        }
        check_rowset(b, m.log_rows, m.set_at[s])?;
        s += 1;
    }
    Ok(())
}

/// Validate all LogUp tables and return their parsed views (section 3.8; Lean `tables.all tableOk`).
fn check_tables(
    b: &[u8],
    m: &AirMeta,
    track: bool,
    loc: &mut Located,
) -> Result<[TableView; 4], Error> {
    let off = m.sec_start[SEC_LOGUP];
    if track {
        loc.section = Some("LogUpTables");
        loc.offset = Some(off);
    }
    let mut tables: [TableView; 4] = [EMPTY_TABLE_VIEW; 4];
    let mut t = 0usize;
    while t < m.n_tables as usize {
        if track {
            loc.offset = Some(m.table_at[t]);
        }
        let tv = table_view(b, m.table_at[t])?;
        check_table(b, m, &tv)?;
        tables[t] = tv;
        t += 1;
    }
    Ok(tables)
}

// ---------------------------------------------------------------------------
// Program walk state (rules 3 to 10; Lean `Walk`)
// ---------------------------------------------------------------------------

/// Explicit state carried through the program validation walk (mirrors Lean `Walk`
/// plus static CU accounting). Owns all buffers with no interior borrows.
struct ProgState {
    n_regs: usize,
    def: Vec<bool>,
    deg: Vec<Deg>,
    open_kind: [u8; MAX_OPEN],
    tables: [TableView; 4],
    full_deg: Deg,
    pc: usize,
    n_emit: u32,
    n_lanes_instr: u32,
    n_sum: u32,
    helpers: u32,
    cdeg: Deg,
    sdeg: Deg,
    cu_total: u64,
    ledger: Vec<[u64; 2]>,
}

impl ProgState {
    fn new(m: &AirMeta, open_kind: [u8; MAX_OPEN], tables: [TableView; 4]) -> Self {
        let n_regs = m.n_regs as usize;
        let mut def = vec![false; n_regs];
        def[0] = true;
        def[1] = true;
        ProgState {
            n_regs,
            def,
            deg: vec![ZERO_DEG; n_regs],
            open_kind,
            tables,
            full_deg: full_degree(m.log_rows as usize),
            pc: 0,
            n_emit: 0,
            n_lanes_instr: 0,
            n_sum: 0,
            helpers: 0,
            cdeg: ZERO_DEG,
            sdeg: ZERO_DEG,
            cu_total: 0,
            ledger: vec![[0u64; 2]; m.n_pub as usize],
        }
    }

    fn read(&self, r: u16, track: bool, loc: &mut Located) -> Result<Deg, Error> {
        let ru = r as usize;
        if ru >= self.n_regs {
            if track {
                loc.register = Some(r);
            }
            return Err(Error::Register);
        }
        if !self.def[ru] {
            if track {
                loc.register = Some(r);
            }
            return Err(Error::Undefined);
        }
        Ok(self.deg[ru])
    }

    /// Maximum degree over the block `x[0..m]`, checking range and definedness.
    fn read_block(&self, x: u16, m: usize, track: bool, loc: &mut Located) -> Result<Deg, Error> {
        let xu = x as usize;
        if m == 0 || xu + m > self.n_regs {
            if track {
                loc.register = Some(x);
            }
            return Err(Error::Register);
        }
        let mut d = ZERO_DEG;
        let mut i = 0usize;
        while i < m {
            if !self.def[xu + i] {
                if track {
                    loc.register = Some((xu + i) as u16);
                }
                return Err(Error::Undefined);
            }
            d = dmax(&d, &self.deg[xu + i]);
            i += 1;
        }
        Ok(d)
    }

    fn check_out(&self, d: u16, m: usize, track: bool, loc: &mut Located) -> Result<(), Error> {
        let du = d as usize;
        if m == 0 || du + m > self.n_regs {
            if track {
                loc.register = Some(d);
            }
            return Err(Error::Register);
        }
        if du < 2 {
            if track {
                loc.register = Some(d);
            }
            return Err(Error::ConstantRegister);
        }
        Ok(())
    }

    fn write(&mut self, d: u16, deg: Deg, track: bool, loc: &mut Located) -> Result<(), Error> {
        self.check_out(d, 1, track, loc)?;
        self.def[d as usize] = true;
        self.deg[d as usize] = deg;
        Ok(())
    }

    fn write_block(
        &mut self,
        d: u16,
        m: usize,
        deg: Deg,
        track: bool,
        loc: &mut Located,
    ) -> Result<(), Error> {
        self.check_out(d, m, track, loc)?;
        let mut i = 0usize;
        while i < m {
            self.def[d as usize + i] = true;
            self.deg[d as usize + i] = deg;
            i += 1;
        }
        Ok(())
    }
}

// ---------------------------------------------------------------------------
// Degree formulas for macro-instructions (section 6; Lean `pos2Deg`, `logupDeg`)
// ---------------------------------------------------------------------------

/// Degrees of the seven `POS2` outputs (section 6; Lean `pos2Deg`). Every step is a
/// coordinate-wise maximum or a scaling, so the block maxima below suffice:
/// `zall` over `z[0..24]`, `z0 = z[0]`, `xr` over `x[0..rate]`, `sall` over `s[0..24]`.
#[inline(never)]
fn pos2_degree(
    zall: &Deg,
    z0: &Deg,
    xr: &Deg,
    sall: &Deg,
    u: &[Deg],
    blk: &Deg,
    loc: &[Deg],
) -> [Deg; 7] {
    // Leading: absorption, E, two full steps.
    let a = dscale(&dmax(zall, xr), 5);
    let lead = dscale(&a, 5);
    // Full: loc indices [1, 9, 10].
    let cf = dmax(&dmax(&loc[1], &loc[9]), &loc[10]);
    let m = dscale(&dmax(zall, &cf), 5);
    let full = dscale(&dmax(&m, &cf), 5);
    // Quad: loc indices [2, 3, 4, 5].
    let cq = dmax(&dmax(&loc[2], &loc[3]), &dmax(&loc[4], &loc[5]));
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
    // Double: loc indices [6, 7, 8].
    let cd = dmax(&dmax(&loc[6], &loc[7]), &loc[8]);
    let e0 = dscale(&dmax(z0, &cd), 5);
    let afterd = dmax(&e0, zall);
    let dbl = dmax(&dscale(&dmax(&afterd, &cd), 5), &afterd);
    let mut km = dadd(&loc[0], &dmax(sall, &lead));
    km = dmax(&km, &dadd(&cf, &dmax(sall, &full)));
    km = dmax(&km, &dadd(&cq, &dmax(sall, &quad)));
    km = dmax(&km, &dadd(&cd, &dmax(sall, &dbl)));
    let gk = dadd(blk, &km);
    let g6 = dadd(blk, &dadd(&cq, &dmax(&r1, &dmax(&r2, &r3))));
    [gk, gk, gk, gk, gk, gk, g6]
}

/// Output degree of `LOGUP` (section 4.8; Lean `logupDeg`).
fn logup_degree(tv: &TableView, zd: &Deg, rho: &Deg, actd: &Deg, hmax: &Deg, chd: &Deg) -> Deg {
    let lam_pow = dscale(chd, MAX_WINDOW_LEN as u8);
    let v = dadd(rho, &dmax(&dadd(&lam_pow, zd), &ZERO_DEG));
    let delta = dmax(&v, chd);
    let np = tv.n_p as u8;
    let nc = tv.n_c as u8;
    let dp = dscale(&delta, np);
    let dc = dscale(&delta, nc);
    let npd = dadd(rho, &dscale(&delta, np - 1));
    let ncd = dadd(rho, &dscale(&delta, nc - 1));
    let inner = dmax(&dadd(&dp, &dmax(&dadd(hmax, &dc), &ncd)), &dadd(&dc, &npd));
    dadd(actd, &dadd(&dadd(&dp, &dc), &inner))
}

// ---------------------------------------------------------------------------
// Per-instruction validation steps (rules 3 to 9; Lean `walkStep`, `walkGood`,
// `operandOk`, `outDeg`)
// ---------------------------------------------------------------------------

/// Minimum fixed byte length of an opcode (rule 3).
fn instr_min_len(op: u8, lanes_enabled: bool) -> Result<usize, Error> {
    match op {
        OP_ADD | OP_SUB | OP_MUL => Ok(7),
        OP_SQR | OP_SQSUB | OP_LDPUB | OP_LDCH => Ok(5),
        OP_MULC | OP_ADDC | OP_FMA | OP_SEL => Ok(9),
        OP_PACK4 => Ok(11),
        OP_PMA => Ok(15),
        OP_SUM | OP_LINC => Ok(4),
        OP_LDCOL => Ok(6),
        OP_LDCOLS | OP_SELSUM => Ok(8),
        OP_LDCHS | OP_LDK | OP_MULP | OP_ROWSEL => Ok(7),
        OP_EMIT | OP_EMITSUM => Ok(3),
        OP_SELPROD => Ok(5),
        OP_DOTS => Ok(6),
        OP_POS2 => Ok(16),
        OP_LOGUP => Ok(13),
        OP_LANES if lanes_enabled => Ok(4),
        _ => Err(Error::Opcode),
    }
}

fn step_arith_bin(
    op: u8,
    ins: &[u8],
    d: u16,
    st: &mut ProgState,
    track: bool,
    loc: &mut Located,
) -> Result<usize, Error> {
    let a = st.read(rd_u16(ins, 3), track, loc)?;
    let c = st.read(rd_u16(ins, 5), track, loc)?;
    if op == OP_MUL {
        let deg = dadd(&a, &c);
        st.write(d, deg, track, loc)?;
    } else {
        let deg = dmax(&a, &c);
        st.write(d, deg, track, loc)?;
    }
    Ok(7)
}

fn step_sqr(
    ins: &[u8],
    d: u16,
    st: &mut ProgState,
    track: bool,
    loc: &mut Located,
) -> Result<usize, Error> {
    let a = st.read(rd_u16(ins, 3), track, loc)?;
    st.write(d, dscale(&a, 2), track, loc)?;
    Ok(5)
}

fn step_arith_const(
    ins: &[u8],
    d: u16,
    st: &mut ProgState,
    track: bool,
    loc: &mut Located,
) -> Result<usize, Error> {
    let a = st.read(rd_u16(ins, 3), track, loc)?;
    if rd_u32(ins, 5) >= P_M31 {
        return Err(Error::Operand);
    }
    st.write(d, a, track, loc)?;
    Ok(9)
}

fn step_fma(
    ins: &[u8],
    d: u16,
    st: &mut ProgState,
    track: bool,
    loc: &mut Located,
) -> Result<usize, Error> {
    let a = st.read(rd_u16(ins, 3), track, loc)?;
    let c = st.read(rd_u16(ins, 5), track, loc)?;
    let e = st.read(rd_u16(ins, 7), track, loc)?;
    st.write(d, dmax(&dadd(&a, &c), &e), track, loc)?;
    Ok(9)
}

fn step_pack4(
    ins: &[u8],
    d: u16,
    st: &mut ProgState,
    track: bool,
    loc: &mut Located,
) -> Result<usize, Error> {
    let d0 = st.read(rd_u16(ins, 3), track, loc)?;
    let d1 = st.read(rd_u16(ins, 5), track, loc)?;
    let d2 = st.read(rd_u16(ins, 7), track, loc)?;
    let d3 = st.read(rd_u16(ins, 9), track, loc)?;
    let m = dmax(&dmax(&d0, &d1), &dmax(&d2, &d3));
    st.write(d, m, track, loc)?;
    Ok(11)
}

fn step_pma(
    ins: &[u8],
    d: u16,
    st: &mut ProgState,
    track: bool,
    loc: &mut Located,
) -> Result<usize, Error> {
    let acc = st.read(rd_u16(ins, 3), track, loc)?;
    let sdg = st.read(rd_u16(ins, 5), track, loc)?;
    let d0 = st.read(rd_u16(ins, 7), track, loc)?;
    let d1 = st.read(rd_u16(ins, 9), track, loc)?;
    let d2 = st.read(rd_u16(ins, 11), track, loc)?;
    let d3 = st.read(rd_u16(ins, 13), track, loc)?;
    let m = dmax(&dmax(&d0, &d1), &dmax(&d2, &d3));
    st.write(d, dmax(&acc, &dadd(&sdg, &m)), track, loc)?;
    Ok(15)
}

fn read_sum_terms(
    ins: &[u8],
    m: usize,
    st: &ProgState,
    track: bool,
    loc: &mut Located,
) -> Result<Deg, Error> {
    let mut dg = ZERO_DEG;
    let mut t = 0usize;
    while t < m {
        dg = dmax(&dg, &st.read(rd_u16(ins, 4 + 2 * t), track, loc)?);
        t += 1;
    }
    Ok(dg)
}

fn step_sum(
    ins: &[u8],
    d: u16,
    st: &mut ProgState,
    track: bool,
    loc: &mut Located,
) -> Result<usize, Error> {
    let m = rd_u8(ins, 3) as usize;
    if m < 1 {
        return Err(Error::Operand);
    }
    let len = 4 + 2 * m;
    if len > ins.len() {
        return Err(Error::Truncated);
    }
    let dg = read_sum_terms(ins, m, st, track, loc)?;
    st.write(d, dg, track, loc)?;
    Ok(len)
}

fn read_linc_terms(
    b: &[u8],
    meta: &AirMeta,
    ins: &[u8],
    m: usize,
    st: &ProgState,
    track: bool,
    loc: &mut Located,
) -> Result<Deg, Error> {
    let mut dg = ZERO_DEG;
    let mut t = 0usize;
    while t < m {
        let at = 4 + LINC_TERM_BYTES * t;
        dg = dmax(&dg, &st.read(rd_u16(ins, at), track, loc)?);
        check_sref(b, meta, rd_u32(ins, at + 2))?;
        t += 1;
    }
    Ok(dg)
}

fn step_linc(
    b: &[u8],
    meta: &AirMeta,
    ins: &[u8],
    d: u16,
    st: &mut ProgState,
    track: bool,
    loc: &mut Located,
) -> Result<usize, Error> {
    let m = rd_u8(ins, 3) as usize;
    if m < 1 {
        return Err(Error::Operand);
    }
    let len = 4 + LINC_TERM_BYTES * m;
    if len > ins.len() {
        return Err(Error::Truncated);
    }
    let dg = read_linc_terms(b, meta, ins, m, st, track, loc)?;
    st.write(d, dg, track, loc)?;
    Ok(len)
}

fn step_ldcol(
    m: &AirMeta,
    ins: &[u8],
    d: u16,
    st: &mut ProgState,
    track: bool,
    loc: &mut Located,
) -> Result<usize, Error> {
    let col = rd_u16(ins, 3) as u32;
    let o = rd_u8(ins, 5) as u32;
    if col >= m.n_cols || o >= m.n_open {
        return Err(Error::Index);
    }
    if (m.masked && col + 1 > m.n_cols - 3) || (m.declared && col + 1 > m.mask_col) {
        return Err(Error::Masking);
    }
    let deg = opening_degree(st.open_kind[o as usize], m.log_rows as usize);
    st.write(d, deg, track, loc)?;
    Ok(6)
}

fn step_ldcols(
    meta: &AirMeta,
    ins: &[u8],
    d: u16,
    st: &mut ProgState,
    track: bool,
    loc: &mut Located,
) -> Result<usize, Error> {
    let col = rd_u16(ins, 3) as u32;
    let m = rd_u16(ins, 5) as u32;
    let o = rd_u8(ins, 7) as u32;
    if m < 1 {
        return Err(Error::Operand);
    }
    if col + m > meta.n_cols || o >= meta.n_open {
        return Err(Error::Index);
    }
    if (meta.masked && col + m > meta.n_cols - 3) || (meta.declared && col + m > meta.mask_col) {
        return Err(Error::Masking);
    }
    let deg = opening_degree(st.open_kind[o as usize], meta.log_rows as usize);
    st.write_block(d, m as usize, deg, track, loc)?;
    Ok(8)
}

fn step_ldpub(
    m: &AirMeta,
    ins: &[u8],
    d: u16,
    st: &mut ProgState,
    track: bool,
    loc: &mut Located,
) -> Result<usize, Error> {
    if rd_u16(ins, 3) as u32 >= m.n_pub {
        return Err(Error::Index);
    }
    st.write(d, ZERO_DEG, track, loc)?;
    Ok(5)
}

fn step_ldch(
    m: &AirMeta,
    ins: &[u8],
    d: u16,
    st: &mut ProgState,
    track: bool,
    loc: &mut Located,
) -> Result<usize, Error> {
    if rd_u16(ins, 3) as u32 >= m.n_ch {
        return Err(Error::Index);
    }
    st.write(d, ZERO_DEG, track, loc)?;
    Ok(5)
}

fn step_ldchs(
    meta: &AirMeta,
    ins: &[u8],
    d: u16,
    st: &mut ProgState,
    track: bool,
    loc: &mut Located,
) -> Result<usize, Error> {
    let i = rd_u16(ins, 3) as u32;
    let m = rd_u16(ins, 5) as u32;
    if m < 1 {
        return Err(Error::Operand);
    }
    if i + m > meta.n_ch {
        return Err(Error::Index);
    }
    st.write_block(d, m as usize, ZERO_DEG, track, loc)?;
    Ok(7)
}

fn step_ldk(
    ins: &[u8],
    d: u16,
    st: &mut ProgState,
    track: bool,
    loc: &mut Located,
) -> Result<usize, Error> {
    if rd_u32(ins, 3) >= P_M31 {
        return Err(Error::Operand);
    }
    st.write(d, ZERO_DEG, track, loc)?;
    Ok(7)
}

fn step_mulp(
    b: &[u8],
    m: &AirMeta,
    ins: &[u8],
    d: u16,
    st: &mut ProgState,
    track: bool,
    loc: &mut Located,
) -> Result<usize, Error> {
    let a = st.read(rd_u16(ins, 3), track, loc)?;
    check_sref(b, m, PUB_REF + rd_u16(ins, 5) as u32)?;
    st.write(d, a, track, loc)?;
    Ok(7)
}

fn step_sel(
    b: &[u8],
    m: &AirMeta,
    ins: &[u8],
    d: u16,
    st: &mut ProgState,
    track: bool,
    loc: &mut Located,
) -> Result<usize, Error> {
    check_bit_pub(b, m, rd_u16(ins, 3) as u32)?;
    let a = st.read(rd_u16(ins, 5), track, loc)?;
    let c = st.read(rd_u16(ins, 7), track, loc)?;
    st.write(d, dmax(&a, &c), track, loc)?;
    Ok(9)
}

fn step_emit(
    op: u8,
    d: u16,
    st: &mut ProgState,
    track: bool,
    loc: &mut Located,
) -> Result<usize, Error> {
    let a = st.read(d, track, loc)?;
    if op == OP_EMIT {
        st.cdeg = dmax(&st.cdeg, &a);
        st.n_emit += 1;
    } else {
        st.sdeg = dmax(&st.sdeg, &a);
        st.n_sum += 1;
    }
    Ok(3)
}

fn step_selprod(
    m: &AirMeta,
    ins: &[u8],
    d: u16,
    st: &mut ProgState,
    track: bool,
    loc: &mut Located,
) -> Result<usize, Error> {
    let first = rd_u8(ins, 3) as u32;
    let l = rd_u8(ins, 4) as u32;
    if l < 1 || l > MAX_SEL_BITS || first + l > m.log_rows {
        return Err(Error::Operand);
    }
    let dg = selprod_degree(first, l);
    st.write_block(d, 1usize << l, dg, track, loc)?;
    Ok(5)
}

fn step_rowsel(
    m: &AirMeta,
    ins: &[u8],
    d: u16,
    st: &mut ProgState,
    track: bool,
    loc: &mut Located,
) -> Result<usize, Error> {
    if rd_u32(ins, 3) as u64 >= (1u64 << m.log_rows) {
        return Err(Error::Index);
    }
    let dg = st.full_deg;
    st.write(d, dg, track, loc)?;
    Ok(7)
}

fn step_selsum(
    b: &[u8],
    m: &AirMeta,
    ins: &[u8],
    d: u16,
    st: &mut ProgState,
    track: bool,
    loc: &mut Located,
) -> Result<usize, Error> {
    let set = rd_u8(ins, 3) as u32;
    if set >= m.n_sets {
        return Err(Error::Index);
    }
    let at = m.set_at[set as usize];
    let nl = rd_u8(b, at) as u32;
    let hd = st.read_block(rd_u16(ins, 4), 1usize << (m.log_rows - nl), track, loc)?;
    let ld = st.read_block(rd_u16(ins, 6), 1usize << nl, track, loc)?;
    st.write(d, dadd(&hd, &ld), track, loc)?;
    Ok(8)
}

#[allow(clippy::too_many_arguments)]
fn check_dots_terms(
    b: &[u8],
    meta: &AirMeta,
    ins: &[u8],
    d: u16,
    m: usize,
    k: u32,
    outs: usize,
    st: &ProgState,
    track: bool,
    loc: &mut Located,
) -> Result<Deg, Error> {
    let mut dg = ZERO_DEG;
    let mut t = 0usize;
    while t < m {
        let at = 6 + DOTS_TERM_BYTES * t;
        let src = rd_u16(ins, at);
        dg = dmax(&dg, &st.read(src, track, loc)?);
        if overlaps(d, outs, src, 1) {
            return Err(Error::Alias);
        }
        check_bref(b, meta, rd_u32(ins, at + 2), k)?;
        check_gate(b, meta, rd_u8(ins, at + 6), rd_u16(ins, at + 7) as u32)?;
        t += 1;
    }
    Ok(dg)
}

fn step_dots(
    b: &[u8],
    meta: &AirMeta,
    ins: &[u8],
    d: u16,
    st: &mut ProgState,
    track: bool,
    loc: &mut Located,
) -> Result<usize, Error> {
    let m = rd_u8(ins, 3) as usize;
    let k = rd_u8(ins, 4) as u32;
    let flags = rd_u8(ins, 5);
    if m < 1 || k < 1 || k > MAX_DOT_K || flags > 1 {
        return Err(Error::Operand);
    }
    let len = 6 + DOTS_TERM_BYTES * m;
    if len > ins.len() {
        return Err(Error::Truncated);
    }
    let outs = k as usize + flags as usize;
    st.check_out(d, outs, track, loc)?;
    let dg = check_dots_terms(b, meta, ins, d, m, k, outs, st, track, loc)?;
    st.write_block(d, outs, dg, track, loc)?;
    Ok(len)
}

/// Worst-case scalar value for `LANES` overflow check (Lean `smax`).
fn sref_max(b: &[u8], m: &AirMeta, sr: u32) -> u128 {
    if sr < P_M31 {
        sr as u128
    } else if b[m.pub_types + (sr - PUB_REF) as usize] == PUB_BIT {
        1
    } else {
        (P_M31 - 1) as u128
    }
}

fn check_lanes_terms(
    b: &[u8],
    meta: &AirMeta,
    ins: &[u8],
    m: usize,
    st: &ProgState,
    track: bool,
    loc: &mut Located,
) -> Result<(Deg, u128), Error> {
    let mut dg = ZERO_DEG;
    let mut bound: u128 = 0;
    let mut t = 0usize;
    while t < m {
        let at = 4 + LANES_TERM_BYTES * t;
        dg = dmax(&dg, &st.read(rd_u16(ins, at), track, loc)?);
        let sr = rd_u32(ins, at + 2);
        check_sref(b, meta, sr)?;
        bound += sref_max(b, meta, sr) * (P_M31 - 1) as u128;
        check_gate(b, meta, rd_u8(ins, at + 6), rd_u16(ins, at + 7) as u32)?;
        t += 1;
    }
    Ok((dg, bound))
}

fn step_lanes(
    b: &[u8],
    meta: &AirMeta,
    ins: &[u8],
    d: u16,
    st: &mut ProgState,
    track: bool,
    loc: &mut Located,
) -> Result<usize, Error> {
    st.n_lanes_instr += 1;
    let m = rd_u8(ins, 3) as usize;
    if m < 1 {
        return Err(Error::Operand);
    }
    let len = 4 + LANES_TERM_BYTES * m;
    if len > ins.len() {
        return Err(Error::Truncated);
    }
    let (dg, bound) = check_lanes_terms(b, meta, ins, m, st, track, loc)?;
    if bound > u64::MAX as u128 {
        return Err(Error::Operand);
    }
    st.write(d, dg, track, loc)?;
    Ok(len)
}

#[allow(clippy::too_many_arguments)]
fn check_pos2_inputs(
    d: u16,
    z: u16,
    s: u16,
    x: u16,
    u: u16,
    blk: u16,
    loc_r: u16,
    st: &ProgState,
    track: bool,
    loc: &mut Located,
) -> Result<(Deg, Deg), Error> {
    let zall = st.read_block(z, 24, track, loc)?;
    if overlaps(d, 7, z, 24) {
        return Err(Error::Alias);
    }
    let sall = st.read_block(s, 24, track, loc)?;
    if overlaps(d, 7, s, 24) {
        return Err(Error::Alias);
    }
    let _ = st.read_block(x, 24, track, loc)?;
    if overlaps(d, 7, x, 24) {
        return Err(Error::Alias);
    }
    let _ = st.read_block(u, 3, track, loc)?;
    if overlaps(d, 7, u, 3) {
        return Err(Error::Alias);
    }
    let _ = st.read_block(blk, 1, track, loc)?;
    if overlaps(d, 7, blk, 1) {
        return Err(Error::Alias);
    }
    let _ = st.read_block(loc_r, 16, track, loc)?;
    if overlaps(d, 7, loc_r, 16) {
        return Err(Error::Alias);
    }
    Ok((zall, sall))
}

fn write_pos2_outputs(
    d: u16,
    od: &[Deg; 7],
    st: &mut ProgState,
    track: bool,
    loc: &mut Located,
) -> Result<(), Error> {
    let mut g = 0usize;
    while g < 7 {
        st.write(d + g as u16, od[g], track, loc)?;
        g += 1;
    }
    Ok(())
}

fn step_pos2(
    m: &AirMeta,
    ins: &[u8],
    d: u16,
    st: &mut ProgState,
    track: bool,
    loc: &mut Located,
) -> Result<usize, Error> {
    if !m.poseidon_present {
        return Err(Error::NoPoseidon);
    }
    let z = rd_u16(ins, 3);
    let s = rd_u16(ins, 5);
    let x = rd_u16(ins, 7);
    let u = rd_u16(ins, 9);
    let blk = rd_u16(ins, 11);
    let loc_r = rd_u16(ins, 13);
    let rate = rd_u8(ins, 15) as usize;
    if rate > 24 {
        return Err(Error::Operand);
    }
    st.check_out(d, 7, track, loc)?;
    let (zall, sall) = check_pos2_inputs(d, z, s, x, u, blk, loc_r, st, track, loc)?;
    let xr = if rate == 0 { ZERO_DEG } else { st.read_block(x, rate, track, loc)? };
    let z0 = st.deg[z as usize];
    let blkd = st.deg[blk as usize];
    let ub = u as usize;
    let lb = loc_r as usize;
    let od = pos2_degree(&zall, &z0, &xr, &sall, &st.deg[ub..ub + 3], &blkd, &st.deg[lb..lb + 16]);
    write_pos2_outputs(d, &od, st, track, loc)?;
    Ok(16)
}

#[allow(clippy::too_many_arguments)]
fn check_logup_blocks(
    d: u16,
    k: usize,
    z: u16,
    n_lanes: usize,
    hi: u16,
    nh: usize,
    lo: u16,
    nlo: usize,
    act: u16,
    st: &ProgState,
    track: bool,
    loc: &mut Located,
) -> Result<(Deg, Deg, Deg), Error> {
    let zd = st.read_block(z, n_lanes, track, loc)?;
    if overlaps(d, k, z, n_lanes) {
        return Err(Error::Alias);
    }
    let hd = st.read_block(hi, nh, track, loc)?;
    if overlaps(d, k, hi, nh) {
        return Err(Error::Alias);
    }
    let ld = st.read_block(lo, nlo, track, loc)?;
    if overlaps(d, k, lo, nlo) {
        return Err(Error::Alias);
    }
    let actd = st.read_block(act, 1, track, loc)?;
    if overlaps(d, k, act, 1) {
        return Err(Error::Alias);
    }
    Ok((zd, dadd(&hd, &ld), actd))
}

fn check_logup_reps(
    ins: &[u8],
    d: u16,
    k: usize,
    st: &ProgState,
    track: bool,
    loc: &mut Located,
) -> Result<(Deg, Deg), Error> {
    let mut hmax = ZERO_DEG;
    let mut chd = ZERO_DEG;
    let mut j = 0usize;
    while j < k {
        let at = 13 + 6 * j;
        let lam = rd_u16(ins, at);
        let d_lam = st.read(lam, track, loc)?;
        if overlaps(d, k, lam, 1) {
            return Err(Error::Alias);
        }
        let chi = rd_u16(ins, at + 2);
        let d_chi = st.read(chi, track, loc)?;
        if overlaps(d, k, chi, 1) {
            return Err(Error::Alias);
        }
        let h = rd_u16(ins, at + 4);
        let d_h = st.read(h, track, loc)?;
        if overlaps(d, k, h, 1) {
            return Err(Error::Alias);
        }
        chd = dmax(&chd, &d_lam);
        chd = dmax(&chd, &d_chi);
        hmax = dmax(&hmax, &d_h);
        j += 1;
    }
    Ok((hmax, chd))
}

fn step_logup(
    m: &AirMeta,
    ins: &[u8],
    d: u16,
    st: &mut ProgState,
    track: bool,
    loc: &mut Located,
) -> Result<usize, Error> {
    let tbl = rd_u8(ins, 3) as u32;
    let k = rd_u8(ins, 4) as usize;
    if tbl >= m.n_tables {
        return Err(Error::Index);
    }
    if k < 1 || k as u32 > MAX_LOGUP_K {
        return Err(Error::Operand);
    }
    st.helpers += 2 * k as u32;
    let len = 13 + 6 * k;
    if len > ins.len() {
        return Err(Error::Truncated);
    }
    let tv = st.tables[tbl as usize];
    st.check_out(d, k, track, loc)?;
    let z = rd_u16(ins, 5);
    let hi = rd_u16(ins, 7);
    let lo = rd_u16(ins, 9);
    let act = rd_u16(ins, 11);
    let nh = 1usize << (m.log_rows - tv.nl);
    let nlo = 1usize << tv.nl;
    let (zd, rho, actd) =
        check_logup_blocks(d, k, z, tv.n_lanes as usize, hi, nh, lo, nlo, act, st, track, loc)?;
    let (hmax, chd) = check_logup_reps(ins, d, k, st, track, loc)?;
    let od = logup_degree(&tv, &zd, &rho, &actd, &hmax, &chd);
    st.write_block(d, k, od, track, loc)?;
    Ok(len)
}

/// Validate one instruction at `code[st.pc..]` and return its byte length
/// (rules 3 to 9; Lean `walkStep` + `walkGood`).
fn step_instruction(
    b: &[u8],
    m: &AirMeta,
    code: &[u8],
    st: &mut ProgState,
    track: bool,
    loc: &mut Located,
) -> Result<usize, Error> {
    if st.pc >= code.len() {
        return Err(Error::Truncated);
    }
    let op = code[st.pc];
    let need = instr_min_len(op, m.flags & FLAG_LANES as u32 != 0)?;
    if st.pc + need > code.len() {
        return Err(Error::Truncated);
    }
    let ins = &code[st.pc..];
    let d = rd_u16(ins, 1);
    match op {
        OP_ADD | OP_SUB | OP_MUL => step_arith_bin(op, ins, d, st, track, loc),
        OP_SQR | OP_SQSUB => step_sqr(ins, d, st, track, loc),
        OP_MULC | OP_ADDC => step_arith_const(ins, d, st, track, loc),
        OP_FMA => step_fma(ins, d, st, track, loc),
        OP_PACK4 => step_pack4(ins, d, st, track, loc),
        OP_PMA => step_pma(ins, d, st, track, loc),
        OP_SUM => step_sum(ins, d, st, track, loc),
        OP_LINC => step_linc(b, m, ins, d, st, track, loc),
        OP_LDCOL => step_ldcol(m, ins, d, st, track, loc),
        OP_LDCOLS => step_ldcols(m, ins, d, st, track, loc),
        OP_LDPUB => step_ldpub(m, ins, d, st, track, loc),
        OP_LDCH => step_ldch(m, ins, d, st, track, loc),
        OP_LDCHS => step_ldchs(m, ins, d, st, track, loc),
        OP_LDK => step_ldk(ins, d, st, track, loc),
        OP_MULP => step_mulp(b, m, ins, d, st, track, loc),
        OP_SEL => step_sel(b, m, ins, d, st, track, loc),
        OP_EMIT | OP_EMITSUM => step_emit(op, d, st, track, loc),
        OP_SELPROD => step_selprod(m, ins, d, st, track, loc),
        OP_ROWSEL => step_rowsel(m, ins, d, st, track, loc),
        OP_SELSUM => step_selsum(b, m, ins, d, st, track, loc),
        OP_DOTS => step_dots(b, m, ins, d, st, track, loc),
        OP_LANES => step_lanes(b, m, ins, d, st, track, loc),
        OP_POS2 => step_pos2(m, ins, d, st, track, loc),
        OP_LOGUP => step_logup(m, ins, d, st, track, loc),
        _ => Err(Error::Opcode),
    }
}

// ---------------------------------------------------------------------------
// Static CU accounting per instruction (rule 12, section 7; plain, no closures)
// ---------------------------------------------------------------------------

fn cu_linc(ins: &[u8]) -> u64 {
    let m = rd_u8(ins, 3) as usize;
    let mut c = cu::LINC_BASE;
    let mut t = 0usize;
    while t < m {
        c += if rd_u32(ins, 6 + LINC_TERM_BYTES * t) >= PUB_REF {
            cu::LINC_TERM_PUB
        } else {
            cu::LINC_TERM
        };
        t += 1;
    }
    c
}

fn cu_dots(ins: &[u8], ledger: &mut [[u64; 2]]) -> u64 {
    let m = rd_u8(ins, 3) as usize;
    let k = rd_u8(ins, 4) as u64;
    let open = cu::DOTS_TERM + cu::DOTS_TERM_K * k;
    let mut c = cu::DOTS_BASE + cu::DOTS_OUT * k;
    let mut t = 0usize;
    while t < m {
        let at = 6 + DOTS_TERM_BYTES * t;
        let gate = rd_u8(ins, at + 6);
        if gate == 0 {
            c += open;
        } else {
            c += cu::DOTS_SKIP;
            let p = rd_u16(ins, at + 7) as usize;
            ledger[p][if gate == 1 { 0 } else { 1 }] += open - cu::DOTS_SKIP;
        }
        t += 1;
    }
    c
}

fn cu_lanes(ins: &[u8], ledger: &mut [[u64; 2]]) -> u64 {
    let m = rd_u8(ins, 3) as usize;
    let mut c = cu::LANES_BASE;
    let mut t = 0usize;
    while t < m {
        let at = 4 + LANES_TERM_BYTES * t;
        let gate = rd_u8(ins, at + 6);
        if gate == 0 {
            c += if rd_u32(ins, at + 2) >= PUB_REF {
                cu::LANES_TERM_PUB
            } else {
                cu::LANES_TERM
            };
        } else {
            c += cu::LANES_SKIP;
            let p = rd_u16(ins, at + 7) as usize;
            ledger[p][if gate == 1 { 0 } else { 1 }] += cu::LANES_GATED - cu::LANES_SKIP;
        }
        t += 1;
    }
    c
}

/// Static CU contribution of one validated instruction, updating `ledger` directly
/// for gated `DOTS`/`LANES` terms (equivalent to `cu::instruction_parts`).
fn instr_cu(b: &[u8], m: &AirMeta, ins: &[u8], ledger: &mut [[u64; 2]]) -> u64 {
    let n = m.log_rows as u64;
    match ins[0] {
        OP_ADD => cu::ADD,
        OP_SUB => cu::SUB,
        OP_MUL => cu::MUL,
        OP_SQR => cu::SQR,
        OP_SQSUB => cu::SQSUB,
        OP_MULC => cu::MULC,
        OP_ADDC => cu::ADDC,
        OP_MULP => cu::MULP,
        OP_FMA => cu::FMA,
        OP_PACK4 => cu::PACK4,
        OP_PMA => cu::PMA,
        OP_SUM => cu::SUM_BASE + cu::SUM_TERM * rd_u8(ins, 3) as u64,
        OP_LINC => cu_linc(ins),
        OP_LDCOL => cu::LDCOL,
        OP_LDPUB => {
            if (rd_u16(ins, 3) as u32) < m.n_small {
                cu::LDPUB
            } else {
                cu::LDPUB_EXT
            }
        }
        OP_LDCH => cu::LDCH,
        OP_LDK => cu::LDK,
        OP_LDCOLS | OP_LDCHS => cu::LOADS_BASE + cu::LOADS_TERM * rd_u16(ins, 5) as u64,
        OP_SEL => cu::SEL,
        OP_EMIT => cu::EMIT,
        OP_EMITSUM => cu::EMITSUM,
        OP_SELPROD => cu::SELPROD_BASE + cu::SELPROD_TERM * (1u64 << rd_u8(ins, 4)),
        OP_ROWSEL => cu::ROWSEL_BASE + cu::ROWSEL_TERM * n,
        OP_SELSUM => cu::selsum(b, m.set_at[rd_u8(ins, 3) as usize]),
        OP_DOTS => cu_dots(ins, ledger),
        OP_LANES => cu_lanes(ins, ledger),
        OP_POS2 => cu::POS2,
        OP_LOGUP => match table_view(b, m.table_at[rd_u8(ins, 3) as usize]) {
            Ok(t) => cu::logup(b, &t, rd_u8(ins, 4) as u64),
            Err(_) => 0,
        },
        _ => 0,
    }
}

/// Walk all `m.n_instr` instructions of the program (Lean `walk`).
fn walk_program(
    b: &[u8],
    m: &AirMeta,
    st: &mut ProgState,
    track: bool,
    loc: &mut Located,
) -> Result<(), Error> {
    let code = &b[m.code_at..m.code_end];
    let mut left = m.n_instr;
    while left > 0 {
        if track {
            loc.instr = Some(m.n_instr - left);
            loc.offset = Some(m.code_at + st.pc);
        }
        let len = step_instruction(b, m, code, st, track, loc)?;
        st.cu_total += instr_cu(b, m, &code[st.pc..], &mut st.ledger);
        st.pc += len;
        left -= 1;
    }
    Ok(())
}

/// Validate Program header, walk all instructions, and check exact code length
/// (rules 3 to 10; Lean `validOk` program header + `walk`).
fn check_program(
    b: &[u8],
    m: &AirMeta,
    open_kind: [u8; MAX_OPEN],
    tables: [TableView; 4],
    track: bool,
    loc: &mut Located,
) -> Result<ProgState, Error> {
    let off = m.sec_start[SEC_PROGRAM];
    if track {
        loc.section = Some("Program");
        loc.offset = Some(off);
    }
    let n_regs = m.n_regs as usize;
    if n_regs < 2 || m.n_regs > MAX_REGS || m.n_instr < 1 || m.n_instr > MAX_INSTR {
        return Err(Error::ProgramHeader);
    }
    let mut st = ProgState::new(m, open_kind, tables);
    walk_program(b, m, &mut st, track, loc)?;
    if st.pc != m.code_end - m.code_at {
        return Err(Error::Length);
    }
    Ok(st)
}

// ---------------------------------------------------------------------------
// Post-program checks (rules 10 to 13, S11; Lean `formatOk`, `degreeBound`,
// `s11`, `linksCount`, `linkDegreeCount`, `prefixOk`)
// ---------------------------------------------------------------------------

/// Check v2 feature-flag exactness and emit/sum counts (rule 10; Lean `formatOk`, `validOk`).
fn check_flags_and_emits(m: &AirMeta, st: &ProgState) -> Result<(), Error> {
    // One encoding per AIR: FLAG_LANES exactly when a LANES occurs, FLAG_RUNS
    // only with a table.
    if (m.flags & FLAG_LANES as u32 != 0) != (st.n_lanes_instr > 0)
        || (m.flags & FLAG_RUNS as u32 != 0 && m.n_tables == 0)
    {
        return Err(Error::Reserved);
    }
    if st.n_emit < 1 || st.n_emit > MAX_EMIT || st.n_sum > MAX_SUM_TERMS {
        return Err(Error::EmitCount);
    }
    Ok(())
}

/// Compute static per-coordinate degree bound and saturation flag (rule 11, S11;
/// Lean `degreeBound`, `gateDegree`, `s11`).
fn compute_degree_bound(n: u32, gate_bits: u32, cdeg: &Deg, sdeg: &Deg) -> (u32, bool) {
    let mut degree = 0u32;
    let mut saturated = false;
    let mut j = 0usize;
    while j < n as usize {
        if dget(cdeg, j) == 255 || dget(sdeg, j) == 255 {
            saturated = true;
        }
        let c = dget(cdeg, j) as u32 + 1;
        let s = dget(sdeg, j) as u32;
        let m = (if c > s { c } else { s }) + (j < gate_bits as usize) as u32;
        if m > degree {
            degree = m;
        }
        j += 1;
    }
    (degree, saturated)
}

/// Check active rows of one table's entries and count its producer links
/// (Lean `prefixOk` active-row check + `linksCount`).
fn check_one_table_links(b: &[u8], m: &AirMeta, tv: &TableView) -> Result<u32, Error> {
    let es = table_entries(b, tv);
    let mut links = 0u32;
    let mut e = 0usize;
    while e < es.len() {
        if m.masked && !row_is_active(b, m, ((es[e].block as u32) << tv.nl) | es[e].lo as u32) {
            return Err(Error::Masking);
        }
        if (es[e].side as u32) < tv.n_p {
            links += 1;
        }
        e += 1;
    }
    Ok(links)
}

/// Aggregate producer link counts and maximum `n_lanes` across all tables
/// (rule 13; Lean `linksCount`, `linkDegreeCount`).
fn check_table_links(
    b: &[u8],
    m: &AirMeta,
    tables: &[TableView; 4],
) -> Result<(u32, u32), Error> {
    let mut links = 0u32;
    let mut link_degree = 0u32;
    let mut t = 0usize;
    while t < m.n_tables as usize {
        let tv = tables[t];
        links += check_one_table_links(b, m, &tv)?;
        if tv.n_lanes > link_degree {
            link_degree = tv.n_lanes;
        }
        t += 1;
    }
    Ok((links, link_degree))
}

/// Check that declared Protocol soundness counts match the walk and tables (rule 13).
fn check_soundness_counts(
    b: &[u8],
    m: &AirMeta,
    n_emit: u32,
    helpers: u32,
    links: u32,
    link_degree: u32,
) -> Result<(), Error> {
    let pc_at = m.sec_start[SEC_PROTOCOL] + PROTOCOL_COUNTS;
    if rd_u16(b, pc_at) as u32 != n_emit
        || rd_u16(b, pc_at + 2) as u32 != helpers
        || rd_u16(b, pc_at + 4) as u32 != links
        || rd_u8(b, pc_at + 6) as u32 != link_degree
    {
        return Err(Error::Counts);
    }
    Ok(())
}

/// Final post-program checks: flags, emits, degree bound, CU ceiling, table links,
/// soundness counts, and S11 degree saturation (rules 10 to 13, S11).
fn finalize_validation(
    air: &Air,
    m: &AirMeta,
    st: &ProgState,
    track: bool,
    loc: &mut Located,
) -> Result<Info, Error> {
    let pr = m.sec_start[SEC_PROTOCOL];
    if track {
        loc.instr = None;
        loc.register = None;
        loc.offset = Some(pr);
        loc.section = Some("Protocol");
    }
    check_flags_and_emits(m, st)?;
    let gate_bits = if m.masked {
        m.log_rows - active_alignment(air.bytes, m).trailing_zeros()
    } else {
        0
    };
    let (degree, saturated) = compute_degree_bound(m.log_rows, gate_bits, &st.cdeg, &st.sdeg);
    if degree > m.sumcheck_degree {
        return Err(Error::Degree);
    }
    let cu_total = st.cu_total + cu::gated_worst(&st.ledger) + cu::epilogue(air);
    if cu_total > CU_LIMIT {
        return Err(Error::Ceiling);
    }
    let (links, link_degree) = check_table_links(air.bytes, m, &st.tables)?;
    check_soundness_counts(air.bytes, m, st.n_emit, st.helpers, links, link_degree)?;
    // Rule 11, S11: degrees saturate at 255 (u8), so a computed 255 may stand
    // for any larger true degree and is rejected. Checked last, so that this
    // error means every other rule of `validate` holds.
    if saturated {
        return Err(Error::DegreeSaturated);
    }
    Ok(Info { n_emit: st.n_emit, n_sum: st.n_sum, degree, cu_ceiling: cu_total })
}

// ---------------------------------------------------------------------------
// Registration rule S12 (transcript domain separation; Lean `s12`)
// ---------------------------------------------------------------------------

/// Lean `separateInit`: initialisation length exceeds 37 (separating short
/// stream requests and OOD advances), avoids all 12 framed absorption lengths,
/// and avoids every reserved `(length, prefix)` Merkle-node tag.
fn separate_init(
    frames: &[usize; 12],
    reserved: &[(usize, [u8; 2]); 4],
    len: usize,
    tag: [u8; 2],
) -> bool {
    let mut ok = len > 37;
    let mut i = 0usize;
    while i < frames.len() && ok {
        if frames[i] == len {
            ok = false;
        }
        i += 1;
    }
    let mut j = 0usize;
    while j < reserved.len() && ok {
        let (rlen, rtag) = reserved[j];
        if rlen == len && rtag[0] == tag[0] && rtag[1] == tag[1] {
            ok = false;
        }
        j += 1;
    }
    ok
}

/// Rule S12 (`s12` in `StarkGen/Bytecode/Checks.lean`): separate the seed
/// initialisation (in both AIR-bound and unbound transcript formats) and the
/// opening initialisation from short requests, framed rows, Merkle parents,
/// Merkle leaves and each other.
fn check_scope_domains(
    b: &[u8],
    m: &AirMeta,
    track: bool,
    loc: &mut Located,
) -> Result<(), Error> {
    let pr = m.sec_start[SEC_PROTOCOL];
    if track {
        loc.instr = None;
        loc.register = None;
        loc.offset = Some(pr);
        loc.section = Some("Protocol");
    }
    if m.seed_len < 1
        || m.seed_len > MAX_SEED_DOMAIN_BYTES as usize
        || m.opening_len < 1
        || m.opening_len > MAX_DOMAIN_BYTES as usize
    {
        return Err(Error::ScopeDomains);
    }
    let opening_size = m.opening_len + 33;
    if opening_size <= 37 {
        return Err(Error::ScopeDomains);
    }
    let pub_bytes = 4 * m.n_small as usize + 20 * (m.n_pub - m.n_small) as usize;
    let bound_seed_size = m.seed_len + 69 + pub_bytes;
    let unbound_seed_size = m.seed_len + 37 + pub_bytes;
    let c = m.n_cols as usize;
    let d_r = m.sumcheck_degree as usize;
    let n_open = m.n_open as usize;
    let ood_points = rd_u8(b, pr + 5) as usize;
    let final_len = 1usize << (m.log_rows - 4);
    let frames: [usize; 12] = [
        39,
        71,
        59,
        39 + 20 * d_r,
        39 + 20 * (n_open + 1) * c,
        38 + 20 * ood_points * c,
        78,
        278,
        310,
        38 + 40 * final_len,
        38,
        118,
    ];
    let reserved: [(usize, [u8; 2]); 4] = [
        (66, [0x52, 2]),
        (34 + 16 * m.n_base as usize + 80 * m.n_c1 as usize, [0x10, 0x71]),
        (34 + 80 * m.n_c2 as usize, [0x10, 0xf1]),
        (194, [0x10, 0x72]),
    ];
    let seed_b0 = b[m.seed_at];
    let seed_tag_bound = [seed_b0, if m.seed_len >= 2 { b[m.seed_at + 1] } else { 1 }];
    let seed_tag_unbound = [seed_b0, if m.seed_len >= 2 { b[m.seed_at + 1] } else { 0 }];
    let opening_tag = [b[m.opening_at], b[m.opening_at + 1]];
    if (bound_seed_size == opening_size && seed_tag_bound == opening_tag)
        || (unbound_seed_size == opening_size && seed_tag_unbound == opening_tag)
        || !separate_init(&frames, &reserved, bound_seed_size, seed_tag_bound)
        || !separate_init(&frames, &reserved, unbound_seed_size, seed_tag_unbound)
        || !separate_init(&frames, &reserved, opening_size, opening_tag)
    {
        return Err(Error::ScopeDomains);
    }
    Ok(())
}

/// Direct S12 check on a parsed [`Air`] (used by [`crate::register::scope_domains`]).
pub(crate) fn check_scope_domains_air(air: &Air) -> Result<(), Error> {
    let meta = AirMeta::from_air(air);
    let mut loc = Located::default();
    check_scope_domains(air.bytes, &meta, false, &mut loc)
}

// ---------------------------------------------------------------------------
// Public entry points
// ---------------------------------------------------------------------------

/// Validate a description. On success every register, column, challenge,
/// public, constant, table and row access of `evaluate` is in range.
#[inline(never)]
pub fn validate(bytes: &[u8]) -> Result<Info, Error> {
    let mut loc = Located::default();
    validate_impl(bytes, false, &mut loc)
}

/// Validate a description, returning the error together with its byte offset,
/// section, instruction index and register where applicable (off the on-chain path).
pub fn validate_located(bytes: &[u8]) -> Result<Info, (Error, Located)> {
    let mut loc = Located::default();
    match validate_impl(bytes, true, &mut loc) {
        Ok(info) => Ok(info),
        Err(e) => Err((e, loc)),
    }
}

fn validate_impl(bytes: &[u8], track: bool, loc: &mut Located) -> Result<Info, Error> {
    let air = parse_view(bytes, track, loc)?;
    let meta = AirMeta::from_air(&air);
    let open_kind = check_shape(&air, &meta, track, loc)?;
    check_protocol(&air, &meta, track, loc)?;
    check_publics(air.bytes, &meta, track, loc)?;
    check_constants(air.bytes, &meta, track, loc)?;
    check_poseidon(air.bytes, &meta, track, loc)?;
    check_rowsets(air.bytes, &meta, track, loc)?;
    let tables = check_tables(air.bytes, &meta, track, loc)?;
    let st = check_program(air.bytes, &meta, open_kind, tables, track, loc)?;
    let info = finalize_validation(&air, &meta, &st, track, loc)?;
    check_scope_domains(air.bytes, &meta, track, loc)?;
    Ok(info)
}

#[cfg(test)]
mod deg_tests {
    use super::*;

    #[test]
    fn swar_matches_bytes() {
        let mut x = 0x9e37_79b9_7f4a_7c15u64;
        let mut next = || {
            x ^= x << 13;
            x ^= x >> 7;
            x ^= x << 17;
            x
        };
        let edge = [0u8, 1, 2, 126, 127, 128, 129, 254, 255];
        for i in 0..200_000u32 {
            let (mut a, mut b) = (next(), next());
            if i % 2 == 0 {
                // Bytes from the edge set.
                let (ra, rb) = (next(), next());
                a = 0;
                b = 0;
                for k in 0..8 {
                    a |= (edge[((ra >> (8 * k)) as usize) % edge.len()] as u64) << (8 * k);
                    b |= (edge[((rb >> (8 * k)) as usize) % edge.len()] as u64) << (8 * k);
                }
            }
            let (m, s) = (max8(a, b), sadd8(a, b));
            for k in 0..8 {
                let (p, q) = ((a >> (8 * k)) as u8, (b >> (8 * k)) as u8);
                assert_eq!((m >> (8 * k)) as u8, p.max(q));
                assert_eq!((s >> (8 * k)) as u8, p.saturating_add(q));
            }
        }
    }
}
