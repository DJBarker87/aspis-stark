//! Registration checks (`AIR-FORMAT.md` section 5.1): `validate`
//! (rules 1 to 13), then the static rules S1 to S10 of the Lean interface
//! (`proofs/v2/starkgen/AIR-LEAN-INTERFACE.md` section 3), then rule 14,
//! `config_ok128`. A description that passes `validate` but not these rules
//! is valid for interpretation only. Prefix gating needs a Lean refinement.

use crate::air::{table_view, view, Air, Error};
use crate::format::*;
use crate::interface::{config_params, RowOffset};
use crate::ok128;
use crate::validate::{validate, Info};
use alloc::vec;
use alloc::vec::Vec;

/// Register provenance for S3 and S4: the last instruction that wrote it.
const PROV_OTHER: u32 = 0;
const PROV_COL: u32 = 1 << 28;
const PROV_CH: u32 = 2 << 28;
const PROV_LOGUP: u32 = 3 << 28;
const PROV_KIND: u32 = 0xf << 28;
const PROV_VAL: u32 = (1 << 28) - 1;

/// Validate a description (rules 1 to 13, with S11 inside rule 11) and check
/// the registration rules S1 to S10 and 14.
pub fn register(bytes: &[u8]) -> Result<Info, Error> {
    let info = validate(bytes)?;
    let air = view(bytes)?;
    scope(&air)?;
    scope_lanes(&air)?;
    if !config_ok128(&air) {
        return Err(Error::Security);
    }
    Ok(info)
}

/// The Lean model configuration of a description (`AIR-LEAN-INTERFACE.md`
/// sections 1 and 4): `n`, `log_blowup`, `queries`, `sumcheck_degree`, the
/// column counts, the four soundness counts, `openings = n_open + zk` and
/// `ood_points`.
pub fn model_params(air: &Air) -> ok128::Params {
    let c = config_params(air);
    let pc = air.sec_start[SEC_PROTOCOL] + PROTOCOL_COUNTS;
    let b = air.bytes;
    ok128::Params {
        n: air.log_rows,
        log_blowup: c.log_blowup,
        queries: c.queries as u32,
        sumcheck_degree: air.sumcheck_degree,
        cols: air.n_cols,
        base: air.n_base,
        lanes: rd_u16(b, pc) as u32,
        helpers: rd_u16(b, pc + 2) as u32,
        links: rd_u16(b, pc + 4) as u32,
        link_degree: rd_u8(b, pc + 6) as u32,
        openings: air.n_open + air.zk as u32,
        ood_points: c.ood_points as u32,
    }
}

/// Rule 14: `Config.ok128 (Config.withM31 cfg)` of `StarkGen/Registration.lean`
/// for the model configuration of the description, computed exactly.
///
/// `ok128::ok` is evaluated in three separate calls so that no sBPF stack
/// frame exceeds 4,096 bytes.
#[inline(never)]
pub fn config_ok128(air: &Air) -> bool {
    match derive(air) {
        Some(c) => wf_side(&c) && upper128(&c),
        None => false,
    }
}

#[inline(never)]
fn derive(air: &Air) -> Option<alloc::boxed::Box<ok128::ModelConfig>> {
    ok128::derive(&model_params(air)).map(alloc::boxed::Box::new)
}

#[inline(never)]
fn wf_side(c: &ok128::ModelConfig) -> bool {
    config_wf(c) && ok128::side(c)
}

/// `Config.WF` of `StarkGen/Config.lean`: `ok128::wf` and the two conditions
/// `6 <= dF` and `f = n - 4`. `ok128::derive` sets `dF = 6` and `f = n - 4`
/// (it returns `None` for `n < 4`), so every configuration built from a
/// description satisfies both; they are checked here so that the Rust
/// predicate is the Lean one term for term.
pub fn config_wf(c: &ok128::ModelConfig) -> bool {
    ok128::wf(c) && 6 <= c.d_f && c.n >= 4 && c.f == c.n - 4
}

#[inline(never)]
fn upper128(c: &ok128::ModelConfig) -> bool {
    ok128::upper_le_pow2(c, 128)
}

/// Rules S1 to S7 on a description that `validate` accepted.
#[inline(never)]
pub fn scope(air: &Air) -> Result<(), Error> {
    let b = air.bytes;
    let n = air.log_rows;
    // S1.
    if !air.zk || air.n_c1 != 1 || air.mask_col != air.n_base + air.n_c2 {
        return Err(Error::ScopeShape);
    }
    // S2 (lanes are bounded by rule 10).
    let pc = air.sec_start[SEC_PROTOCOL] + PROTOCOL_COUNTS;
    let links = rd_u16(b, pc + 4) as u32;
    if rd_u16(b, pc + 2) > 64 {
        return Err(Error::ScopeOutputs);
    }
    // S3, transcript schedule.
    if air.pre_c2 != 4 || air.theta != 4 || air.zc != 5 || air.post_c2 + air.zk as u32 != n + 3 {
        return Err(Error::ScopeChallenges);
    }
    // S4, tables.
    if air.n_tables > 1 {
        return Err(Error::ScopeCopy);
    }
    let cp = config_params(air);
    let identity = |o: u32| matches!(cp.points[o as usize], RowOffset::Current);
    // Program walk: provenance of every register.
    let mut prov: Vec<u32> = vec![PROV_OTHER; air.n_regs as usize];
    let code = &b[air.code_at..air.code_end];
    let mut pc_i = 0usize;
    let mut n_logup = 0u32;
    let mut logup_emitted = [false; 2];
    while pc_i < code.len() {
        let ins = &code[pc_i..];
        let op = ins[0];
        let d = rd_u16(ins, 1) as usize;
        let (len, outs): (usize, usize) = match op {
            OP_ADD | OP_SUB | OP_MUL => (7, 1),
            OP_SQR | OP_SQSUB | OP_LDPUB => (5, 1),
            OP_MULC | OP_ADDC | OP_FMA | OP_SEL => (9, 1),
            OP_PACK4 => (11, 1),
            OP_PMA => (15, 1),
            OP_SUM => (4 + 2 * rd_u8(ins, 3) as usize, 1),
            OP_LINC => (4 + LINC_TERM_BYTES * rd_u8(ins, 3) as usize, 1),
            OP_LDK | OP_MULP | OP_ROWSEL => (7, 1),
            OP_SELSUM => (8, 1),
            OP_SELPROD => (5, 1usize << rd_u8(ins, 4)),
            OP_DOTS => (6 + DOTS_TERM_BYTES * rd_u8(ins, 3) as usize, rd_u8(ins, 4) as usize + rd_u8(ins, 5) as usize),
            OP_POS2 => (16, 7),
            OP_LANES => (4 + LANES_TERM_BYTES * rd_u8(ins, 3) as usize, 1),
            OP_EMIT | OP_EMITSUM => (3, 0),
            OP_LDCOL | OP_LDCOLS | OP_LDCH | OP_LDCHS | OP_LOGUP => (0, 0),
            _ => return Err(Error::Opcode),
        };
        let len = match op {
            OP_LDCOL | OP_LDCOLS => {
                let (col, m, open, l) = if op == OP_LDCOL {
                    (rd_u16(ins, 3) as u32, 1usize, rd_u8(ins, 5) as u32, 6usize)
                } else {
                    (rd_u16(ins, 3) as u32, rd_u16(ins, 5) as usize, rd_u8(ins, 7) as u32, 8usize)
                };
                let mut i = 0usize;
                while i < m {
                    prov[d + i] = if identity(open) { PROV_COL | (col + i as u32) } else { PROV_OTHER };
                    i += 1;
                }
                l
            }
            OP_LDCH | OP_LDCHS => {
                let (i0, m, l) = if op == OP_LDCH {
                    (rd_u16(ins, 3) as u32, 1usize, 5usize)
                } else {
                    (rd_u16(ins, 3) as u32, rd_u16(ins, 5) as usize, 7usize)
                };
                let mut i = 0usize;
                while i < m {
                    prov[d + i] = PROV_CH | (i0 + i as u32);
                    i += 1;
                }
                l
            }
            OP_LOGUP => {
                n_logup += 1;
                let k = rd_u8(ins, 4) as usize;
                if n_logup > 1 || k != 2 {
                    return Err(Error::ScopeCopy);
                }
                let tv = table_view(b, air.table_at[rd_u8(ins, 3) as usize])?;
                // Windows from base columns at the identity opening.
                let z = rd_u16(ins, 5) as usize;
                let mut i = 0usize;
                while i < tv.n_lanes as usize {
                    let p = prov[z + i];
                    if p & PROV_KIND != PROV_COL || p & PROV_VAL >= air.n_base {
                        return Err(Error::ScopeCopy);
                    }
                    i += 1;
                }
                let mut j = 0usize;
                while j < k {
                    let at = 13 + 6 * j;
                    // S3: repetition j uses the copy pair (ch[2j], ch[2j+1]).
                    if prov[rd_u16(ins, at) as usize] != PROV_CH | (2 * j as u32)
                        || prov[rd_u16(ins, at + 2) as usize] != PROV_CH | (2 * j as u32 + 1)
                    {
                        return Err(Error::ScopeChallenges);
                    }
                    let h = prov[rd_u16(ins, at + 4) as usize];
                    let hc = h & PROV_VAL;
                    if h & PROV_KIND != PROV_COL || hc < air.n_base || hc >= air.n_base + air.n_c2 {
                        return Err(Error::ScopeCopy);
                    }
                    j += 1;
                }
                let mut j = 0usize;
                while j < k {
                    prov[d + j] = PROV_LOGUP | j as u32;
                    j += 1;
                }
                13 + 6 * k
            }
            OP_EMIT => {
                let p = prov[d];
                if p & PROV_KIND == PROV_LOGUP {
                    logup_emitted[(p & PROV_VAL) as usize] = true;
                }
                len
            }
            _ => {
                let mut i = 0usize;
                while i < outs {
                    prov[d + i] = PROV_OTHER;
                    i += 1;
                }
                len
            }
        };
        pc_i += len;
    }
    if air.n_tables == 1 && (n_logup != 1 || !logup_emitted[0] || !logup_emitted[1]) {
        return Err(Error::ScopeCopy);
    }
    // S4 pairing and S5 conditions.
    if air.n_tables == 1 {
        let tv = table_view(b, air.table_at[0])?;
        let mut e: Vec<(u32, bool, u8, u16)> = Vec::with_capacity(tv.n_entries as usize);
        for x in crate::air::table_entries(b, &tv) {
            e.push((x.tag_delta, (x.side as u32) < tv.n_p, x.cond, x.cond_pub));
        }
        e.sort_unstable();
        if e.len() % 2 != 0 {
            return Err(Error::ScopeCopy);
        }
        let mut i = 0usize;
        while i < e.len() {
            let (c, p) = (e[i], e[i + 1]);
            // Sorted by (tag, producer): a pair is one consumer then one producer
            // with the same tag, and the next pair has a larger tag.
            if c.0 != p.0 || c.1 || !p.1 || (i + 2 < e.len() && e[i + 2].0 == p.0) {
                return Err(Error::ScopeCopy);
            }
            if c.2 != p.2 || c.3 != p.3 {
                return Err(Error::ScopeConditions);
            }
            i += 2;
        }
    }
    // S6 adds nothing to rules 11 and 13. S7: links < p, implied by the
    // format bound of 4096 entries per table and 4 tables.
    const _: () = assert!(MAX_ENTRIES * MAX_TABLES < 0x7fff_ffff);
    if links >= 0x7fff_ffff {
        return Err(Error::ScopeCopy);
    }
    Ok(())
}

/// Register tags of the S8 to S10 walk (`StarkGen/Bytecode/Checks.lean`, `Tag`).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Tag {
    /// Depends only on base columns, public inputs, constants, row selectors
    /// and the sumcheck point.
    Clean,
    /// Output `idx` of `SELPROD first len`.
    SelProd { first: u8, len: u8, idx: u16 },
    /// `SELSUM` of row set `set` whose `hi`, `lo` blocks were, when it ran,
    /// exactly the two `SELPROD` blocks of the set's split.
    SelSum { set: u8, hi: u16, lo: u16 },
    /// Column `c` at any opening.
    Col(u16),
    /// The challenge row `n + 5` (mu).
    Mu,
    /// Output `j` of `LOGUP`.
    Logup(u8),
    Dirty,
}

impl Tag {
    fn clean(self, n_base: u32) -> bool {
        match self {
            Tag::Clean | Tag::SelProd { .. } | Tag::SelSum { .. } => true,
            Tag::Col(c) => (c as u32) < n_base,
            _ => false,
        }
    }
}

/// Instruction length, output block `(d, count)` and input blocks of one
/// instruction (the `reads` and `writes` of the Lean model).
fn regs_of(air: &Air, ins: &[u8], reads: &mut Vec<(usize, usize)>) -> (usize, usize, usize) {
    let b = air.bytes;
    let n = air.log_rows;
    let op = ins[0];
    let d = rd_u16(ins, 1) as usize;
    let r = |at: usize| rd_u16(ins, at) as usize;
    reads.clear();
    match op {
        OP_ADD | OP_SUB | OP_MUL => {
            reads.push((r(3), 1));
            reads.push((r(5), 1));
            (7, d, 1)
        }
        OP_SQR | OP_SQSUB => {
            reads.push((r(3), 1));
            (5, d, 1)
        }
        OP_MULC | OP_ADDC => {
            reads.push((r(3), 1));
            (9, d, 1)
        }
        OP_MULP => {
            reads.push((r(3), 1));
            (7, d, 1)
        }
        OP_FMA => {
            reads.push((r(3), 1));
            reads.push((r(5), 1));
            reads.push((r(7), 1));
            (9, d, 1)
        }
        OP_SEL => {
            reads.push((r(5), 1));
            reads.push((r(7), 1));
            (9, d, 1)
        }
        OP_PACK4 => {
            let mut i = 0usize;
            while i < 4 {
                reads.push((r(3 + 2 * i), 1));
                i += 1;
            }
            (11, d, 1)
        }
        OP_PMA => {
            let mut i = 0usize;
            while i < 6 {
                reads.push((r(3 + 2 * i), 1));
                i += 1;
            }
            (15, d, 1)
        }
        OP_SUM => {
            let m = rd_u8(ins, 3) as usize;
            let mut i = 0usize;
            while i < m {
                reads.push((r(4 + 2 * i), 1));
                i += 1;
            }
            (4 + 2 * m, d, 1)
        }
        OP_LINC => {
            let m = rd_u8(ins, 3) as usize;
            let mut i = 0usize;
            while i < m {
                reads.push((r(4 + LINC_TERM_BYTES * i), 1));
                i += 1;
            }
            (4 + LINC_TERM_BYTES * m, d, 1)
        }
        OP_LDCOL => (6, d, 1),
        OP_LDCOLS => (8, d, r(5)),
        OP_LDPUB | OP_LDCH => (5, d, 1),
        OP_LDCHS => (7, d, r(5)),
        OP_LDK | OP_ROWSEL => (7, d, 1),
        OP_EMIT | OP_EMITSUM => {
            reads.push((d, 1));
            (3, 0, 0)
        }
        OP_SELPROD => (5, d, 1usize << rd_u8(ins, 4)),
        OP_SELSUM => {
            let nl = rd_u8(b, air.set_at[rd_u8(ins, 3) as usize]) as u32;
            reads.push((r(4), 1usize << (n - nl)));
            reads.push((r(6), 1usize << nl));
            (8, d, 1)
        }
        OP_DOTS => {
            let m = rd_u8(ins, 3) as usize;
            let mut i = 0usize;
            while i < m {
                reads.push((r(6 + DOTS_TERM_BYTES * i), 1));
                i += 1;
            }
            (6 + DOTS_TERM_BYTES * m, d, rd_u8(ins, 4) as usize + rd_u8(ins, 5) as usize)
        }
        OP_POS2 => {
            reads.push((r(3), 24));
            reads.push((r(5), 24));
            reads.push((r(7), 24));
            reads.push((r(9), 3));
            reads.push((r(11), 1));
            reads.push((r(13), 16));
            (16, d, 7)
        }
        OP_LOGUP => {
            let tv = table_view(b, air.table_at[rd_u8(ins, 3) as usize]).ok();
            let (lanes, nl) = match tv {
                Some(t) => (t.n_lanes as usize, t.nl),
                None => (0, 0),
            };
            let k = rd_u8(ins, 4) as usize;
            reads.push((r(5), lanes));
            reads.push((r(7), 1usize << (n - nl)));
            reads.push((r(9), 1usize << nl));
            reads.push((r(11), 1));
            let mut j = 0usize;
            while j < k {
                reads.push((r(13 + 6 * j), 1));
                reads.push((r(15 + 6 * j), 1));
                reads.push((r(17 + 6 * j), 1));
                j += 1;
            }
            (13 + 6 * k, d, k)
        }
        OP_LANES => {
            let m = rd_u8(ins, 3) as usize;
            let mut i = 0usize;
            while i < m {
                reads.push((r(4 + LANES_TERM_BYTES * i), 1));
                i += 1;
            }
            (4 + LANES_TERM_BYTES * m, d, 1)
        }
        _ => (3, 0, 0),
    }
}

/// True when registers `x .. x + 2^len` carry the tags of `SELPROD first len`.
fn is_selprod_block(tag: &[Tag], x: usize, first: u32, len: u32) -> bool {
    let mut i = 0usize;
    while i < 1usize << len {
        if tag[x + i] != (Tag::SelProd { first: first as u8, len: len as u8, idx: i as u16 }) {
            return false;
        }
        i += 1;
    }
    true
}

/// Whether row `row` is in the row set at `at`.
/// The `hi` values `h < 2^10` with row `h * 2^nl + rl` in the row set at
/// `at`, as a bitmap.
fn set_his(b: &[u8], at: usize, rl: u32, his: &mut [u64; 16]) {
    *his = [0u64; 16];
    let n_groups = rd_u8(b, at + 1) as usize;
    let mut p = at + 2;
    let mut g = 0usize;
    while g < n_groups {
        let n_lo = rd_u8(b, p) as usize;
        let mut lo_in = false;
        let mut i = 0usize;
        while i < n_lo {
            if rd_u8(b, p + 1 + i) as u32 == rl {
                lo_in = true;
            }
            i += 1;
        }
        p += 1 + n_lo;
        let n_hi = rd_u16(b, p) as usize;
        if lo_in {
            let mut i = 0usize;
            while i < n_hi {
                let h = rd_u16(b, p + 2 + 2 * i) as usize;
                his[h >> 6] |= 1u64 << (h & 63);
                i += 1;
            }
        }
        p += 2 + 2 * n_hi;
        g += 1;
    }
}

#[allow(dead_code)]
fn set_contains(b: &[u8], at: usize, row: u32) -> bool {
    let nl = rd_u8(b, at) as u32;
    let (rh, rl) = (row >> nl, row & ((1u32 << nl) - 1));
    let n_groups = rd_u8(b, at + 1) as usize;
    let mut p = at + 2;
    let mut g = 0usize;
    while g < n_groups {
        let n_lo = rd_u8(b, p) as usize;
        let mut lo_in = false;
        let mut i = 0usize;
        while i < n_lo {
            if rd_u8(b, p + 1 + i) as u32 == rl {
                lo_in = true;
            }
            i += 1;
        }
        p += 1 + n_lo;
        let n_hi = rd_u16(b, p) as usize;
        let mut i = 0usize;
        while i < n_hi {
            if lo_in && rd_u16(b, p + 2 + 2 * i) as u32 == rh {
                return true;
            }
            i += 1;
        }
        p += 2 + 2 * n_hi;
        g += 1;
    }
    false
}

/// Rules S8, S9 and S10 (`AIR-FORMAT.md` section 5.1) on a description that
/// passed `validate` and S1 to S7 (so there is at most one table and one
/// `LOGUP`, with `k = 2`).
#[inline(never)]
pub fn scope_lanes(air: &Air) -> Result<(), Error> {
    let b = air.bytes;
    let n = air.log_rows;
    let mu_row = n + 5;
    let n_regs = air.n_regs as usize;
    let mut tag: Vec<Tag> = vec![Tag::Dirty; n_regs];
    tag[0] = Tag::Clean;
    tag[1] = Tag::Clean;
    let code = &b[air.code_at..air.code_end];
    let mut reads: Vec<(usize, usize)> = Vec::with_capacity(8);
    // Emitted lanes: count, and the tags of the last two.
    let mut n_emit = 0usize;
    let mut last = [Tag::Dirty; 2];
    // Index of the first emitted lane that is not clean.
    let mut first_dirty = usize::MAX;
    // Offsets of every instruction, for the S9 tail.
    let mut starts: Vec<usize> = Vec::with_capacity(air.n_instr as usize);
    // LOGUP operands (act, h1, h2) and the instruction index after it.
    let mut logup: Option<(usize, usize, usize, usize)> = None;
    let mut n_sum = 0usize;
    let mut pc = 0usize;
    while pc < code.len() {
        let ins = &code[pc..];
        starts.push(pc);
        let op = ins[0];
        let (len, d, outs) = regs_of(air, ins, &mut reads);
        let all_clean = |tag: &[Tag], reads: &[(usize, usize)]| {
            let mut i = 0usize;
            while i < reads.len() {
                let (x, m) = reads[i];
                let mut j = 0usize;
                while j < m {
                    if !tag[x + j].clean(air.n_base) {
                        return false;
                    }
                    j += 1;
                }
                i += 1;
            }
            true
        };
        match op {
            OP_LDCOL | OP_LDCOLS => {
                let c = rd_u16(ins, 3);
                let mut i = 0usize;
                while i < outs {
                    tag[d + i] = Tag::Col(c + i as u16);
                    i += 1;
                }
            }
            OP_LDCH | OP_LDCHS => {
                let c = rd_u16(ins, 3) as u32;
                let mut i = 0usize;
                while i < outs {
                    tag[d + i] = if c + i as u32 == mu_row { Tag::Mu } else { Tag::Dirty };
                    i += 1;
                }
            }
            OP_SELPROD => {
                let (first, l) = (rd_u8(ins, 3), rd_u8(ins, 4));
                let mut i = 0usize;
                while i < outs {
                    tag[d + i] = Tag::SelProd { first, len: l, idx: i as u16 };
                    i += 1;
                }
            }
            OP_SELSUM => {
                let set = rd_u8(ins, 3);
                let nl = rd_u8(b, air.set_at[set as usize]) as u32;
                let (hi, lo) = (rd_u16(ins, 4), rd_u16(ins, 6));
                // S10 (2): the blocks are the selector blocks of the set's split
                // when SELSUM runs.
                let sel = n - nl >= 1
                    && nl >= 1
                    && is_selprod_block(&tag, hi as usize, 0, n - nl)
                    && is_selprod_block(&tag, lo as usize, n - nl, nl);
                tag[d] = if !all_clean(&tag, &reads) {
                    Tag::Dirty
                } else if sel {
                    Tag::SelSum { set, hi, lo }
                } else {
                    Tag::Clean
                };
            }
            OP_LOGUP => {
                let tb = rd_u8(ins, 3) as usize;
                let tv = table_view(b, air.table_at[tb])?;
                let nl = tv.nl;
                let (z, hi, lo, act) = (rd_u16(ins, 5) as usize, rd_u16(ins, 7), rd_u16(ins, 9), rd_u16(ins, 11) as usize);
                // S10 (1): every register of both blocks still holds its
                // SELPROD output.
                if n - nl < 1
                    || nl < 1
                    || !is_selprod_block(&tag, hi as usize, 0, n - nl)
                    || !is_selprod_block(&tag, lo as usize, n - nl, nl)
                {
                    return Err(Error::ScopeSelectors);
                }
                let act_ok = act == 1
                    || match tag[act] {
                        Tag::SelSum { set, .. } => {
                            let at = air.set_at[set as usize];
                            let mut ok = rd_u8(b, at) as u32 == nl;
                            if ok {
                                // Entries come in (side, lo, block) order: one
                                // scan of the set per distinct lo run.
                                let mut cur_lo = u32::MAX;
                                let mut his = [0u64; 16];
                                for e in crate::air::table_entries(b, &tv) {
                                    if !ok {
                                        break;
                                    }
                                    if e.lo as u32 != cur_lo {
                                        cur_lo = e.lo as u32;
                                        set_his(b, at, cur_lo, &mut his);
                                    }
                                    ok = (his[(e.block >> 6) as usize] >> (e.block & 63)) & 1 == 1;
                                }
                            }
                            ok
                        }
                        _ => false,
                    };
                if !act_ok {
                    return Err(Error::ScopeSelectors);
                }
                let mut i = 0usize;
                while i < tv.n_lanes as usize {
                    if !tag[z + i].clean(air.n_base) {
                        return Err(Error::ScopeSelectors);
                    }
                    i += 1;
                }
                let h1 = rd_u16(ins, 17) as usize;
                let h2 = rd_u16(ins, 23) as usize;
                let mut j = 0usize;
                while j < outs {
                    tag[d + j] = Tag::Logup(j as u8);
                    j += 1;
                }
                logup = Some((act, h1, h2, starts.len()));
            }
            OP_EMIT => {
                let t = tag[rd_u16(ins, 1) as usize];
                last[0] = last[1];
                last[1] = t;
                n_emit += 1;
                if !t.clean(air.n_base) && air.n_tables == 0 {
                    return Err(Error::ScopeLanes);
                }
                if !t.clean(air.n_base) && first_dirty == usize::MAX {
                    first_dirty = n_emit - 1;
                }
            }
            OP_EMITSUM => {
                n_sum += 1;
            }
            _ => {
                let v = if all_clean(&tag, &reads) { Tag::Clean } else { Tag::Dirty };
                let mut i = 0usize;
                while i < outs {
                    tag[d + i] = v;
                    i += 1;
                }
            }
        }
        pc += len;
    }
    // S8.
    if air.n_tables == 1 && (n_emit < 2 || first_dirty < n_emit - 2 || last[0] != Tag::Logup(0) || last[1] != Tag::Logup(1)) {
        return Err(Error::ScopeLanes);
    }
    // S9.
    if air.n_tables == 0 {
        if n_sum != 0 {
            return Err(Error::ScopeSums);
        }
        return Ok(());
    }
    let (act, h1, h2, after) = match logup {
        Some(x) => x,
        None => return Err(Error::ScopeSums),
    };
    let k = starts.len();
    if n_sum != 1 || k < 7 || after > k - 7 {
        return Err(Error::ScopeSums);
    }
    let at = |i: usize| &code[starts[k - 7 + i]..];
    let r = |i: usize, o: usize| rd_u16(at(i), o) as usize;
    let ops = [OP_LDCH, OP_SQR, OP_SUB, OP_FMA, OP_FMA, OP_MUL, OP_EMITSUM];
    let mut i = 0usize;
    while i < 7 {
        if at(i)[0] != ops[i] {
            return Err(Error::ScopeSums);
        }
        i += 1;
    }
    // LDCH m; SQR m2 m; SUB na 1 act; FMA c m2 na m; FMA hc m2 h2 h1; MUL s c hc; EMITSUM s.
    let (m, m2, na, c, hc, sreg) = (r(0, 1), r(1, 1), r(2, 1), r(3, 1), r(4, 1), r(5, 1));
    let shape = r(0, 3) as u32 == mu_row
        && r(1, 3) == m
        && r(2, 3) == 1
        && r(2, 5) == act
        && r(3, 3) == m2
        && r(3, 5) == na
        && r(3, 7) == m
        && r(4, 3) == m2
        && r(4, 5) == h2
        && r(4, 7) == h1
        && r(5, 3) == c
        && r(5, 5) == hc
        && r(6, 1) == sreg;
    let distinct = [act, h1, h2].iter().all(|&x| x != m && x != m2 && x != na && x != c && x != hc)
        && m2 != m
        && na != m
        && na != m2
        && c != m2
        && hc != c;
    if !shape || !distinct {
        return Err(Error::ScopeSums);
    }
    // No instruction between LOGUP and the tail writes act, h1 or h2.
    let mut i = after;
    while i < k - 7 {
        let ins = &code[starts[i]..];
        let (_, d, outs) = regs_of(air, ins, &mut reads);
        if [act, h1, h2].iter().any(|&x| x >= d && x < d + outs) {
            return Err(Error::ScopeSums);
        }
        i += 1;
    }
    Ok(())
}
