//! Registration checks (`AIR-FORMAT.md` section 5.1): `validate`
//! (rules 1 to 13, plus S11 and S12), then the static rules S1 to S10 of the
//! Lean interface (`proofs/v2/starkgen/AIR-LEAN-INTERFACE.md` section 3), then
//! rule 14, `config_ok128`. A description that passes `validate` but not these
//! rules is valid for interpretation only. Prefix gating needs a Lean refinement.

use crate::air::{table_view, view, Air, Error, TableView};
use crate::format::*;
use crate::interface::config_params;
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

/// Validate a description (rules 1 to 13, with S11 and S12 inside `validate`)
/// and check the registration rules S1 to S10, the Solana `VERIFY` public-input
/// buffer cap (`MAX_PUBLIC_INPUT_BYTES = 10,239`), and rule 14 (`config_ok128`).
pub fn register(bytes: &[u8]) -> Result<Info, Error> {
    let info = validate(bytes)?;
    let air = view(bytes)?;
    if crate::air::public_buffer_len(&air) > MAX_PUBLIC_INPUT_BYTES {
        return Err(Error::PublicTypes);
    }
    scope(&air)?;
    scope_lanes(&air)?;
    if !config_ok128(&air) {
        return Err(Error::Security);
    }
    Ok(info)
}

/// Rule S12 (`s12` in `StarkGen/Bytecode/Checks.lean`), also enforced by [`validate`].
pub fn scope_domains(air: &Air) -> Result<(), Error> {
    crate::validate::check_scope_domains_air(air)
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

/// Rule 14: the per-submission 128-bit registration test (`fits128Int` of
/// `StarkGen/FiatShamir/Discharge/FitsInteger.lean` together with `derive`,
/// `config_wf`, and `ok128::side`), computed exactly in integers.
///
/// Evaluated in separate `#[inline(never)]` helpers so that every sBPF stack
/// frame stays well below 4,096 bytes.
#[inline(never)]
pub fn config_ok128(air: &Air) -> bool {
    match derive(air) {
        Some(c) => wf_side(&c) && fits128_air(air, &c),
        None => false,
    }
}

#[inline(never)]
fn derive(air: &Air) -> Option<alloc::boxed::Box<ok128::ModelConfig>> {
    match ok128::derive(&model_params(air)) {
        Some(c) => Some(alloc::boxed::Box::new(c)),
        None => None,
    }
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
fn fits128_air(air: &Air, c: &ok128::ModelConfig) -> bool {
    let pr = air.sec_start[SEC_PROTOCOL];
    let b = air.bytes;
    let query_blocks = rd_u8(b, pr + 2) as u32;
    let ood_max_attempts = rd_u8(b, pr + 6) as u32;
    let slot_nodes = [
        rd_u16(b, pr + 17) as u32,
        rd_u16(b, pr + 19) as u32,
        rd_u16(b, pr + 21) as u32,
    ];
    ok128::fits128(c, ood_max_attempts, query_blocks, slot_nodes)
}

fn read_identity_openings(b: &[u8], sh: usize, n_open: usize) -> [bool; MAX_OPEN] {
    let limit = if n_open < MAX_OPEN { n_open } else { MAX_OPEN };
    let mut id = [true; MAX_OPEN];
    let at = sh + SHAPE_FIXED;
    let mut o = 0usize;
    while o < limit {
        let kind = rd_u8(b, at + 5 * o);
        id[o] = kind != OPEN_SUCCESSOR && kind != OPEN_XOR;
        o += 1;
    }
    id
}

#[derive(Clone, Copy)]
struct ScopeMeta {
    n_base: u32,
    n_c2: u32,
    n_regs: u32,
    table_at: [usize; MAX_TABLES as usize],
    is_current: [bool; MAX_OPEN],
}

fn fill_prov(prov: &mut [u32], d: usize, count: usize, val: u32) {
    let mut i = 0usize;
    while i < count {
        prov[d + i] = val;
        i += 1;
    }
}

fn fill_prov_seq(prov: &mut [u32], d: usize, count: usize, kind: u32, start: u32) {
    let mut i = 0usize;
    while i < count {
        prov[d + i] = kind | (start + i as u32);
        i += 1;
    }
}

fn scope_check_logup_windows(prov: &[u32], z: usize, n_lanes: usize, n_base: u32) -> bool {
    let mut ok = true;
    let mut i = 0usize;
    while i < n_lanes && ok {
        let p = prov[z + i];
        if p & PROV_KIND != PROV_COL || p & PROV_VAL >= n_base {
            ok = false;
        }
        i += 1;
    }
    ok
}

fn scope_check_logup_reps(
    ins: &[u8],
    prov: &[u32],
    k: usize,
    n_base: u32,
    n_c2: u32,
) -> Result<(), Error> {
    let mut err: Option<Error> = None;
    let mut j = 0usize;
    while j < k && err.is_none() {
        let at = 13 + 6 * j;
        if prov[rd_u16(ins, at) as usize] != PROV_CH | (2 * j as u32)
            || prov[rd_u16(ins, at + 2) as usize] != PROV_CH | (2 * j as u32 + 1)
        {
            err = Some(Error::ScopeChallenges);
        } else {
            let h = prov[rd_u16(ins, at + 4) as usize];
            let hc = h & PROV_VAL;
            if h & PROV_KIND != PROV_COL || hc < n_base || hc >= n_base + n_c2 {
                err = Some(Error::ScopeCopy);
            }
        }
        j += 1;
    }
    match err {
        Some(e) => Err(e),
        None => Ok(()),
    }
}

fn scope_step_logup(
    b: &[u8],
    m: &ScopeMeta,
    ins: &[u8],
    d: usize,
    prov: &mut [u32],
    n_logup: &mut u32,
) -> Result<usize, Error> {
    *n_logup += 1;
    let k = rd_u8(ins, 4) as usize;
    if *n_logup > 1 || k != 2 {
        return Err(Error::ScopeCopy);
    }
    let tv = table_view(b, m.table_at[rd_u8(ins, 3) as usize])?;
    let z = rd_u16(ins, 5) as usize;
    if !scope_check_logup_windows(prov, z, tv.n_lanes as usize, m.n_base) {
        return Err(Error::ScopeCopy);
    }
    scope_check_logup_reps(ins, prov, k, m.n_base, m.n_c2)?;
    fill_prov_seq(prov, d, k, PROV_LOGUP, 0);
    Ok(13 + 6 * k)
}

fn scope_step_instr(
    b: &[u8],
    m: &ScopeMeta,
    ins: &[u8],
    prov: &mut [u32],
    n_logup: &mut u32,
    logup_emitted: &mut [bool; 2],
) -> Result<usize, Error> {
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
        OP_DOTS => (
            6 + DOTS_TERM_BYTES * rd_u8(ins, 3) as usize,
            rd_u8(ins, 4) as usize + rd_u8(ins, 5) as usize,
        ),
        OP_POS2 => (16, 7),
        OP_LANES => (4 + LANES_TERM_BYTES * rd_u8(ins, 3) as usize, 1),
        OP_EMIT | OP_EMITSUM => (3, 0),
        OP_LDCOL | OP_LDCOLS | OP_LDCH | OP_LDCHS | OP_LOGUP => (0, 0),
        _ => return Err(Error::Opcode),
    };
    match op {
        OP_LDCOL | OP_LDCOLS => {
            let (col, count, open, l) = if op == OP_LDCOL {
                (rd_u16(ins, 3) as u32, 1usize, rd_u8(ins, 5) as usize, 6usize)
            } else {
                (
                    rd_u16(ins, 3) as u32,
                    rd_u16(ins, 5) as usize,
                    rd_u8(ins, 7) as usize,
                    8usize,
                )
            };
            if m.is_current[open] {
                fill_prov_seq(prov, d, count, PROV_COL, col);
            } else {
                fill_prov(prov, d, count, PROV_OTHER);
            }
            Ok(l)
        }
        OP_LDCH | OP_LDCHS => {
            let (i0, count, l) = if op == OP_LDCH {
                (rd_u16(ins, 3) as u32, 1usize, 5usize)
            } else {
                (rd_u16(ins, 3) as u32, rd_u16(ins, 5) as usize, 7usize)
            };
            fill_prov_seq(prov, d, count, PROV_CH, i0);
            Ok(l)
        }
        OP_LOGUP => scope_step_logup(b, m, ins, d, prov, n_logup),
        OP_EMIT => {
            let p = prov[d];
            if p & PROV_KIND == PROV_LOGUP {
                logup_emitted[(p & PROV_VAL) as usize] = true;
            }
            Ok(len)
        }
        _ => {
            fill_prov(prov, d, outs, PROV_OTHER);
            Ok(len)
        }
    }
}

fn scope_walk_program(
    b: &[u8],
    m: &ScopeMeta,
    code: &[u8],
) -> Result<(u32, [bool; 2]), Error> {
    let mut prov: Vec<u32> = vec![PROV_OTHER; m.n_regs as usize];
    let mut pc_i = 0usize;
    let mut n_logup = 0u32;
    let mut logup_emitted = [false; 2];
    let mut err: Option<Error> = None;
    while pc_i < code.len() && err.is_none() {
        match scope_step_instr(b, m, &code[pc_i..], &mut prov, &mut n_logup, &mut logup_emitted) {
            Ok(step_len) => {
                pc_i += step_len;
            }
            Err(e) => {
                err = Some(e);
            }
        }
    }
    match err {
        Some(e) => Err(e),
        None => Ok((n_logup, logup_emitted)),
    }
}

fn pack_pair_key(tag: u32, prod: bool, cond: u8, cond_pub: u16) -> u64 {
    ((tag as u64) << 25)
        | ((prod as u64) << 24)
        | ((cond as u64) << 16)
        | (cond_pub as u64)
}

fn hoare_loop(a: &mut [u64], pivot: u64, mut i: usize, mut j: usize) -> usize {
    let mut done = false;
    let mut split = i;
    while !done {
        let ai = a[i];
        if ai < pivot {
            i += 1;
        } else {
            let aj = a[j];
            if aj > pivot {
                j -= 1;
            } else if i >= j {
                split = j;
                done = true;
            } else {
                a[i] = aj;
                a[j] = ai;
                i += 1;
                j -= 1;
            }
        }
    }
    split
}

fn hoare_partition(a: &mut [u64], lo: usize, hi: usize) -> usize {
    let mid = lo + (hi - lo) / 2;
    if a[mid] < a[lo] {
        let t = a[lo];
        a[lo] = a[mid];
        a[mid] = t;
    }
    if a[hi] < a[lo] {
        let t = a[lo];
        a[lo] = a[hi];
        a[hi] = t;
    }
    if a[hi] < a[mid] {
        let t = a[mid];
        a[mid] = a[hi];
        a[hi] = t;
    }
    let pivot = a[mid];
    hoare_loop(a, pivot, lo, hi)
}

fn insert_at_loop(a: &mut [u64], val: u64, mut j: usize) {
    let mut done = false;
    while !done {
        if j > 0 {
            let prev = a[j - 1];
            if prev > val {
                a[j] = prev;
                j -= 1;
            } else {
                a[j] = val;
                done = true;
            }
        } else {
            a[j] = val;
            done = true;
        }
    }
}

fn insert_at(a: &mut [u64], i: usize) {
    let val = a[i];
    insert_at_loop(a, val, i);
}

fn insertion_sort_u64(a: &mut [u64]) {
    let n = a.len();
    let mut i = 1usize;
    while i < n {
        if a[i - 1] > a[i] {
            insert_at(a, i);
        }
        i += 1;
    }
}

fn sort_u64(a: &mut [u64]) {
    let n = a.len();
    if n < 2 {
        return;
    }
    if n > 16 {
        let mut lo_st = [0usize; 32];
        let mut hi_st = [0usize; 32];
        lo_st[0] = 0;
        hi_st[0] = n - 1;
        let mut top = 1usize;
        while top > 0 {
            top -= 1;
            let lo = lo_st[top];
            let hi = hi_st[top];
            if hi - lo >= 16 {
                let p = hoare_partition(a, lo, hi);
                let left_len = p - lo;
                let right_len = hi - (p + 1);
                if left_len >= right_len {
                    if left_len >= 16 {
                        lo_st[top] = lo;
                        hi_st[top] = p;
                        top += 1;
                    }
                    if right_len >= 16 {
                        lo_st[top] = p + 1;
                        hi_st[top] = hi;
                        top += 1;
                    }
                } else {
                    if right_len >= 16 {
                        lo_st[top] = p + 1;
                        hi_st[top] = hi;
                        top += 1;
                    }
                    if left_len >= 16 {
                        lo_st[top] = lo;
                        hi_st[top] = p;
                        top += 1;
                    }
                }
            }
        }
    }
    insertion_sort_u64(a);
}

fn scope_check_table_pairs(b: &[u8], table_at: usize) -> Result<(), Error> {
    let tv = table_view(b, table_at)?;
    let entries = crate::air::table_entries(b, &tv);
    let mut e: Vec<u64> = Vec::with_capacity(tv.n_entries as usize);
    let mut i = 0usize;
    while i < entries.len() {
        let x = entries[i];
        e.push(pack_pair_key(
            x.tag_delta,
            (x.side as u32) < tv.n_p,
            x.cond,
            x.cond_pub,
        ));
        i += 1;
    }
    sort_u64(&mut e);
    if e.len() % 2 != 0 {
        return Err(Error::ScopeCopy);
    }
    let mut err: Option<Error> = None;
    let mut j = 0usize;
    while j < e.len() && err.is_none() {
        let c = e[j];
        let p = e[j + 1];
        let c_tag = c >> 25;
        let p_tag = p >> 25;
        let c_prod = ((c >> 24) & 1) != 0;
        let p_prod = ((p >> 24) & 1) != 0;
        if c_tag != p_tag
            || c_prod
            || !p_prod
            || (j + 2 < e.len() && (e[j + 2] >> 25) == p_tag)
        {
            err = Some(Error::ScopeCopy);
        } else if (c & 0x00ff_ffff) != (p & 0x00ff_ffff) {
            err = Some(Error::ScopeConditions);
        }
        j += 2;
    }
    match err {
        Some(e) => Err(e),
        None => Ok(()),
    }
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
    let meta = ScopeMeta {
        n_base: air.n_base,
        n_c2: air.n_c2,
        n_regs: air.n_regs,
        table_at: air.table_at,
        is_current: read_identity_openings(b, air.sec_start[SEC_SHAPE], air.n_open as usize),
    };
    let code = &b[air.code_at..air.code_end];
    let (n_logup, logup_emitted) = scope_walk_program(b, &meta, code)?;
    if air.n_tables == 1 && (n_logup != 1 || !logup_emitted[0] || !logup_emitted[1]) {
        return Err(Error::ScopeCopy);
    }
    // S4 pairing and S5 conditions.
    if air.n_tables == 1 {
        scope_check_table_pairs(b, air.table_at[0])?;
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
#[derive(Clone, Copy, PartialEq, Eq)]
enum Tag {
    /// Depends only on base columns, public inputs, constants, row selectors
    /// and the sumcheck point.
    Clean,
    /// Output `idx` of `SELPROD first len`.
    SelProd { first: u8, len: u8, idx: u16 },
    /// `SELSUM` of row set `set` whose `hi`, `lo` blocks were, when it ran,
    /// exactly the two `SELPROD` blocks of the set's split.
    SelSum { set: u8, hi: u16, lo: u16 },
    /// Column `col` at an opening (`identity` is true iff the opening is `RowOffset::Current`).
    Col { col: u16, identity: bool },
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
            Tag::Col { col, .. } => (col as u32) < n_base,
            _ => false,
        }
    }
}

fn push_strided_reads(
    ins: &[u8],
    start: usize,
    stride: usize,
    count: usize,
    reads: &mut Vec<(usize, usize)>,
) {
    let mut i = 0usize;
    while i < count {
        reads.push((rd_u16(ins, start + stride * i) as usize, 1));
        i += 1;
    }
}

fn push_logup_rep_reads(ins: &[u8], k: usize, reads: &mut Vec<(usize, usize)>) {
    let mut j = 0usize;
    while j < k {
        reads.push((rd_u16(ins, 13 + 6 * j) as usize, 1));
        reads.push((rd_u16(ins, 15 + 6 * j) as usize, 1));
        reads.push((rd_u16(ins, 17 + 6 * j) as usize, 1));
        j += 1;
    }
}

/// Instruction length, output block `(d, count)` and input blocks of one
/// instruction (the `reads` and `writes` of the Lean model).
fn regs_of_raw(
    b: &[u8],
    n: u32,
    set_at: &[usize; MAX_ROWSETS as usize],
    table_at: &[usize; MAX_TABLES as usize],
    ins: &[u8],
    reads: &mut Vec<(usize, usize)>,
) -> (usize, usize, usize) {
    let op = ins[0];
    let d = rd_u16(ins, 1) as usize;
    reads.clear();
    match op {
        OP_ADD | OP_SUB | OP_MUL => {
            reads.push((rd_u16(ins, 3) as usize, 1));
            reads.push((rd_u16(ins, 5) as usize, 1));
            (7, d, 1)
        }
        OP_SQR | OP_SQSUB => {
            reads.push((rd_u16(ins, 3) as usize, 1));
            (5, d, 1)
        }
        OP_MULC | OP_ADDC => {
            reads.push((rd_u16(ins, 3) as usize, 1));
            (9, d, 1)
        }
        OP_MULP => {
            reads.push((rd_u16(ins, 3) as usize, 1));
            (7, d, 1)
        }
        OP_FMA => {
            reads.push((rd_u16(ins, 3) as usize, 1));
            reads.push((rd_u16(ins, 5) as usize, 1));
            reads.push((rd_u16(ins, 7) as usize, 1));
            (9, d, 1)
        }
        OP_SEL => {
            reads.push((rd_u16(ins, 5) as usize, 1));
            reads.push((rd_u16(ins, 7) as usize, 1));
            (9, d, 1)
        }
        OP_PACK4 => {
            push_strided_reads(ins, 3, 2, 4, reads);
            (11, d, 1)
        }
        OP_PMA => {
            push_strided_reads(ins, 3, 2, 6, reads);
            (15, d, 1)
        }
        OP_SUM => {
            let m = rd_u8(ins, 3) as usize;
            push_strided_reads(ins, 4, 2, m, reads);
            (4 + 2 * m, d, 1)
        }
        OP_LINC => {
            let m = rd_u8(ins, 3) as usize;
            push_strided_reads(ins, 4, LINC_TERM_BYTES, m, reads);
            (4 + LINC_TERM_BYTES * m, d, 1)
        }
        OP_LDCOL => (6, d, 1),
        OP_LDCOLS => (8, d, rd_u16(ins, 5) as usize),
        OP_LDPUB | OP_LDCH => (5, d, 1),
        OP_LDCHS => (7, d, rd_u16(ins, 5) as usize),
        OP_LDK | OP_ROWSEL => (7, d, 1),
        OP_EMIT | OP_EMITSUM => {
            reads.push((d, 1));
            (3, 0, 0)
        }
        OP_SELPROD => (5, d, 1usize << rd_u8(ins, 4)),
        OP_SELSUM => {
            let nl = rd_u8(b, set_at[rd_u8(ins, 3) as usize]) as u32;
            reads.push((rd_u16(ins, 4) as usize, 1usize << (n - nl)));
            reads.push((rd_u16(ins, 6) as usize, 1usize << nl));
            (8, d, 1)
        }
        OP_DOTS => {
            let m = rd_u8(ins, 3) as usize;
            push_strided_reads(ins, 6, DOTS_TERM_BYTES, m, reads);
            (
                6 + DOTS_TERM_BYTES * m,
                d,
                rd_u8(ins, 4) as usize + rd_u8(ins, 5) as usize,
            )
        }
        OP_POS2 => {
            reads.push((rd_u16(ins, 3) as usize, 24));
            reads.push((rd_u16(ins, 5) as usize, 24));
            reads.push((rd_u16(ins, 7) as usize, 24));
            reads.push((rd_u16(ins, 9) as usize, 3));
            reads.push((rd_u16(ins, 11) as usize, 1));
            reads.push((rd_u16(ins, 13) as usize, 16));
            (16, d, 7)
        }
        OP_LOGUP => {
            let (lanes, nl) = match table_view(b, table_at[rd_u8(ins, 3) as usize]) {
                Ok(t) => (t.n_lanes as usize, t.nl),
                Err(_) => (0, 0),
            };
            let k = rd_u8(ins, 4) as usize;
            reads.push((rd_u16(ins, 5) as usize, lanes));
            reads.push((rd_u16(ins, 7) as usize, 1usize << (n - nl)));
            reads.push((rd_u16(ins, 9) as usize, 1usize << nl));
            reads.push((rd_u16(ins, 11) as usize, 1));
            push_logup_rep_reads(ins, k, reads);
            (13 + 6 * k, d, k)
        }
        OP_LANES => {
            let m = rd_u8(ins, 3) as usize;
            push_strided_reads(ins, 4, LANES_TERM_BYTES, m, reads);
            (4 + LANES_TERM_BYTES * m, d, 1)
        }
        _ => (3, 0, 0),
    }
}

/// True when registers `x .. x + 2^len` carry the tags of `SELPROD first len`.
fn is_selprod_block(tag: &[Tag], x: usize, first: u32, len: u32) -> bool {
    let limit = 1usize << len;
    let mut ok = true;
    let mut i = 0usize;
    while i < limit && ok {
        if tag[x + i] != (Tag::SelProd { first: first as u8, len: len as u8, idx: i as u16 }) {
            ok = false;
        }
        i += 1;
    }
    ok
}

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
fn set_group_has_lo(b: &[u8], p: usize, n_lo: usize, rl: u32) -> bool {
    let mut found = false;
    let mut i = 0usize;
    while i < n_lo {
        if rd_u8(b, p + i) as u32 == rl {
            found = true;
        }
        i += 1;
    }
    found
}

#[allow(dead_code)]
fn set_group_has_hi(b: &[u8], p: usize, n_hi: usize, rh: u32) -> bool {
    let mut found = false;
    let mut i = 0usize;
    while i < n_hi {
        if rd_u16(b, p + 2 * i) as u32 == rh {
            found = true;
        }
        i += 1;
    }
    found
}

#[allow(dead_code)]
fn set_contains(b: &[u8], at: usize, row: u32) -> bool {
    let nl = rd_u8(b, at) as u32;
    let (rh, rl) = (row >> nl, row & ((1u32 << nl) - 1));
    let n_groups = rd_u8(b, at + 1) as usize;
    let mut p = at + 2;
    let mut g = 0usize;
    let mut found = false;
    while g < n_groups {
        let n_lo = rd_u8(b, p) as usize;
        let lo_in = set_group_has_lo(b, p + 1, n_lo, rl);
        p += 1 + n_lo;
        let n_hi = rd_u16(b, p) as usize;
        if lo_in && set_group_has_hi(b, p + 2, n_hi, rh) {
            found = true;
        }
        p += 2 + 2 * n_hi;
        g += 1;
    }
    found
}

#[derive(Clone, Copy)]
struct LanesMeta {
    log_rows: u32,
    mu_row: u32,
    n_base: u32,
    n_c2: u32,
    n_tables: u32,
    set_at: [usize; MAX_ROWSETS as usize],
    table_at: [usize; MAX_TABLES as usize],
    is_current: [bool; MAX_OPEN],
}

struct LanesState {
    tag: Vec<Tag>,
    reads: Vec<(usize, usize)>,
    starts: Vec<usize>,
    n_emit: usize,
    last0: Tag,
    last1: Tag,
    first_dirty: usize,
    n_sum: usize,
    has_logup: bool,
    logup_act: usize,
    logup_h1: usize,
    logup_h2: usize,
    logup_h1_col: Option<u16>,
    logup_h2_col: Option<u16>,
    logup_after: usize,
}

fn block_clean(tag: &[Tag], x: usize, m: usize, n_base: u32) -> bool {
    let mut ok = true;
    let mut j = 0usize;
    while j < m && ok {
        if !tag[x + j].clean(n_base) {
            ok = false;
        }
        j += 1;
    }
    ok
}

fn all_reads_clean(tag: &[Tag], reads: &[(usize, usize)], n_base: u32) -> bool {
    let mut ok = true;
    let mut i = 0usize;
    while i < reads.len() && ok {
        let (x, m) = reads[i];
        if !block_clean(tag, x, m, n_base) {
            ok = false;
        }
        i += 1;
    }
    ok
}

fn helper_col_of(t: Tag, n_base: u32, n_c2: u32) -> Option<u16> {
    match t {
        Tag::Col { col, identity: true }
            if (col as u32) >= n_base && (col as u32) < n_base + n_c2 =>
        {
            Some(col)
        }
        _ => None,
    }
}

fn fill_tag(tag: &mut [Tag], d: usize, outs: usize, v: Tag) {
    let mut i = 0usize;
    while i < outs {
        tag[d + i] = v;
        i += 1;
    }
}

fn fill_tag_col(tag: &mut [Tag], d: usize, outs: usize, c: u16, identity: bool) {
    let mut i = 0usize;
    while i < outs {
        tag[d + i] = Tag::Col { col: c + i as u16, identity };
        i += 1;
    }
}

fn fill_tag_ch(tag: &mut [Tag], d: usize, outs: usize, c: u32, mu_row: u32) {
    let mut i = 0usize;
    while i < outs {
        tag[d + i] = if c + i as u32 == mu_row { Tag::Mu } else { Tag::Dirty };
        i += 1;
    }
}

fn fill_tag_selprod(tag: &mut [Tag], d: usize, outs: usize, first: u8, l: u8) {
    let mut i = 0usize;
    while i < outs {
        tag[d + i] = Tag::SelProd { first, len: l, idx: i as u16 };
        i += 1;
    }
}

fn fill_tag_logup(tag: &mut [Tag], d: usize, outs: usize) {
    let mut j = 0usize;
    while j < outs {
        tag[d + j] = Tag::Logup(j as u8);
        j += 1;
    }
}

fn check_logup_act_set(b: &[u8], at: usize, tv: &TableView) -> bool {
    let mut ok = rd_u8(b, at) as u32 == tv.nl;
    if ok {
        let entries = crate::air::table_entries(b, tv);
        let mut cur_lo = u32::MAX;
        let mut his = [0u64; 16];
        let mut i = 0usize;
        while i < entries.len() && ok {
            let e = entries[i];
            if e.lo as u32 != cur_lo {
                cur_lo = e.lo as u32;
                set_his(b, at, cur_lo, &mut his);
            }
            ok = (his[(e.block >> 6) as usize] >> (e.block & 63)) & 1 == 1;
            i += 1;
        }
    }
    ok
}

fn scope_lanes_step_logup(
    b: &[u8],
    m: &LanesMeta,
    ins: &[u8],
    d: usize,
    outs: usize,
    st: &mut LanesState,
) -> Result<(), Error> {
    let tb = rd_u8(ins, 3) as usize;
    let tv = table_view(b, m.table_at[tb])?;
    let nl = tv.nl;
    let (z, hi, lo, act) = (
        rd_u16(ins, 5) as usize,
        rd_u16(ins, 7),
        rd_u16(ins, 9),
        rd_u16(ins, 11) as usize,
    );
    if m.log_rows - nl < 1
        || nl < 1
        || !is_selprod_block(&st.tag, hi as usize, 0, m.log_rows - nl)
        || !is_selprod_block(&st.tag, lo as usize, m.log_rows - nl, nl)
    {
        return Err(Error::ScopeSelectors);
    }
    let act_ok = act == 1
        || match st.tag[act] {
            Tag::SelSum { set, .. } => check_logup_act_set(b, m.set_at[set as usize], &tv),
            _ => false,
        };
    if !act_ok {
        return Err(Error::ScopeSelectors);
    }
    if !block_clean(&st.tag, z, tv.n_lanes as usize, m.n_base) {
        return Err(Error::ScopeSelectors);
    }
    let h1 = rd_u16(ins, 17) as usize;
    let h2 = rd_u16(ins, 23) as usize;
    let h1_col = helper_col_of(st.tag[h1], m.n_base, m.n_c2);
    let h2_col = helper_col_of(st.tag[h2], m.n_base, m.n_c2);
    fill_tag_logup(&mut st.tag, d, outs);
    st.has_logup = true;
    st.logup_act = act;
    st.logup_h1 = h1;
    st.logup_h2 = h2;
    st.logup_h1_col = h1_col;
    st.logup_h2_col = h2_col;
    st.logup_after = st.starts.len();
    Ok(())
}

fn scope_lanes_step(
    b: &[u8],
    m: &LanesMeta,
    ins: &[u8],
    st: &mut LanesState,
) -> Result<usize, Error> {
    let op = ins[0];
    let (len, d, outs) = regs_of_raw(b, m.log_rows, &m.set_at, &m.table_at, ins, &mut st.reads);
    match op {
        OP_LDCOL | OP_LDCOLS => {
            let c = rd_u16(ins, 3);
            let open = if op == OP_LDCOL {
                rd_u8(ins, 5) as usize
            } else {
                rd_u8(ins, 7) as usize
            };
            fill_tag_col(&mut st.tag, d, outs, c, m.is_current[open]);
        }
        OP_LDCH | OP_LDCHS => {
            let c = rd_u16(ins, 3) as u32;
            fill_tag_ch(&mut st.tag, d, outs, c, m.mu_row);
        }
        OP_SELPROD => {
            let (first, l) = (rd_u8(ins, 3), rd_u8(ins, 4));
            fill_tag_selprod(&mut st.tag, d, outs, first, l);
        }
        OP_SELSUM => {
            let set = rd_u8(ins, 3);
            let nl = rd_u8(b, m.set_at[set as usize]) as u32;
            let (hi, lo) = (rd_u16(ins, 4), rd_u16(ins, 6));
            let sel = m.log_rows - nl >= 1
                && nl >= 1
                && is_selprod_block(&st.tag, hi as usize, 0, m.log_rows - nl)
                && is_selprod_block(&st.tag, lo as usize, m.log_rows - nl, nl);
            st.tag[d] = if !all_reads_clean(&st.tag, &st.reads, m.n_base) {
                Tag::Dirty
            } else if sel {
                Tag::SelSum { set, hi, lo }
            } else {
                Tag::Clean
            };
        }
        OP_LOGUP => {
            scope_lanes_step_logup(b, m, ins, d, outs, st)?;
        }
        OP_EMIT => {
            let t = st.tag[rd_u16(ins, 1) as usize];
            st.last0 = st.last1;
            st.last1 = t;
            st.n_emit += 1;
            if !t.clean(m.n_base) && m.n_tables == 0 {
                return Err(Error::ScopeLanes);
            }
            if !t.clean(m.n_base) && st.first_dirty == usize::MAX {
                st.first_dirty = st.n_emit - 1;
            }
        }
        OP_EMITSUM => {
            st.n_sum += 1;
        }
        _ => {
            let v = if all_reads_clean(&st.tag, &st.reads, m.n_base) {
                Tag::Clean
            } else {
                Tag::Dirty
            };
            fill_tag(&mut st.tag, d, outs, v);
        }
    }
    Ok(len)
}

fn scope_lanes_walk(
    b: &[u8],
    m: &LanesMeta,
    code: &[u8],
    st: &mut LanesState,
) -> Result<(), Error> {
    let mut pc = 0usize;
    let mut err: Option<Error> = None;
    while pc < code.len() && err.is_none() {
        st.starts.push(pc);
        match scope_lanes_step(b, m, &code[pc..], st) {
            Ok(step_len) => {
                pc += step_len;
            }
            Err(e) => {
                err = Some(e);
            }
        }
    }
    match err {
        Some(e) => Err(e),
        None => Ok(()),
    }
}

fn tail_reg(code: &[u8], starts: &[usize], base: usize, i: usize, o: usize) -> usize {
    rd_u16(&code[starts[base + i]..], o) as usize
}

fn check_s9_tail_ops(code: &[u8], starts: &[usize], base: usize) -> bool {
    code[starts[base]] == OP_LDCH
        && code[starts[base + 1]] == OP_SQR
        && code[starts[base + 2]] == OP_SUB
        && code[starts[base + 3]] == OP_FMA
        && code[starts[base + 4]] == OP_FMA
        && code[starts[base + 5]] == OP_MUL
        && code[starts[base + 6]] == OP_EMITSUM
}

fn not_in_tail(x: usize, m: usize, m2: usize, na: usize, c: usize, hc: usize) -> bool {
    x != m && x != m2 && x != na && x != c && x != hc
}

fn check_s9_tail(
    code: &[u8],
    starts: &[usize],
    base: usize,
    mu_row: u32,
    act: usize,
    h1: usize,
    h2: usize,
) -> bool {
    if !check_s9_tail_ops(code, starts, base) {
        return false;
    }
    let m = tail_reg(code, starts, base, 0, 1);
    let m2 = tail_reg(code, starts, base, 1, 1);
    let na = tail_reg(code, starts, base, 2, 1);
    let c = tail_reg(code, starts, base, 3, 1);
    let hc = tail_reg(code, starts, base, 4, 1);
    let sreg = tail_reg(code, starts, base, 5, 1);
    let shape = tail_reg(code, starts, base, 0, 3) as u32 == mu_row
        && tail_reg(code, starts, base, 1, 3) == m
        && tail_reg(code, starts, base, 2, 3) == 1
        && tail_reg(code, starts, base, 2, 5) == act
        && tail_reg(code, starts, base, 3, 3) == m2
        && tail_reg(code, starts, base, 3, 5) == na
        && tail_reg(code, starts, base, 3, 7) == m
        && tail_reg(code, starts, base, 4, 3) == m2
        && tail_reg(code, starts, base, 4, 5) == h2
        && tail_reg(code, starts, base, 4, 7) == h1
        && tail_reg(code, starts, base, 5, 3) == c
        && tail_reg(code, starts, base, 5, 5) == hc
        && tail_reg(code, starts, base, 6, 1) == sreg;
    let distinct = not_in_tail(act, m, m2, na, c, hc)
        && not_in_tail(h1, m, m2, na, c, hc)
        && not_in_tail(h2, m, m2, na, c, hc)
        && m2 != m
        && na != m
        && na != m2
        && c != m2
        && hc != c;
    shape && distinct
}

fn overwrites_reg(d: usize, outs: usize, reg: usize) -> bool {
    reg >= d && reg < d + outs
}

fn check_s9_no_overwrite(
    b: &[u8],
    m: &LanesMeta,
    code: &[u8],
    starts: &[usize],
    after: usize,
    end: usize,
    act: usize,
    h1: usize,
    h2: usize,
    reads: &mut Vec<(usize, usize)>,
) -> bool {
    let mut ok = true;
    let mut i = after;
    while i < end && ok {
        let ins = &code[starts[i]..];
        let (_, d, outs) = regs_of_raw(b, m.log_rows, &m.set_at, &m.table_at, ins, reads);
        if overwrites_reg(d, outs, act)
            || overwrites_reg(d, outs, h1)
            || overwrites_reg(d, outs, h2)
        {
            ok = false;
        }
        i += 1;
    }
    ok
}

/// Rules S8, S9 and S10 (`AIR-FORMAT.md` section 5.1) on a description that
/// passed `validate` and S1 to S7 (so there is at most one table and one
/// `LOGUP`, with `k = 2`).
#[inline(never)]
pub fn scope_lanes(air: &Air) -> Result<(), Error> {
    let b = air.bytes;
    let n = air.log_rows;
    let meta = LanesMeta {
        log_rows: n,
        mu_row: n + 5,
        n_base: air.n_base,
        n_c2: air.n_c2,
        n_tables: air.n_tables,
        set_at: air.set_at,
        table_at: air.table_at,
        is_current: read_identity_openings(b, air.sec_start[SEC_SHAPE], air.n_open as usize),
    };
    let n_regs = air.n_regs as usize;
    let mut tag: Vec<Tag> = vec![Tag::Dirty; n_regs];
    tag[0] = Tag::Clean;
    tag[1] = Tag::Clean;
    let mut st = LanesState {
        tag,
        reads: Vec::with_capacity(8),
        starts: Vec::with_capacity(air.n_instr as usize),
        n_emit: 0,
        last0: Tag::Dirty,
        last1: Tag::Dirty,
        first_dirty: usize::MAX,
        n_sum: 0,
        has_logup: false,
        logup_act: 0,
        logup_h1: 0,
        logup_h2: 0,
        logup_h1_col: None,
        logup_h2_col: None,
        logup_after: 0,
    };
    let code = &b[air.code_at..air.code_end];
    scope_lanes_walk(b, &meta, code, &mut st)?;
    // S8.
    if meta.n_tables == 1
        && (st.n_emit < 2
            || st.first_dirty < st.n_emit - 2
            || st.last0 != Tag::Logup(0)
            || st.last1 != Tag::Logup(1))
    {
        return Err(Error::ScopeLanes);
    }
    // S9.
    if meta.n_tables == 0 {
        if st.n_sum != 0 {
            return Err(Error::ScopeSums);
        }
        return Ok(());
    }
    if !st.has_logup {
        return Err(Error::ScopeSums);
    }
    let k = st.starts.len();
    if st.n_sum != 1 || k < 7 || st.logup_after > k - 7 {
        return Err(Error::ScopeSums);
    }
    if !check_s9_tail(
        code,
        &st.starts,
        k - 7,
        meta.mu_row,
        st.logup_act,
        st.logup_h1,
        st.logup_h2,
    ) {
        return Err(Error::ScopeSums);
    }
    if !check_s9_no_overwrite(
        b,
        &meta,
        code,
        &st.starts,
        st.logup_after,
        k - 7,
        st.logup_act,
        st.logup_h1,
        st.logup_h2,
        &mut st.reads,
    ) {
        return Err(Error::ScopeSums);
    }
    // S9 completeness: h1 and h2 must be loaded at identity from two distinct helper columns.
    match (st.logup_h1_col, st.logup_h2_col) {
        (Some(c1), Some(c2)) if c1 != c2 => {}
        _ => return Err(Error::ScopeHelperAlias),
    }
    Ok(())
}

#[cfg(test)]
mod register_unit_diff {
    use super::*;

    fn oracle_set_contains(b: &[u8], at: usize, row: u32) -> bool {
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

    fn oracle_regs_of(air: &Air, ins: &[u8], reads: &mut Vec<(usize, usize)>) -> (usize, usize, usize) {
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

    #[test]
    fn sort_u64_matches_sort_unstable() {
        let mut seed = 0x9e37_79b9_7f4a_7c15u64;
        let mut next = || {
            seed ^= seed << 13;
            seed ^= seed >> 7;
            seed ^= seed << 17;
            seed
        };
        for len in [0usize, 1, 2, 3, 4, 5, 7, 8, 15, 16, 31, 64, 127, 256, 513, 1025] {
            for trial in 0..8 {
                let mut tuples: Vec<(u32, bool, u8, u16)> = Vec::with_capacity(len);
                let mut keys: Vec<u64> = Vec::with_capacity(len);
                for idx in 0..len {
                    let x = next();
                    let tag = match trial {
                        0 => (x as u32) % 16,
                        1 => x as u32,
                        2 => 42u32,
                        3 => idx as u32,
                        4 => (len - idx) as u32,
                        5 => if idx < len / 2 { idx as u32 } else { (len - idx) as u32 },
                        6 => (idx & 1) as u32,
                        _ => (x as u32) % 3,
                    };
                    let prod = if trial == 2 { false } else { (x >> 32) & 1 == 1 };
                    let cond = if trial == 2 { 0 } else { ((x >> 33) & 3) as u8 };
                    let cond_pub = if trial == 2 { 0 } else { ((x >> 35) & 0x1ff) as u16 };
                    tuples.push((tag, prod, cond, cond_pub));
                    keys.push(pack_pair_key(tag, prod, cond, cond_pub));
                }
                tuples.sort_unstable();
                sort_u64(&mut keys);
                for i in 0..len {
                    let k = keys[i];
                    assert_eq!(
                        (
                            (k >> 25) as u32,
                            ((k >> 24) & 1) != 0,
                            ((k >> 16) & 0xff) as u8,
                            (k & 0xffff) as u16,
                        ),
                        tuples[i]
                    );
                }
            }
        }
    }

    #[test]
    fn set_contains_matches_oracle() {
        // Build synthetic row sets with varying nl and multiple groups.
        let mut buf = Vec::new();
        // nl = 3 (8 lo values), 3 groups
        buf.push(3u8);
        buf.push(3u8);
        // group 0: lo=[0, 5], hi=[0, 2, 9]
        buf.push(2);
        buf.extend_from_slice(&[0, 5]);
        buf.extend_from_slice(&3u16.to_le_bytes());
        for h in [0u16, 2, 9] {
            buf.extend_from_slice(&h.to_le_bytes());
        }
        // group 1: lo=[7], hi=[1, 15]
        buf.push(1);
        buf.push(7);
        buf.extend_from_slice(&2u16.to_le_bytes());
        for h in [1u16, 15] {
            buf.extend_from_slice(&h.to_le_bytes());
        }
        // group 2: lo=[2, 3, 4], hi=[]
        buf.push(3);
        buf.extend_from_slice(&[2, 3, 4]);
        buf.extend_from_slice(&0u16.to_le_bytes());

        for row in 0..256u32 {
            assert_eq!(
                set_contains(&buf, 0, row),
                oracle_set_contains(&buf, 0, row),
                "row={row}"
            );
        }
    }

    #[test]
    fn regs_of_raw_matches_oracle_on_payment_v1_v2() {
        let vec_root = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
            .join("../../proofs/v2/starkgen/StarkGen/Bytecode/vectors");
        let mut total_ins = 0usize;
        for bin in ["payment.v1", "payment.v2"] {
            let bytes = std::fs::read(vec_root.join(bin)).expect("read payment fixture");
            let air = view(&bytes).expect("view payment");
            let code = &air.bytes[air.code_at..air.code_end];
            let mut pc = 0usize;
            let mut r_got = Vec::new();
            let mut r_want = Vec::new();
            while pc < code.len() {
                let ins = &code[pc..];
                let got = regs_of_raw(
                    air.bytes,
                    air.log_rows,
                    &air.set_at,
                    &air.table_at,
                    ins,
                    &mut r_got,
                );
                let want = oracle_regs_of(&air, ins, &mut r_want);
                assert_eq!(got, want, "{bin} pc={pc}");
                assert_eq!(r_got, r_want, "{bin} reads pc={pc}");
                pc += got.0;
                total_ins += 1;
            }
        }
        assert!(total_ins > 100);
    }
}
