//! Registration in the proved scope (`AIR-FORMAT.md` section 5.1): `validate`
//! (rules 1 to 13), then the static rules S1 to S7 of the Lean interface
//! (`proofs/v2/starkgen/AIR-LEAN-INTERFACE.md` section 3), then rule 14,
//! `config_ok128`. A description that passes `validate` but not these rules
//! is a valid AIR for the interpreter outside the scope of the soundness theorem.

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

/// Validate a description and check the registration rules S1 to S7 and 14.
pub fn register(bytes: &[u8]) -> Result<Info, Error> {
    let info = validate(bytes)?;
    let air = view(bytes)?;
    scope(&air)?;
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
pub fn config_ok128(air: &Air) -> bool {
    match ok128::derive(&model_params(air)) {
        Some(c) => ok128::ok(&c),
        None => false,
    }
}

/// Rules S1 to S7 on a description that `validate` accepted.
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
        let mut i = 0usize;
        while i < tv.n_entries as usize {
            let at = tv.entries_at + ENTRY_BYTES * i;
            let producer = (rd_u8(b, at) as u32) < tv.n_p;
            e.push((rd_u32(b, at + 4), producer, rd_u8(b, at + 9), rd_u16(b, at + 10)));
            i += 1;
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
