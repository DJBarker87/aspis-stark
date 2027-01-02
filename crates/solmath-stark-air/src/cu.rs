//! Coefficients of the static CU ceiling (section 7 of `AIR-FORMAT.md`).
//!
//! Each coefficient bounds the sBPF v3 cost of one instruction kind or one
//! unit of a macro-instruction's work: the largest cost measured over both
//! overflow-check settings and four input sets (two random, two with every
//! limb and public value at `P - 1` and every bit 1 or 0), plus 3 per cent,
//! rounded up (`ceiling_bench`, `bench/run.sh`; source-repository payment tests). The measurements
//! are in `CU.md`.

use crate::air::{table_view, Air, TableView};
use crate::format::*;

pub const SETUP: u64 = 5_950;
pub const ADD: u64 = 100;
pub const SUB: u64 = 105;
pub const MUL: u64 = 205;
pub const SQR: u64 = 125;
pub const SQSUB: u64 = 160;
pub const MULC: u64 = 85;
pub const ADDC: u64 = 75;
pub const MULP: u64 = 115;
pub const FMA: u64 = 205;
pub const PACK4: u64 = 145;
pub const PMA: u64 = 315;
pub const SUM_BASE: u64 = 70;
pub const SUM_TERM: u64 = 76;
/// `LINC`: per term with a constant scalar, and with a public scalar.
pub const LINC_BASE: u64 = 75;
pub const LINC_TERM: u64 = 118;
pub const LINC_TERM_PUB: u64 = 159;
pub const LDCOL: u64 = 55;
/// `LDPUB` of a base or bit input, and of an extension input.
pub const LDPUB: u64 = 95;
pub const LDPUB_EXT: u64 = 250;
pub const LDCH: u64 = 50;
pub const LDK: u64 = 50;
/// `LDCOLS`, `LDCHS`: one `sol_memcpy_` of `20 m` bytes, whose charge is
/// `max(10, 20 m / 250)` CU, below `LOADS_TERM` per register.
pub const LOADS_BASE: u64 = 80;
pub const LOADS_TERM: u64 = 1;
pub const SEL: u64 = 95;
/// `EMIT` and `EMITSUM`, each with its share of the final combination.
pub const EMIT: u64 = 200;
pub const EMITSUM: u64 = 90;
pub const SELPROD_BASE: u64 = 195;
pub const SELPROD_TERM: u64 = 177;
pub const ROWSEL_BASE: u64 = 0;
pub const ROWSEL_TERM: u64 = 190;
pub const SELSUM_BASE: u64 = 330;
pub const SELSUM_GROUP: u64 = 450;
pub const SELSUM_ITEM: u64 = 68;
/// `DOTS`: an open term costs `DOTS_TERM + DOTS_TERM_K k`, a closed gated
/// term `DOTS_SKIP`.
pub const DOTS_BASE: u64 = 145;
pub const DOTS_TERM: u64 = 230;
pub const DOTS_TERM_K: u64 = 94;
pub const DOTS_SKIP: u64 = 113;
/// Per output of `DOTS` (`k` block outputs).
pub const DOTS_OUT: u64 = 23;
/// `LANES` (version 2): an ungated term with a constant or a public scalar;
/// a gated term costs `LANES_SKIP` closed and `LANES_GATED` open.
pub const LANES_BASE: u64 = 105;
pub const LANES_TERM: u64 = 86;
pub const LANES_TERM_PUB: u64 = 120;
pub const LANES_SKIP: u64 = 57;
pub const LANES_GATED: u64 = 169;
pub const POS2: u64 = 92_225;
/// `LOGUP`, per challenge triple (both versions).
pub const LOGUP_WINDOW: u64 = 120;
pub const LOGUP_WINDOW_LANE: u64 = 52;
pub const LOGUP_LAMBDA: u64 = 64 * 70;
pub const LOGUP_SIDE_WINDOW: u64 = 100;
pub const LOGUP_SIDE_K: u64 = 360;
/// `LOGUP` over a version-1 table.
pub const LOGUP_BASE: u64 = 1_800;
pub const LOGUP_ENTRY: u64 = 60;
pub const LOGUP_GROUP: u64 = 320;
pub const LOGUP_GROUP_WINDOW: u64 = 160;
pub const LOGUP_SIDE: u64 = 1_650;
pub const EQ_TERM: u64 = 355;
/// The prefix gate `1 - x[0]` of a masked description (one F subtraction and
/// multiplication; the figure of the masking work, not yet re-measured).
pub const MASK_GATE: u64 = 500;
pub const PUB_SMALL: u64 = 20;
pub const PUB_EXT_CU: u64 = 40;

pub fn publics(n_small: u64, n_ext: u64) -> u64 {
    PUB_SMALL * n_small + PUB_EXT_CU * n_ext
}

/// Cost bound of `SELSUM` over the row set at `at`.
pub fn selsum(b: &[u8], at: usize) -> u64 {
    let n_groups = rd_u8(b, at + 1) as usize;
    let mut p = at + 2;
    let mut items = 0u64;
    let mut g = 0usize;
    while g < n_groups {
        let n_lo = rd_u8(b, p) as usize;
        p += 1 + n_lo;
        let n_hi = rd_u16(b, p) as usize;
        p += 2 + 2 * n_hi;
        items += (n_lo + n_hi) as u64;
        g += 1;
    }
    SELSUM_BASE + SELSUM_GROUP * n_groups as u64 + SELSUM_ITEM * items
}

/// Cost bound of `LOGUP` over table `t` with `k` challenge triples.
pub fn logup(b: &[u8], t: &TableView, k: u64) -> u64 {
    let nw = t.n_windows as u64;
    let mut lanes = 0u64;
    let mut w = 0usize;
    while w < t.n_windows as usize {
        let at = t.windows_at + 3 * w;
        if rd_u8(b, at) == WINDOW_DIRECT {
            lanes += rd_u8(b, at + 2) as u64;
        }
        w += 1;
    }
    if t.runs {
        return logup_runs(b, t, k, nw, lanes);
    }
    // Groups: count (side, lo) changes.
    let mut groups = 0u64;
    let mut prev = u32::MAX;
    let mut e = 0usize;
    while e < t.n_entries as usize {
        let at = t.entries_at + ENTRY_BYTES * e;
        let key = ((rd_u8(b, at) as u32) << 8) | rd_u8(b, at + 3) as u32;
        if key != prev {
            groups += 1;
            prev = key;
        }
        e += 1;
    }
    let sides = (t.n_p + t.n_c) as u64;
    LOGUP_BASE
        + logup_k(k, nw, lanes, sides)
        + LOGUP_ENTRY * t.n_entries as u64
        + groups * (LOGUP_GROUP + LOGUP_GROUP_WINDOW * nw)
        + sides * LOGUP_SIDE
}

/// The per-challenge part of `LOGUP`: window values and the side products.
fn logup_k(k: u64, nw: u64, lanes: u64, sides: u64) -> u64 {
    k * (LOGUP_WINDOW * nw + LOGUP_WINDOW_LANE * lanes + LOGUP_LAMBDA + sides * (LOGUP_SIDE_WINDOW * nw + LOGUP_SIDE_K))
}

/// `LOGUP` over a version-2 table (run encoding).
pub const LOGUP2_BASE: u64 = 3_750;
pub const LOGUP2_ENTRY: u64 = 75;
pub const LOGUP2_RUN: u64 = 100;
pub const LOGUP2_GROUP_WINDOW: u64 = 500;
pub const LOGUP2_GROUP: u64 = 750;
pub const LOGUP2_SIDE: u64 = 1_875;

fn logup_runs(b: &[u8], t: &TableView, k: u64, nw: u64, lanes: u64) -> u64 {
    let mut groups = 0u64;
    let mut group_windows = 0u64;
    let mut prev_g = u32::MAX;
    let mut prev_gw = u32::MAX;
    let mut p = t.entries_at;
    let mut r = 0usize;
    while r < t.n_runs as usize {
        let g = ((rd_u8(b, p) as u32) << 8) | rd_u8(b, p + 1) as u32;
        let gw = (g << 8) | rd_u8(b, p + 2) as u32;
        if g != prev_g {
            groups += 1;
            prev_g = g;
        }
        if gw != prev_gw {
            group_windows += 1;
            prev_gw = gw;
        }
        p += RUN_BYTES + RUN_ENTRY_BYTES * rd_u16(b, p + 6) as usize;
        r += 1;
    }
    let sides = (t.n_p + t.n_c) as u64;
    LOGUP2_BASE
        + logup_k(k, nw, lanes, sides)
        + LOGUP2_ENTRY * t.n_entries as u64
        + LOGUP2_RUN * t.n_runs as u64
        + LOGUP2_GROUP_WINDOW * group_windows
        + LOGUP2_GROUP * groups
        + sides * LOGUP2_SIDE
}

fn linc_cu(ins: &[u8]) -> u64 {
    let m = rd_u8(ins, 3) as usize;
    let mut c = LINC_BASE;
    let mut t = 0usize;
    while t < m {
        c += if rd_u32(ins, 6 + LINC_TERM_BYTES * t) >= PUB_REF {
            LINC_TERM_PUB
        } else {
            LINC_TERM
        };
        t += 1;
    }
    c
}

fn dots_cu_open(ins: &[u8]) -> u64 {
    let m = rd_u8(ins, 3) as usize;
    let k = rd_u8(ins, 4) as u64;
    let open = DOTS_TERM + DOTS_TERM_K * k;
    let mut c = DOTS_BASE + DOTS_OUT * k;
    let mut t = 0usize;
    while t < m {
        c += open;
        t += 1;
    }
    c
}

fn lanes_cu_open(ins: &[u8]) -> u64 {
    let m = rd_u8(ins, 3) as usize;
    let mut c = LANES_BASE;
    let mut t = 0usize;
    while t < m {
        let at = 4 + LANES_TERM_BYTES * t;
        let gate = rd_u8(ins, at + 6);
        if gate == 0 {
            c += if rd_u32(ins, at + 2) >= PUB_REF {
                LANES_TERM_PUB
            } else {
                LANES_TERM
            };
        } else {
            c += LANES_GATED;
        }
        t += 1;
    }
    c
}

fn dots_cu_parts<F: FnMut(u16, u8, u64)>(ins: &[u8], gated: &mut F) -> u64 {
    let m = rd_u8(ins, 3) as usize;
    let k = rd_u8(ins, 4) as u64;
    let open = DOTS_TERM + DOTS_TERM_K * k;
    let mut c = DOTS_BASE + DOTS_OUT * k;
    let mut t = 0usize;
    while t < m {
        let at = 6 + DOTS_TERM_BYTES * t;
        let gate = rd_u8(ins, at + 6);
        if gate == 0 {
            c += open;
        } else {
            c += DOTS_SKIP;
            gated(rd_u16(ins, at + 7), gate, open - DOTS_SKIP);
        }
        t += 1;
    }
    c
}

fn lanes_cu_parts<F: FnMut(u16, u8, u64)>(ins: &[u8], gated: &mut F) -> u64 {
    let m = rd_u8(ins, 3) as usize;
    let mut c = LANES_BASE;
    let mut t = 0usize;
    while t < m {
        let at = 4 + LANES_TERM_BYTES * t;
        let gate = rd_u8(ins, at + 6);
        if gate == 0 {
            c += if rd_u32(ins, at + 2) >= PUB_REF {
                LANES_TERM_PUB
            } else {
                LANES_TERM
            };
        } else {
            c += LANES_SKIP;
            gated(rd_u16(ins, at + 7), gate, LANES_GATED - LANES_SKIP);
        }
        t += 1;
    }
    c
}

fn instruction_raw(
    b: &[u8],
    n: u64,
    n_small: u32,
    set_at: &[usize; 16],
    table_at: &[usize; 4],
    ins: &[u8],
) -> u64 {
    match ins[0] {
        OP_ADD => ADD,
        OP_SUB => SUB,
        OP_MUL => MUL,
        OP_SQR => SQR,
        OP_SQSUB => SQSUB,
        OP_MULC => MULC,
        OP_ADDC => ADDC,
        OP_MULP => MULP,
        OP_FMA => FMA,
        OP_PACK4 => PACK4,
        OP_PMA => PMA,
        OP_SUM => SUM_BASE + SUM_TERM * rd_u8(ins, 3) as u64,
        OP_LINC => linc_cu(ins),
        OP_LDCOL => LDCOL,
        OP_LDPUB => {
            if (rd_u16(ins, 3) as u32) < n_small {
                LDPUB
            } else {
                LDPUB_EXT
            }
        }
        OP_LDCH => LDCH,
        OP_LDK => LDK,
        OP_LDCOLS | OP_LDCHS => LOADS_BASE + LOADS_TERM * rd_u16(ins, 5) as u64,
        OP_SEL => SEL,
        OP_EMIT => EMIT,
        OP_EMITSUM => EMITSUM,
        OP_SELPROD => SELPROD_BASE + SELPROD_TERM * (1u64 << rd_u8(ins, 4)),
        OP_ROWSEL => ROWSEL_BASE + ROWSEL_TERM * n,
        OP_SELSUM => selsum(b, set_at[rd_u8(ins, 3) as usize]),
        OP_DOTS => dots_cu_open(ins),
        OP_LANES => lanes_cu_open(ins),
        OP_POS2 => POS2,
        OP_LOGUP => match table_view(b, table_at[rd_u8(ins, 3) as usize]) {
            Ok(t) => logup(b, &t, rd_u8(ins, 4) as u64),
            Err(_) => 0,
        },
        _ => 0,
    }
}

fn instruction_parts_raw<F: FnMut(u16, u8, u64)>(
    b: &[u8],
    n: u64,
    n_small: u32,
    set_at: &[usize; 16],
    table_at: &[usize; 4],
    ins: &[u8],
    gated: &mut F,
) -> u64 {
    match ins[0] {
        OP_ADD => ADD,
        OP_SUB => SUB,
        OP_MUL => MUL,
        OP_SQR => SQR,
        OP_SQSUB => SQSUB,
        OP_MULC => MULC,
        OP_ADDC => ADDC,
        OP_MULP => MULP,
        OP_FMA => FMA,
        OP_PACK4 => PACK4,
        OP_PMA => PMA,
        OP_SUM => SUM_BASE + SUM_TERM * rd_u8(ins, 3) as u64,
        OP_LINC => linc_cu(ins),
        OP_LDCOL => LDCOL,
        OP_LDPUB => {
            if (rd_u16(ins, 3) as u32) < n_small {
                LDPUB
            } else {
                LDPUB_EXT
            }
        }
        OP_LDCH => LDCH,
        OP_LDK => LDK,
        OP_LDCOLS | OP_LDCHS => LOADS_BASE + LOADS_TERM * rd_u16(ins, 5) as u64,
        OP_SEL => SEL,
        OP_EMIT => EMIT,
        OP_EMITSUM => EMITSUM,
        OP_SELPROD => SELPROD_BASE + SELPROD_TERM * (1u64 << rd_u8(ins, 4)),
        OP_ROWSEL => ROWSEL_BASE + ROWSEL_TERM * n,
        OP_SELSUM => selsum(b, set_at[rd_u8(ins, 3) as usize]),
        OP_DOTS => dots_cu_parts(ins, gated),
        OP_LANES => lanes_cu_parts(ins, gated),
        OP_POS2 => POS2,
        OP_LOGUP => match table_view(b, table_at[rd_u8(ins, 3) as usize]) {
            Ok(t) => logup(b, &t, rd_u8(ins, 4) as u64),
            Err(_) => 0,
        },
        _ => 0,
    }
}

/// Ceiling of one instruction of a description that passed rules 1 to 10,
/// with every gated term open: `ins` starts at the instruction's opcode.
pub fn instruction(air: &Air, ins: &[u8]) -> u64 {
    instruction_raw(
        air.bytes,
        air.log_rows as u64,
        air.n_small,
        &air.set_at,
        &air.table_at,
        ins,
    )
}

/// Ceiling of one instruction with every gated term closed; for each gated
/// term, `gated(public, gate, extra)` receives the further cost when the
/// term is open (gate 1: open when the bit is 1; gate 2: when it is 0).
pub fn instruction_parts<F: FnMut(u16, u8, u64)>(air: &Air, ins: &[u8], gated: &mut F) -> u64 {
    instruction_parts_raw(
        air.bytes,
        air.log_rows as u64,
        air.n_small,
        &air.set_at,
        &air.table_at,
        ins,
        gated,
    )
}

/// Setup and epilogue of one evaluation: the fixed term, the public-input
/// decoding and the `eq` weight over `log_rows` coordinates (the combination
/// of the emitted values is charged to `EMIT` and `EMITSUM`).
pub fn epilogue(air: &Air) -> u64 {
    SETUP + EQ_TERM * air.log_rows as u64 + publics(air.n_small as u64, (air.n_pub - air.n_small) as u64) + if air.masked { MASK_GATE + air.gate_cost() } else { 0 }
}

/// The gate ledger of [`instruction_parts`]: per bit input, the open-term
/// costs when the bit is 1 and when it is 0. The ceiling charges, for each
/// bit, the larger of the two, which is the cost of the costlier assignment
/// of that bit.
pub fn gated_worst(ledger: &[[u64; 2]]) -> u64 {
    let mut s = 0u64;
    let mut i = 0usize;
    while i < ledger.len() {
        s += if ledger[i][0] > ledger[i][1] { ledger[i][0] } else { ledger[i][1] };
        i += 1;
    }
    s
}

fn find_instr_pc(code: &[u8], index: u32) -> Option<usize> {
    let mut pc = 0usize;
    let mut i = 0u32;
    let mut found = false;
    let mut ok = true;
    while pc < code.len() && !found && ok {
        if i == index {
            found = true;
        } else {
            match crate::air::instr_len(&code[pc..]) {
                Some(step) => {
                    pc += step;
                    i += 1;
                }
                None => ok = false,
            }
        }
    }
    if found {
        Some(pc)
    } else {
        None
    }
}

/// Ceiling of instruction number `index` (from 0) of a valid description, or
/// `None` past the end of the program.
pub fn instruction_cost(air: &Air, index: u32) -> Option<u64> {
    let code = &air.bytes[air.code_at..air.code_end];
    match find_instr_pc(code, index) {
        Some(pc) => Some(instruction(air, &code[pc..])),
        None => None,
    }
}
