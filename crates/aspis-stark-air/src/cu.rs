//! Coefficients of the static CU ceiling (section 7 of `AIR-FORMAT.md`).
//!
//! Each coefficient bounds the sBPF v3 cost of one instruction kind or one
//! unit of a macro-instruction's work. They were set at least 1.1 times above
//! the larger of the two measured costs (overflow checks off and on, Mollusk
//! 0.17.1); the measurements are in `CU.md`.

use crate::air::TableView;
use crate::format::*;

pub const SETUP: u64 = 3_000;
pub const ADD: u64 = 120;
pub const MUL: u64 = 230;
pub const SQR: u64 = 180;
pub const MULC: u64 = 140;
pub const FMA: u64 = 240;
pub const PACK4: u64 = 180;
pub const PMA: u64 = 390;
pub const SUM_BASE: u64 = 100;
pub const SUM_TERM: u64 = 90;
pub const LINC_BASE: u64 = 120;
pub const LINC_TERM: u64 = 190;
pub const LOAD: u64 = 120;
pub const LOADS_BASE: u64 = 80;
pub const LOADS_TERM: u64 = 20;
pub const SEL: u64 = 120;
pub const EMIT: u64 = 60;
pub const SELPROD_BASE: u64 = 120;
pub const SELPROD_TERM: u64 = 200;
pub const ROWSEL_BASE: u64 = 120;
pub const ROWSEL_TERM: u64 = 200;
pub const SELSUM_BASE: u64 = 330;
pub const SELSUM_GROUP: u64 = 550;
pub const SELSUM_ITEM: u64 = 66;
pub const DOTS_BASE: u64 = 600;
pub const DOTS_TERM: u64 = 100;
pub const DOTS_TERM_K: u64 = 60;
/// Per output of `DOTS` (`k` block outputs).
pub const DOTS_OUT: u64 = 450;
pub const POS2: u64 = 125_000;
pub const LOGUP_BASE: u64 = 3_000;
pub const LOGUP_WINDOW: u64 = 300;
pub const LOGUP_WINDOW_LANE: u64 = 130;
pub const LOGUP_ENTRY: u64 = 90;
pub const LOGUP_GROUP: u64 = 500;
pub const LOGUP_GROUP_WINDOW: u64 = 250;
pub const LOGUP_SIDE_WINDOW: u64 = 250;
pub const LOGUP_SIDE: u64 = 2_500;
pub const EMIT_COMBINE: u64 = 190;
pub const EQ_TERM: u64 = 400;
pub const SUM_COMBINE: u64 = 60;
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
        + k * (LOGUP_WINDOW * nw + LOGUP_WINDOW_LANE * lanes + 64 * 160)
        + LOGUP_ENTRY * t.n_entries as u64
        + groups * (LOGUP_GROUP + LOGUP_GROUP_WINDOW * nw)
        + sides * (LOGUP_SIDE + k * LOGUP_SIDE_WINDOW * nw)
        + k * sides * 900
}
