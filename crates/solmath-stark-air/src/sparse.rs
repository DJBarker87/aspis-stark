//! Public active intervals in Shape. Only validated descriptions reach VERIFY.
use alloc::vec::Vec;
use crate::{format::*, Air, F};
use solmath_stark::masking::below;

fn channel(b: u32, w: u32, u: u32) -> u32 {
    b / (4 * w) * w + (b % (4 * w)).saturating_sub(u * w).min(w)
}

#[inline(always)]
fn interval_at_raw(
    b: &[u8],
    at: usize,
    kind: u16,
    log_rows: u32,
    masked: bool,
    i: usize,
) -> (u32, u32) {
    match kind {
        FLAG_ACTIVE_RUNS => (rd_u32(b, at + 8 * i), rd_u32(b, at + 8 * i + 4)),
        FLAG_INTERVAL => (0, rd_u32(b, at)),
        _ => (0, 1 << (log_rows - masked as u32)),
    }
}

fn intervals_raw(
    b: &[u8],
    at: usize,
    kind: u16,
    count: usize,
    log_rows: u32,
    masked: bool,
) -> Vec<(u32, u32)> {
    let mut out = Vec::with_capacity(count);
    let mut i = 0usize;
    while i < count {
        out.push(interval_at_raw(b, at, kind, log_rows, masked, i));
        i += 1;
    }
    out
}

pub(crate) fn active_rows_raw(
    b: &[u8],
    at: usize,
    kind: u16,
    count: usize,
    log_rows: u32,
    masked: bool,
) -> usize {
    let mut total = 0usize;
    let mut i = 0usize;
    while i < count {
        let (a, end) = interval_at_raw(b, at, kind, log_rows, masked, i);
        total += (end - a) as usize;
        i += 1;
    }
    total
}

fn is_active_raw(
    b: &[u8],
    at: usize,
    kind: u16,
    count: usize,
    log_rows: u32,
    masked: bool,
    row: u32,
) -> bool {
    let mut found = false;
    let mut i = 0usize;
    while i < count && !found {
        let (a, end) = interval_at_raw(b, at, kind, log_rows, masked, i);
        if a <= row && row < end {
            found = true;
        }
        i += 1;
    }
    found
}

fn alignment_raw(
    b: &[u8],
    at: usize,
    kind: u16,
    count: usize,
    log_rows: u32,
    masked: bool,
) -> u32 {
    let mut bits = 0u32;
    let mut i = 0usize;
    while i < count {
        let (a, end) = interval_at_raw(b, at, kind, log_rows, masked, i);
        bits |= a | end;
        i += 1;
    }
    bits & bits.wrapping_neg()
}

fn intervals_valid_raw(
    b: &[u8],
    at: usize,
    kind: u16,
    count: usize,
    log_rows: u32,
    masked: bool,
    rows: u32,
) -> bool {
    let mut ok = true;
    let mut has_last = false;
    let mut last = 0u32;
    let mut i = 0usize;
    while i < count && ok {
        let (a, end) = interval_at_raw(b, at, kind, log_rows, masked, i);
        if a >= end || end >= rows || (has_last && a <= last) {
            ok = false;
        } else {
            has_last = true;
            last = end;
            i += 1;
        }
    }
    ok
}

fn padding_capacity_ok(
    b: &[u8],
    at: usize,
    kind: u16,
    count: usize,
    log_rows: u32,
    masked: bool,
    rows: u32,
    w: u32,
    extra: u32,
    q: u32,
    required: u32,
) -> bool {
    let mut free = rows;
    let mut c0 = rows / 4;
    let mut c1 = rows / 4;
    let mut c2 = rows / 4;
    let mut c3 = rows / 4;
    let mut i = 0usize;
    while i < count {
        let (a, end) = interval_at_raw(b, at, kind, log_rows, masked, i);
        let hi = end + extra;
        free -= hi - a;
        c0 -= channel(hi, w, 0) - channel(a, w, 0);
        c1 -= channel(hi, w, 1) - channel(a, w, 1);
        c2 -= channel(hi, w, 2) - channel(a, w, 2);
        c3 -= channel(hi, w, 3) - channel(a, w, 3);
        i += 1;
    }
    free >= required && c0 >= q && c1 >= q && c2 >= q && c3 >= q
}

fn gate_raw(
    b: &[u8],
    at: usize,
    kind: u16,
    count: usize,
    log_rows: u32,
    masked: bool,
    x: &[F],
) -> F {
    let mut value = F::ZERO;
    let mut i = 0usize;
    while i < count {
        let (a, end) = interval_at_raw(b, at, kind, log_rows, masked, i);
        value = value.add(below(end, x));
        if a != 0 {
            value = value.sub(below(a, x));
        }
        i += 1;
    }
    value
}

fn gate_cost_raw(
    b: &[u8],
    at: usize,
    kind: u16,
    count: usize,
    log_rows: u32,
    masked: bool,
) -> u64 {
    let mut endpoints = 0u64;
    let mut i = 0usize;
    while i < count {
        let (a, _end) = interval_at_raw(b, at, kind, log_rows, masked, i);
        endpoints += 1 + (a != 0) as u64;
        i += 1;
    }
    endpoints * (500 + 400 * log_rows as u64)
}

impl Air<'_> {
    pub(crate) fn layout(&self) -> u16 {
        self.flags as u16 & (FLAG_INTERVAL | FLAG_ACTIVE_RUNS)
    }

    pub(crate) fn fixed_shape(&self) -> usize {
        SHAPE_FIXED + 5 * self.n_open as usize + self.log_rows as usize / 2
    }

    pub fn layout_length_ok(&self) -> bool {
        let Some(extra) = self.sec_len[SEC_SHAPE].checked_sub(self.fixed_shape()) else {
            return false;
        };
        if self.declared() {
            return extra >= 2;
        }
        match self.layout() {
            0 => extra == 0,
            FLAG_INTERVAL => self.masked && extra == 4,
            FLAG_ACTIVE_RUNS => {
                self.masked && extra > 0 && extra % 8 == 0 && extra <= 8 * MAX_ACTIVE_RUNS
            }
            _ => false,
        }
    }

    /// Number of active row intervals in Shape.
    pub fn interval_count(&self) -> usize {
        if self.layout() == FLAG_ACTIVE_RUNS {
            (self.sec_len[SEC_SHAPE] - self.fixed_shape()) / 8
        } else {
            1
        }
    }

    /// The `i`-th active row interval `(start, end)` in row order, with exclusive upper endpoint.
    pub fn interval_at(&self, i: usize) -> (u32, u32) {
        let at = self.sec_start[SEC_SHAPE] + self.fixed_shape();
        interval_at_raw(
            self.bytes,
            at,
            self.layout(),
            self.log_rows,
            self.masked,
            i,
        )
    }

    /// In row order, with exclusive upper endpoints.
    pub fn intervals(&self) -> Vec<(u32, u32)> {
        let at = self.sec_start[SEC_SHAPE] + self.fixed_shape();
        let kind = self.layout();
        let count = self.interval_count();
        intervals_raw(self.bytes, at, kind, count, self.log_rows, self.masked)
    }

    pub fn is_active(&self, row: u32) -> bool {
        let at = self.sec_start[SEC_SHAPE] + self.fixed_shape();
        let kind = self.layout();
        let count = self.interval_count();
        is_active_raw(self.bytes, at, kind, count, self.log_rows, self.masked, row)
    }

    pub fn alignment(&self) -> u32 {
        let at = self.sec_start[SEC_SHAPE] + self.fixed_shape();
        let kind = self.layout();
        let count = self.interval_count();
        alignment_raw(self.bytes, at, kind, count, self.log_rows, self.masked)
    }

    pub fn reserve_next(&self) -> bool {
        (self.layout() != FLAG_ACTIVE_RUNS && self.active_rows() == 1 << (self.log_rows - 1))
            || (0..self.n_open as usize).any(|i| {
                self.bytes[self.sec_start[SEC_SHAPE] + SHAPE_FIXED + 5 * i] == OPEN_SUCCESSOR
            })
    }

    #[inline(never)]
    pub fn padding_fits(&self, digit: u8, q: u32, required: u32) -> bool {
        let rows = 1u32 << self.log_rows;
        let w = 1 << (2 * digit);
        let at = self.sec_start[SEC_SHAPE] + self.fixed_shape();
        let kind = self.layout();
        let count = self.interval_count();
        let log_rows = self.log_rows;
        let masked = self.masked;
        // Validate before any endpoint arithmetic.
        if !intervals_valid_raw(self.bytes, at, kind, count, log_rows, masked, rows) {
            return false;
        }
        if kind == FLAG_ACTIVE_RUNS
            && count == 1
            && is_active_raw(self.bytes, at, kind, count, log_rows, masked, 0)
        {
            return false;
        }
        let extra = self.reserve_next() as u32;
        padding_capacity_ok(
            self.bytes, at, kind, count, log_rows, masked, rows, w, extra, q, required,
        )
    }

    #[inline(never)]
    pub(crate) fn gate(&self, x: &[F]) -> F {
        let kind = self.layout();
        if kind == 0 {
            return F::ONE.sub(x[0]);
        }
        let at = self.sec_start[SEC_SHAPE] + self.fixed_shape();
        let count = self.interval_count();
        gate_raw(self.bytes, at, kind, count, self.log_rows, self.masked, x)
    }

    pub(crate) fn gate_cost(&self) -> u64 {
        let kind = self.layout();
        if kind == 0 {
            return 0;
        }
        let at = self.sec_start[SEC_SHAPE] + self.fixed_shape();
        let count = self.interval_count();
        gate_cost_raw(self.bytes, at, kind, count, self.log_rows, self.masked)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// Verbatim pre-refactor implementations kept as a differential oracle.
    mod oracle {
        use super::{channel, Air, F};
        use crate::format::*;
        use solmath_stark::masking::below;

        pub fn intervals<'a>(air: &'a Air<'a>) -> impl Iterator<Item = (u32, u32)> + 'a {
            let at = air.sec_start[SEC_SHAPE] + air.fixed_shape();
            let kind = air.layout();
            let count = if kind == FLAG_ACTIVE_RUNS {
                (air.sec_len[SEC_SHAPE] - air.fixed_shape()) / 8
            } else {
                1
            };
            (0..count).map(move |i| match kind {
                FLAG_ACTIVE_RUNS => (
                    rd_u32(air.bytes, at + 8 * i),
                    rd_u32(air.bytes, at + 8 * i + 4),
                ),
                FLAG_INTERVAL => (0, rd_u32(air.bytes, at)),
                _ => (0, 1 << (air.log_rows - air.masked as u32)),
            })
        }

        pub fn active_rows(air: &Air<'_>) -> usize {
            intervals(air).map(|(a, b)| (b - a) as usize).sum()
        }

        pub fn is_active(air: &Air<'_>, row: u32) -> bool {
            intervals(air).any(|(a, b)| a <= row && row < b)
        }

        pub fn alignment(air: &Air<'_>) -> u32 {
            let bits = intervals(air).fold(0, |bits, (a, b)| bits | a | b);
            bits & bits.wrapping_neg()
        }

        pub fn padding_fits(air: &Air<'_>, digit: u8, q: u32, required: u32) -> bool {
            let rows = 1u32 << air.log_rows;
            let w = 1 << (2 * digit);
            let mut free = rows;
            let mut channels = [rows / 4; 4];
            let mut last = None;
            for (a, b) in intervals(air) {
                if a >= b || b >= rows || last.is_some_and(|prev| a <= prev) {
                    return false;
                }
                last = Some(b);
            }
            if air.layout() == FLAG_ACTIVE_RUNS && intervals(air).count() == 1 && is_active(air, 0)
            {
                return false;
            }
            let extra = air.reserve_next() as u32;
            for (a, b) in intervals(air) {
                free -= b + extra - a;
                for (u, left) in channels.iter_mut().enumerate() {
                    *left -= channel(b + extra, w, u as u32) - channel(a, w, u as u32);
                }
            }
            free >= required && channels.iter().all(|&v| v >= q)
        }

        pub fn gate(air: &Air<'_>, x: &[F]) -> F {
            if air.layout() == 0 {
                return F::ONE.sub(x[0]);
            }
            let mut value = F::ZERO;
            for (a, b) in intervals(air) {
                value = value.add(below(b, x));
                if a != 0 {
                    value = value.sub(below(a, x));
                }
            }
            value
        }

        pub fn gate_cost(air: &Air<'_>) -> u64 {
            if air.layout() == 0 {
                return 0;
            }
            let endpoints: u64 = intervals(air).map(|(a, _)| 1 + (a != 0) as u64).sum();
            endpoints * (500 + 400 * air.log_rows as u64)
        }
    }

    fn make_synthetic_air<'a>(
        buf: &'a mut alloc::vec::Vec<u8>,
        log_rows: u32,
        flags: u32,
        open_successor: bool,
        extra: &[u8],
    ) -> Air<'a> {
        buf.clear();
        let n_open = if open_successor { 2u32 } else { 1u32 };
        let fixed = SHAPE_FIXED + 5 * n_open as usize + log_rows as usize / 2;
        buf.resize(fixed, 0);
        buf[SHAPE_FIXED] = OPEN_IDENTITY;
        if open_successor {
            buf[SHAPE_FIXED + 5] = OPEN_SUCCESSOR;
        }
        buf.extend_from_slice(extra);
        let mut sec_start = [0usize; N_SECTIONS];
        let mut sec_len = [0usize; N_SECTIONS];
        sec_start[SEC_SHAPE] = 0;
        sec_len[SEC_SHAPE] = buf.len();
        Air {
            bytes: buf.as_slice(),
            version: if flags == 0 { 1 } else { 2 },
            flags,
            masked: flags & FLAG_PREFIX as u32 != 0,
            sec_start,
            sec_len,
            log_rows,
            n_base: 4,
            n_c2: 0,
            n_c1: 1,
            n_cols: 5,
            n_open,
            sumcheck_degree: 3,
            pre_c2: 0,
            post_c2: 0,
            zk: true,
            mask_col: 4,
            n_ch: 1,
            zc: 0,
            theta: 0,
            seed_at: 0,
            seed_len: 0,
            opening_at: 0,
            opening_len: 0,
            n_pub: 0,
            n_small: 0,
            pub_types: 0,
            n_const: 0,
            const_at: 0,
            poseidon_present: false,
            poseidon_at: 0,
            n_sets: 0,
            set_at: [0; 16],
            n_tables: 0,
            table_at: [0; 4],
            n_regs: 2,
            n_instr: 0,
            code_at: 0,
            code_end: 0,
        }
    }

    #[test]
    fn capacities_match_enumeration() {
        for w in [1, 4, 16, 64] {
            for u in 0..4 {
                for b in 0..=256 {
                    assert_eq!(
                        channel(b, w, u),
                        (0..b).filter(|i| i / w % 4 == u).count() as u32
                    );
                }
            }
        }
    }

    #[test]
    fn sparse_differential_oracle() {
        let mut rng: u64 = 0x51a7_c0de_f00d_beef;
        let mut next_u32 = || -> u32 {
            rng ^= rng << 13;
            rng ^= rng >> 7;
            rng ^= rng << 17;
            (rng >> 16) as u32
        };

        let mut buf = alloc::vec::Vec::new();
        let mut checked_cases = 0usize;
        let mut checked_padding = 0usize;
        let mut checked_gates = 0usize;

        for log_rows in [6u32, 8, 10, 12] {
            let rows = 1u32 << log_rows;
            let x: alloc::vec::Vec<F> = (0..log_rows as usize)
                .map(|i| crate::field::lift(3u32.wrapping_mul(i as u32 + 7) % 1000 + 1))
                .collect();

            // 1. Default unmasked & prefix-masked layouts (kind == 0).
            for flags in [0u32, FLAG_PREFIX as u32] {
                for open_succ in [false, true] {
                    let air = make_synthetic_air(&mut buf, log_rows, flags, open_succ, &[]);
                    let iv_new = air.intervals();
                    let iv_old: alloc::vec::Vec<_> = oracle::intervals(&air).collect();
                    assert_eq!(iv_new, iv_old);
                    assert_eq!(air.interval_count(), iv_old.len());
                    for (idx, &pair) in iv_old.iter().enumerate() {
                        assert_eq!(air.interval_at(idx), pair);
                    }
                    assert_eq!(air.active_rows(), oracle::active_rows(&air));
                    assert_eq!(air.alignment(), oracle::alignment(&air));
                    assert_eq!(air.gate(&x), oracle::gate(&air, &x));
                    assert_eq!(air.gate_cost(), oracle::gate_cost(&air));
                    for row in [0, 1, rows / 2 - 1, rows / 2, rows - 1, rows] {
                        assert_eq!(air.is_active(row), oracle::is_active(&air, row));
                    }
                    if flags != 0 {
                        for digit in 0..(log_rows as u8 / 2) {
                            for q in [0, 1, 4, 16, 64] {
                                for req in [0, 1, rows / 4, rows / 2, rows] {
                                    assert_eq!(
                                        air.padding_fits(digit, q, req),
                                        oracle::padding_fits(&air, digit, q, req)
                                    );
                                    checked_padding += 1;
                                }
                            }
                        }
                    }
                    checked_cases += 1;
                    checked_gates += 1;
                }
            }

            // 2. FLAG_INTERVAL (valid and invalid upper endpoints).
            let flags_iv = (FLAG_PREFIX | FLAG_INTERVAL) as u32;
            let iv_ends = [
                0u32,
                1,
                2,
                rows / 8,
                rows / 2 - 1,
                rows / 2,
                rows / 2 + 1,
                rows - 2,
                rows - 1,
                rows,
                rows + 7,
            ];
            for &end in &iv_ends {
                for open_succ in [false, true] {
                    let air = make_synthetic_air(
                        &mut buf,
                        log_rows,
                        flags_iv,
                        open_succ,
                        &end.to_le_bytes(),
                    );
                    let iv_new = air.intervals();
                    let iv_old: alloc::vec::Vec<_> = oracle::intervals(&air).collect();
                    assert_eq!(iv_new, iv_old);
                    assert_eq!(air.active_rows(), oracle::active_rows(&air));
                    assert_eq!(air.alignment(), oracle::alignment(&air));
                    assert_eq!(air.gate_cost(), oracle::gate_cost(&air));
                    if end <= rows {
                        assert_eq!(air.gate(&x), oracle::gate(&air, &x));
                        checked_gates += 1;
                    }
                    for row in [0, 1, end.saturating_sub(1), end, rows - 1] {
                        assert_eq!(air.is_active(row), oracle::is_active(&air, row));
                    }
                    for digit in 0..(log_rows as u8 / 2) {
                        for q in [0, 1, 8, 32] {
                            for req in [0, 1, rows / 4, rows / 2] {
                                assert_eq!(
                                    air.padding_fits(digit, q, req),
                                    oracle::padding_fits(&air, digit, q, req)
                                );
                                checked_padding += 1;
                            }
                        }
                    }
                    checked_cases += 1;
                }
            }

            // 3. FLAG_ACTIVE_RUNS: 200 valid & invalid multi-run configurations per log_rows.
            let flags_runs = (FLAG_PREFIX | FLAG_ACTIVE_RUNS) as u32;
            for trial in 0..200usize {
                let n_runs = (next_u32() as usize % MAX_ACTIVE_RUNS) + 1;
                let mut pairs = alloc::vec::Vec::with_capacity(n_runs);
                if trial % 3 != 0 {
                    // Valid sorted, separated intervals (some starting at 0, some > 0).
                    let mut cur = if trial % 5 == 0 {
                        0
                    } else {
                        1 + (next_u32() % (rows / 8).max(1))
                    };
                    for _ in 0..n_runs {
                        if cur + 2 >= rows {
                            break;
                        }
                        let max_len = ((rows - 1 - cur) / (n_runs as u32).max(1)).max(1);
                        let len = 1 + (next_u32() % max_len);
                        let end = (cur + len).min(rows - 1);
                        if end > cur {
                            pairs.push((cur, end));
                            let gap = 1 + (next_u32() % 5);
                            cur = end + gap;
                        }
                    }
                    if pairs.is_empty() {
                        pairs.push((1, 2));
                    }
                } else {
                    // Deliberately adversarial/invalid: adjacent, overlapping, reversed, or >= rows.
                    for _ in 0..n_runs {
                        let a = next_u32() % (rows + 4);
                        let b = next_u32() % (rows + 4);
                        pairs.push((a, b));
                    }
                }
                let mut extra = alloc::vec::Vec::with_capacity(pairs.len() * 8);
                for &(a, b) in &pairs {
                    extra.extend_from_slice(&a.to_le_bytes());
                    extra.extend_from_slice(&b.to_le_bytes());
                }
                let open_succ = (trial & 1) != 0;
                let air = make_synthetic_air(&mut buf, log_rows, flags_runs, open_succ, &extra);
                let iv_new = air.intervals();
                let iv_old: alloc::vec::Vec<_> = oracle::intervals(&air).collect();
                assert_eq!(iv_new, iv_old);
                assert_eq!(air.interval_count(), iv_old.len());
                for (idx, &pair) in iv_old.iter().enumerate() {
                    assert_eq!(air.interval_at(idx), pair);
                }
                assert_eq!(air.alignment(), oracle::alignment(&air));
                assert_eq!(air.gate_cost(), oracle::gate_cost(&air));
                let all_ordered = pairs.iter().all(|&(a, b)| a <= b);
                if all_ordered {
                    assert_eq!(air.active_rows(), oracle::active_rows(&air));
                }
                if pairs.iter().all(|&(a, b)| a <= rows && b <= rows) {
                    assert_eq!(air.gate(&x), oracle::gate(&air, &x));
                    checked_gates += 1;
                }
                for _ in 0..8 {
                    let row = next_u32() % (rows + 2);
                    assert_eq!(air.is_active(row), oracle::is_active(&air, row));
                }
                for digit in 0..(log_rows as u8 / 2) {
                    let q = next_u32() % (rows / 4 + 2);
                    let req = next_u32() % (rows + 2);
                    assert_eq!(
                        air.padding_fits(digit, q, req),
                        oracle::padding_fits(&air, digit, q, req)
                    );
                    checked_padding += 1;
                }
                checked_cases += 1;
            }
        }
        assert!(checked_cases >= 880);
        assert!(checked_padding >= 3000);
        assert!(checked_gates >= 500);
    }
}
