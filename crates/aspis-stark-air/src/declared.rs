//! Shape suffix of an author-declared layout. See OWN-MASK.md.
use crate::{format::*, Air, Error};

fn check_group_order(bytes: &[u8], groups: usize) -> bool {
    let mut ok = true;
    let mut i = 1usize;
    while i < groups && ok {
        if rd_u16(bytes, 2 * i) >= rd_u16(bytes, 2 * i + 2) {
            ok = false;
        } else {
            i += 1;
        }
    }
    ok
}

fn check_block_coverage(bytes: &[u8], at: usize, blocks: usize, groups: usize) -> bool {
    let mut used = 0u32;
    let mut ok = true;
    let mut i = 0usize;
    while i < blocks && ok {
        let g = bytes[at + i] as usize;
        if g >= groups {
            ok = false;
        } else {
            used |= 1u32 << g;
            i += 1;
        }
    }
    ok && used == (1u32 << groups) - 1
}

fn check_pairs_positions(positions: &[u8], blocks: usize, n: usize) -> bool {
    let mut next = 0usize;
    let mut rounds = 0usize;
    let mut ok = true;
    let mut off = 0usize;
    while off < positions.len() && ok {
        let start = rd_u16(positions, off) as usize;
        let stride = rd_u16(positions, off + 2) as usize;
        let count = positions[off + 4] as usize;
        if start < next || stride < 2 || count == 0 {
            ok = false;
        } else {
            next = start + (count - 1) * stride + 2;
            if next > blocks {
                ok = false;
            } else {
                rounds += count;
                off += 5;
            }
        }
    }
    ok && rounds == n
}

fn check_table_positions(positions: &[u8], blocks: usize) -> bool {
    let mut next = 0usize;
    let mut ok = true;
    let mut off = 0usize;
    let limit = blocks * 16;
    while off < positions.len() && ok {
        let j = rd_u16(positions, off) as usize;
        if j < next || j >= limit {
            ok = false;
        } else {
            next = j + 1;
            off += 2;
        }
    }
    ok
}

impl Air<'_> {
    pub fn declared(&self) -> bool {
        self.flags & FLAG_DECLARED as u32 != 0
    }

    pub(crate) fn declaration(&self) -> &[u8] {
        let at = self.sec_start[SEC_SHAPE];
        &self.bytes[at + self.fixed_shape()..at + self.sec_len[SEC_SHAPE]]
    }

    /// Called after checking Shape length, n, tau and the protocol fields.
    #[inline(never)]
    pub fn check_declaration(&self) -> Result<(), Error> {
        let n = self.log_rows as usize;
        let width = self.sumcheck_degree as usize + 1;
        if n > 16 || !self.zk || self.n_c1 != 1 || self.mask_col + 1 != self.n_cols {
            return Err(Error::Masking);
        }
        let blocks = 1usize << (n - 4);
        let bytes = self.declaration();
        let groups = bytes[1] as usize;
        let at = 2 + groups * 2;
        if groups == 0 || groups > 16 || bytes.len() < at + blocks {
            return Err(Error::Masking);
        }
        if !check_group_order(bytes, groups) {
            return Err(Error::Masking);
        }
        if !check_block_coverage(bytes, at, blocks, groups) {
            return Err(Error::Masking);
        }
        let positions = &bytes[at + blocks..];
        let kind = bytes[0];
        if kind == 0 && width <= 32 && width % 2 == 0 && positions.len() % 5 == 0 {
            if !check_pairs_positions(positions, blocks, n) {
                return Err(Error::Masking);
            }
        } else if kind == 1 && positions.len() == 2 * n * width {
            if !check_table_positions(positions, blocks) {
                return Err(Error::Masking);
            }
        } else {
            return Err(Error::Masking);
        }
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use alloc::{vec, vec::Vec};

    /// Verbatim pre-refactor `check_declaration` kept as a differential oracle.
    mod oracle {
        use crate::{format::*, Air, Error};

        pub fn check_declaration(air: &Air<'_>) -> Result<(), Error> {
            let n = air.log_rows as usize;
            let width = air.sumcheck_degree as usize + 1;
            if n > 16 || !air.zk || air.n_c1 != 1 || air.mask_col + 1 != air.n_cols {
                return Err(Error::Masking);
            }
            let blocks = 1usize << (n - 4);
            let bytes = air.declaration();
            let groups = bytes[1] as usize;
            let at = 2 + groups * 2;
            if !(1..=16).contains(&groups) || bytes.len() < at + blocks {
                return Err(Error::Masking);
            }
            for i in 1..groups {
                if rd_u16(bytes, 2 * i) >= rd_u16(bytes, 2 * i + 2) {
                    return Err(Error::Masking);
                }
            }
            let mut used = 0u32;
            for &g in &bytes[at..at + blocks] {
                if g as usize >= groups {
                    return Err(Error::Masking);
                }
                used |= 1 << g;
            }
            if used != (1 << groups) - 1 {
                return Err(Error::Masking);
            }
            let positions = &bytes[at + blocks..];
            let mut next = 0;
            match bytes[0] {
                0 if width <= 32 && width % 2 == 0 && positions.len() % 5 == 0 => {
                    let mut rounds = 0;
                    for run in positions.chunks_exact(5) {
                        let start = rd_u16(run, 0) as usize;
                        let stride = rd_u16(run, 2) as usize;
                        let count = run[4] as usize;
                        if start < next || stride < 2 || count == 0 {
                            return Err(Error::Masking);
                        }
                        next = start + (count - 1) * stride + 2;
                        if next > blocks {
                            return Err(Error::Masking);
                        }
                        rounds += count;
                    }
                    if rounds != n {
                        return Err(Error::Masking);
                    }
                }
                1 if positions.len() == 2 * n * width => {
                    for pair in positions.chunks_exact(2) {
                        let j = rd_u16(pair, 0) as usize;
                        if j < next || j >= blocks * 16 {
                            return Err(Error::Masking);
                        }
                        next = j + 1;
                    }
                }
                _ => return Err(Error::Masking),
            }
            Ok(())
        }
    }

    fn make_declared_air<'a>(
        buf: &'a mut Vec<u8>,
        log_rows: u32,
        sumcheck_degree: u32,
        zk: bool,
        n_c1: u32,
        mask_col: u32,
        n_cols: u32,
        decl: &[u8],
    ) -> Air<'a> {
        buf.clear();
        let fixed = SHAPE_FIXED + 5 + log_rows as usize / 2;
        buf.resize(fixed, 0);
        buf.extend_from_slice(decl);
        let mut sec_start = [0usize; N_SECTIONS];
        let mut sec_len = [0usize; N_SECTIONS];
        sec_start[SEC_SHAPE] = 0;
        sec_len[SEC_SHAPE] = buf.len();
        Air {
            bytes: buf.as_slice(),
            version: 2,
            flags: FLAG_DECLARED as u32,
            masked: false,
            sec_start,
            sec_len,
            log_rows,
            n_base: n_cols.saturating_sub(n_c1),
            n_c2: 0,
            n_c1,
            n_cols,
            n_open: 1,
            sumcheck_degree,
            pre_c2: 0,
            post_c2: 0,
            zk,
            mask_col,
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

    fn build_valid_pairs_decl(n: usize, groups: usize) -> Vec<u8> {
        let blocks = 1usize << (n - 4);
        let mut out = Vec::new();
        out.push(0); // pairs kind
        out.push(groups as u8);
        for g in 0..groups {
            out.extend_from_slice(&((g as u16) * 3 + 1).to_le_bytes());
        }
        for b in 0..blocks {
            out.push((b % groups) as u8);
        }
        // Pack runs of stride 2 covering `n` rounds if 2 * n <= blocks.
        out.extend_from_slice(&0u16.to_le_bytes());
        out.extend_from_slice(&2u16.to_le_bytes());
        out.push(n as u8);
        out
    }

    fn build_valid_table_decl(n: usize, width: usize, groups: usize) -> Vec<u8> {
        let blocks = 1usize << (n - 4);
        let mut out = Vec::new();
        out.push(1); // table kind
        out.push(groups as u8);
        for g in 0..groups {
            out.extend_from_slice(&((g as u16) * 2 + 5).to_le_bytes());
        }
        for b in 0..blocks {
            out.push((b % groups) as u8);
        }
        for i in 0..(n * width) {
            out.extend_from_slice(&(i as u16).to_le_bytes());
        }
        out
    }

    #[test]
    fn check_declaration_differential_oracle() {
        let mut rng: u64 = 0xdead_beef_cafe_babe;
        let mut next_u64 = || -> u64 {
            rng ^= rng << 13;
            rng ^= rng >> 7;
            rng ^= rng << 17;
            rng
        };

        let mut buf = Vec::new();
        let mut ok_count = 0usize;
        let mut err_count = 0usize;

        let mut check = |n: u32, deg: u32, zk: bool, c1: u32, mcol: u32, ncols: u32, decl: &[u8]| {
            let air = make_declared_air(&mut buf, n, deg, zk, c1, mcol, ncols, decl);
            let got = air.check_declaration();
            let want = oracle::check_declaration(&air);
            assert_eq!(got, want, "mismatch n={n} deg={deg} decl={decl:?}");
            if got.is_ok() {
                ok_count += 1;
            } else {
                err_count += 1;
            }
        };

        // 1. Header guard combinations (n > 16, !zk, n_c1 != 1, mask_col + 1 != n_cols).
        let valid8 = build_valid_pairs_decl(8, 2);
        for &n in &[8u32, 16, 17, 18] {
            for zk in [false, true] {
                for c1 in [0u32, 1, 2] {
                    for mcol in [3u32, 4] {
                        check(n, 3, zk, c1, mcol, 5, &valid8);
                    }
                }
            }
        }

        // 2. Valid pairs & table declarations + exhaustive single-byte mutations & truncations.
        let mut seeds: Vec<(u32, u32, Vec<u8>)> = Vec::new();
        for &(n, groups) in &[(8usize, 1usize), (8, 4), (10, 8), (10, 16)] {
            seeds.push((n as u32, 3, build_valid_pairs_decl(n, groups)));
            seeds.push((n as u32, 7, build_valid_pairs_decl(n, groups)));
            seeds.push((n as u32, 2, build_valid_table_decl(n, 3, groups)));
            seeds.push((n as u32, 5, build_valid_table_decl(n, 6, groups)));
        }
        // Also multi-run pairs declaration.
        {
            let mut d = build_valid_pairs_decl(10, 4);
            d.truncate(d.len() - 5);
            // 3 runs: (0, stride 2, count 4), (10, stride 3, count 3), (20, stride 2, count 3) -> 10 rounds
            for (s, st, c) in [(0u16, 2u16, 4u8), (10, 3, 3), (20, 2, 3)] {
                d.extend_from_slice(&s.to_le_bytes());
                d.extend_from_slice(&st.to_le_bytes());
                d.push(c);
            }
            seeds.push((10, 3, d));
        }

        for (n, deg, seed) in &seeds {
            check(*n, *deg, true, 1, 4, 5, seed);
            for cut in 2..seed.len() {
                check(*n, *deg, true, 1, 4, 5, &seed[..cut]);
            }
            for pos in 0..seed.len() {
                for &val in &[0u8, 1, 2, 15, 16, 17, 0xff, seed[pos] ^ 1] {
                    let mut m = seed.clone();
                    m[pos] = val;
                    check(*n, *deg, true, 1, 4, 5, &m);
                }
            }
        }

        // 3. 20,000 randomized and mutated declarations across both kinds.
        for trial in 0..20_000usize {
            let (n, deg, ref seed) = seeds[trial % seeds.len()];
            let mut m = seed.clone();
            if trial % 3 == 0 {
                let flips = 1 + (next_u64() as usize % 5);
                for _ in 0..flips {
                    let pos = (next_u64() as usize) % m.len();
                    m[pos] = (next_u64() & 0xff) as u8;
                }
                let deg2 = if trial % 6 == 0 { (next_u64() % 40) as u32 } else { deg };
                check(n, deg2, true, 1, 4, 5, &m);
            } else if trial % 3 == 1 {
                let len = 2 + (next_u64() as usize % 128);
                let mut r = vec![0u8; len];
                for b in &mut r {
                    *b = (next_u64() & 0xff) as u8;
                }
                r[0] = (next_u64() % 3) as u8;
                r[1] = (next_u64() % 18) as u8;
                check(n, deg, true, 1, 4, 5, &r);
            } else {
                // Valid seed with extra trailing bytes or slightly perturbed width.
                if trial % 2 == 0 {
                    m.push((next_u64() & 0xff) as u8);
                }
                check(n, deg, true, 1, 4, 5, &m);
            }
        }

        assert!(ok_count >= 500, "ok_count={ok_count}");
        assert!(err_count >= 25_000, "err_count={err_count}");
    }
}
