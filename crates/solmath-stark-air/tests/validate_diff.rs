//! Differential test comparing the split validator (including rule S12) against
//! the verbatim pre-split `validate_impl` oracle (commit `d13ac37aa2b`) on at
//! least 200,000 inputs: every valid fixture description, truncations,
//! exhaustive single-byte mutations, deep multi-byte mutations, and random
//! buffers.
//!
//! The ONLY permitted difference between the preserved old validator and the
//! current validator is old verdict `Ok(_)` and new verdict
//! `Err(Error::ScopeDomains)` (S12 refusal). Every other `Ok`/`Err` verdict and
//! every `Located` error location must agree identically.
#![cfg(feature = "builder")]

mod common;

#[cfg(test)]
#[allow(dead_code, clippy::all)]
mod oracle {
    use solmath_stark_air::air::{table_view, view, Air, Error, TableView};
    use solmath_stark_air::cu;
    use solmath_stark_air::format::*;
    use solmath_stark_air::validate::{Info, Located};

    /// Per-coordinate degree bounds: byte lane `j` of the four words is the bound
    /// in `alpha_j` (`j < 32`), packed so that the coordinate-wise maximum and the
    /// saturating sum run on whole words.
    type Deg = [u64; 4];
    const ZERO_DEG: Deg = [0u64; 4];
    const HI: u64 = 0x8080_8080_8080_8080;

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
            dset(&mut o, j, dget(a, j).saturating_mul(k));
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

    /// Strictly increasing check for a list of little-endian u16 or u8 values.
    fn check_rowset(air: &Air, at: usize) -> Result<(), Error> {
        let b = air.bytes;
        let n = air.log_rows;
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
        // Group offsets for the ordering and disjointness checks.
        let mut goff = [0usize; 64];
        let mut p = at + 2;
        let mut g = 0usize;
        while g < n_groups {
            goff[g] = p;
            let n_lo = rd_u8(b, p) as usize;
            if n_lo < 1 {
                return Err(Error::RowSet);
            }
            let mut i = 0usize;
            while i < n_lo {
                let v = rd_u8(b, p + 1 + i) as u32;
                if v >= lo_lim || (i > 0 && v <= rd_u8(b, p + i) as u32) {
                    return Err(Error::RowSet);
                }
                i += 1;
            }
            p += 1 + n_lo;
            let n_hi = rd_u16(b, p) as usize;
            if n_hi < 1 {
                return Err(Error::RowSet);
            }
            let mut i = 0usize;
            while i < n_hi {
                let v = rd_u16(b, p + 2 + 2 * i) as u32;
                if v >= hi_lim || (i > 0 && v <= rd_u16(b, p + 2 * i) as u32) {
                    return Err(Error::RowSet);
                }
                i += 1;
            }
            p += 2 + 2 * n_hi;
            g += 1;
        }
        // Lexicographic order of lo lists.
        let mut g = 1usize;
        while g < n_groups {
            let a = goff[g - 1];
            let c = goff[g];
            let la = rd_u8(b, a) as usize;
            let lc = rd_u8(b, c) as usize;
            let mut i = 0usize;
            let mut ordered = false;
            let mut decided = false;
            while i < la && i < lc && !decided {
                let va = rd_u8(b, a + 1 + i);
                let vc = rd_u8(b, c + 1 + i);
                if va != vc {
                    ordered = va < vc;
                    decided = true;
                }
                i += 1;
            }
            if !decided {
                ordered = la < lc;
            }
            if !ordered {
                return Err(Error::RowSet);
            }
            g += 1;
        }
        // Disjointness: groups sharing a lo value must have disjoint hi lists.
        let mut g1 = 0usize;
        while g1 < n_groups {
            let mut g2 = g1 + 1;
            while g2 < n_groups {
                if lists_intersect_u8(b, goff[g1], goff[g2]) {
                    let h1 = goff[g1] + 1 + rd_u8(b, goff[g1]) as usize;
                    let h2 = goff[g2] + 1 + rd_u8(b, goff[g2]) as usize;
                    if lists_intersect_u16(b, h1, h2) {
                        return Err(Error::RowSet);
                    }
                }
                g2 += 1;
            }
            g1 += 1;
        }
        Ok(())
    }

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

    fn check_table(air: &Air, t: &TableView) -> Result<(), Error> {
        let b = air.bytes;
        let n = air.log_rows;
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
                if a as usize >= w || c as usize >= w || start[c as usize] != start[a as usize] + len[a as usize] {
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
        if t.n_entries < 1 || t.n_entries > MAX_ENTRIES {
            return Err(Error::LogUp);
        }
        if t.runs {
            return check_runs(air, t);
        }
        let mut prev: u64 = 0;
        let mut group_key: u64 = u64::MAX;
        let mut group_count = 0u32;
        let mut e = 0usize;
        while e < t.n_entries as usize {
            let at = t.entries_at + ENTRY_BYTES * e;
            let side = rd_u8(b, at) as u32;
            let block = rd_u16(b, at + 1) as u32;
            let lo = rd_u8(b, at + 3) as u32;
            check_entry(air, t, side, block, lo, rd_u32(b, at + 4), rd_u8(b, at + 8) as u32, rd_u8(b, at + 9), rd_u16(b, at + 10) as u32)?;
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

    /// Field rules of one entry (section 3.8), shared by both encodings.
    #[allow(clippy::too_many_arguments)]
    fn check_entry(air: &Air, t: &TableView, side: u32, block: u32, lo: u32, delta: u32, win: u32, cond: u8, cp: u32) -> Result<(), Error> {
        let n = air.log_rows;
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
            if cp >= air.n_pub || air.bytes[air.pub_types + cp as usize] != PUB_BIT {
                return Err(Error::LogUp);
            }
        } else {
            return Err(Error::LogUp);
        }
        Ok(())
    }

    /// Version-2 run encoding (section 3.8.1): runs strictly increasing in
    /// `(side, lo, window, cond, cond_pub)`, each with at least one entry, blocks
    /// strictly increasing inside a run and distinct inside a `(side, lo)` group,
    /// at most 256 entries per group, and the run counts summing to `n_entries`.
    fn check_runs(air: &Air, t: &TableView) -> Result<(), Error> {
        let b = air.bytes;
        if t.n_runs < 1 || t.n_runs > t.n_entries {
            return Err(Error::LogUp);
        }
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
            let key = ((side as u64) << 48) | ((lo as u64) << 40) | ((win as u64) << 32) | ((cond as u64) << 16) | cp as u64;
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
            let mut prev_block = 0u32;
            let mut i = 0u32;
            while i < count {
                let block = rd_u16(b, p) as u32;
                check_entry(air, t, side, block, lo, rd_u32(b, p + 2), win, cond, cp)?;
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
            group_count += count;
            if group_count > MAX_GROUP_ENTRIES {
                return Err(Error::LogUp);
            }
            total += count;
            r += 1;
        }
        if total != t.n_entries || p != t.end {
            return Err(Error::LogUp);
        }
        Ok(())
    }

    const P_M31: u32 = 0x7fff_ffff;

    struct Checker<'a, const TRACK: bool> {
        n_regs: usize,
        def: Vec<bool>,
        deg: Vec<Deg>,
        loc_reg: &'a mut Option<u16>,
    }

    impl<const TRACK: bool> Checker<'_, TRACK> {
        fn read(&mut self, r: u16) -> Result<Deg, Error> {
            let ru = r as usize;
            if ru >= self.n_regs {
                if TRACK {
                    *self.loc_reg = Some(r);
                }
                return Err(Error::Register);
            }
            if !self.def[ru] {
                if TRACK {
                    *self.loc_reg = Some(r);
                }
                return Err(Error::Undefined);
            }
            Ok(self.deg[ru])
        }

        /// Maximum degree over the block `x[0..m]`, checking range and definedness.
        fn read_block(&mut self, x: u16, m: usize) -> Result<Deg, Error> {
            let xu = x as usize;
            if m == 0 || xu + m > self.n_regs {
                if TRACK {
                    *self.loc_reg = Some(x);
                }
                return Err(Error::Register);
            }
            let mut d = ZERO_DEG;
            let mut i = 0usize;
            while i < m {
                if !self.def[xu + i] {
                    if TRACK {
                        *self.loc_reg = Some((xu + i) as u16);
                    }
                    return Err(Error::Undefined);
                }
                d = dmax(&d, &self.deg[xu + i]);
                i += 1;
            }
            Ok(d)
        }

        fn check_out(&mut self, d: u16, m: usize) -> Result<(), Error> {
            let du = d as usize;
            if m == 0 || du + m > self.n_regs {
                if TRACK {
                    *self.loc_reg = Some(d);
                }
                return Err(Error::Register);
            }
            if du < 2 {
                if TRACK {
                    *self.loc_reg = Some(d);
                }
                return Err(Error::ConstantRegister);
            }
            Ok(())
        }

        fn write(&mut self, d: u16, deg: Deg) -> Result<(), Error> {
            self.check_out(d, 1)?;
            self.def[d as usize] = true;
            self.deg[d as usize] = deg;
            Ok(())
        }

        fn write_block(&mut self, d: u16, m: usize, deg: Deg) -> Result<(), Error> {
            self.check_out(d, m)?;
            let mut i = 0usize;
            while i < m {
                self.def[d as usize + i] = true;
                self.deg[d as usize + i] = deg;
                i += 1;
            }
            Ok(())
        }
    }

    #[inline(always)]
    fn overlaps(d: u16, m: usize, x: u16, k: usize) -> bool {
        let (d, x) = (d as usize, x as usize);
        d < x + k && x < d + m
    }

    /// Check a scalar reference and return Ok if it names a constant or a base/bit public.
    fn check_sref(air: &Air, sr: u32) -> Result<(), Error> {
        if sr < P_M31 {
            return Ok(());
        }
        if sr < PUB_REF {
            return Err(Error::Operand);
        }
        let p = sr - PUB_REF;
        if p >= air.n_pub || air.bytes[air.pub_types + p as usize] == PUB_EXT {
            return Err(Error::Index);
        }
        Ok(())
    }

    fn check_bref(air: &Air, br: u32, k: u32) -> Result<(), Error> {
        if br < PUB_REF {
            if br as u64 + k as u64 > air.n_const as u64 {
                return Err(Error::Index);
            }
            return Ok(());
        }
        let p = br - PUB_REF;
        if p as u64 + k as u64 > air.n_pub as u64 {
            return Err(Error::Index);
        }
        let mut i = 0u32;
        while i < k {
            if air.bytes[air.pub_types + (p + i) as usize] == PUB_EXT {
                return Err(Error::Index);
            }
            i += 1;
        }
        Ok(())
    }

    fn check_bit_pub(air: &Air, p: u32) -> Result<(), Error> {
        if p >= air.n_pub || air.bytes[air.pub_types + p as usize] != PUB_BIT {
            return Err(Error::Index);
        }
        Ok(())
    }

    /// Degree of the POS2 outputs, following section 4.7.
    /// Degrees of the seven `POS2` outputs (section 6). Every step is a
    /// coordinate-wise maximum or a scaling, so the block maxima below suffice:
    /// `zall` over `z[0..24]`, `z0 = z[0]`, `xr` over `x[0..rate]`, `sall` over `s[0..24]`.
    #[inline(never)]
    fn pos2_degree(zall: &Deg, z0: &Deg, xr: &Deg, sall: &Deg, u: &[Deg], blk: &Deg, loc: &[Deg]) -> [Deg; 7] {
        let lmax = |idx: &[usize]| -> Deg {
            let mut m = ZERO_DEG;
            let mut i = 0usize;
            while i < idx.len() {
                m = dmax(&m, &loc[idx[i]]);
                i += 1;
            }
            m
        };
        // Leading: absorption, E, two full steps.
        let a = dscale(&dmax(zall, xr), 5);
        let lead = dscale(&a, 5);
        // Full.
        let cf = lmax(&[1, 9, 10]);
        let m = dscale(&dmax(zall, &cf), 5);
        let full = dscale(&dmax(&m, &cf), 5);
        // Quad.
        let cq = lmax(&[2, 3, 4, 5]);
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
        // Double.
        let cd = lmax(&[6, 7, 8]);
        let e0 = dscale(&dmax(z0, &cd), 5);
        let afterd = dmax(&e0, zall);
        let dbl = dmax(&dscale(&dmax(&afterd, &cd), 5), &afterd);
        let mut km = dadd(&loc[0], &dmax(sall, &lead));
        km = dmax(&km, &dadd(&cf, &dmax(sall, &full)));
        km = dmax(&km, &dadd(&cq, &dmax(sall, &quad)));
        km = dmax(&km, &dadd(&cd, &dmax(sall, &dbl)));
        let mut out = [ZERO_DEG; 7];
        let mut g = 0usize;
        while g < 6 {
            out[g] = dadd(blk, &km);
            g += 1;
        }
        out[6] = dadd(blk, &dadd(&cq, &dmax(&r1, &dmax(&r2, &r3))));
        out
    }

    /// Validate a description. On success every register, column, challenge,
    /// public, constant, table and row access of `evaluate` is in range.
    #[inline(never)]
    pub fn validate(bytes: &[u8]) -> Result<Info, Error> {
        let mut loc = Located::default();
        validate_impl::<false>(bytes, &mut loc)
    }

    /// Validate a description, returning the error together with its byte offset,
    /// section, instruction index and register where applicable (off the on-chain path).
    pub fn validate_located(bytes: &[u8]) -> Result<Info, (Error, Located)> {
        let mut loc = Located::default();
        validate_impl::<true>(bytes, &mut loc).map_err(|e| (e, loc))
    }

    fn validate_impl<const TRACK: bool>(bytes: &[u8], loc: &mut Located) -> Result<Info, Error> {
        let air = match view(bytes) {
            Ok(a) => a,
            Err(e) => {
                if TRACK {
                    loc.section = Some("Header");
                    loc.offset = Some(0);
                }
                return Err(e);
            }
        };
        let b = air.bytes;
        let n = air.log_rows;

        // Shape (the trace-shape restrictions of solmath-stark `Config::validate`).
        let sh = air.sec_start[SEC_SHAPE];
        if TRACK {
            loc.section = Some("Shape");
            loc.offset = Some(sh);
        }
        if n < MIN_LOG_ROWS || n > MAX_LOG_ROWS || n % 2 != 0 {
            return Err(Error::Shape);
        }
        if air.n_base < 1 || air.n_c2 < 1 || air.n_cols > MAX_COLS {
            return Err(Error::Shape);
        }
        if air.n_open < 1 || air.n_open as usize > MAX_OPEN {
            return Err(Error::Shape);
        }
        let digits = (n / 2) as usize;
        if !air.layout_length_ok() {
            return Err(Error::Length);
        }
        let mut open_kind = [0u8; MAX_OPEN];
        let mut o = 0usize;
        while o < air.n_open as usize {
            if TRACK {
                loc.offset = Some(sh + SHAPE_FIXED + 5 * o);
            }
            let kind = rd_u8(b, sh + SHAPE_FIXED + 5 * o);
            let param = rd_u32(b, sh + SHAPE_FIXED + 1 + 5 * o);
            let ok = match kind {
                OPEN_IDENTITY | OPEN_SUCCESSOR => param == 0,
                OPEN_XOR => param >= 1 && (param as u64) < (1u64 << n),
                _ => false,
            };
            if !ok || (o == 0 && kind != OPEN_IDENTITY) {
                return Err(Error::Shape);
            }
            let mut q = 0usize;
            while q < o {
                if rd_u8(b, sh + SHAPE_FIXED + 5 * q) == kind && rd_u32(b, sh + SHAPE_FIXED + 1 + 5 * q) == param {
                    return Err(Error::Shape);
                }
                q += 1;
            }
            if air.masked && kind == OPEN_XOR && param >= air.alignment() {
                return Err(Error::Masking);
            }
            open_kind[o] = kind;
            o += 1;
        }
        // tau: a permutation of 0 .. n/2.
        let tau_at = sh + SHAPE_FIXED + 5 * air.n_open as usize;
        let mut seen = 0u32;
        let mut k = 0usize;
        while k < digits {
            if TRACK {
                loc.offset = Some(tau_at + k);
            }
            let t = rd_u8(b, tau_at + k) as u32;
            if t as usize >= digits || seen & (1 << t) != 0 {
                return Err(Error::Shape);
            }
            seen |= 1 << t;
            k += 1;
        }

        // Protocol.
        let pr = air.sec_start[SEC_PROTOCOL];
        if TRACK {
            loc.section = Some("Protocol");
            loc.offset = Some(pr);
        }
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
        if air.sumcheck_degree < 2 {
            return Err(Error::Protocol);
        }
        if air.post_c2 < 1 || air.n_ch + n + 1 > MAX_SEMANTIC_ROWS {
            return Err(Error::Protocol);
        }
        match zk_byte {
            0 => {
                if air.mask_col != 0 {
                    return Err(Error::Protocol);
                }
            }
            1 => {
                if air.mask_col >= air.n_cols {
                    return Err(Error::Protocol);
                }
            }
            _ => return Err(Error::Protocol),
        }
        if air.declared() {
            air.check_declaration()?;
        }
        if air.masked {
            let rows = 1u32 << n;
            let h = n * (air.sumcheck_degree + 1);
            let points = air.n_open + 1 + ood_points as u32;
            let fibres = 4 * queries as u32;
            if !air.zk || air.n_c1 != 1 || air.mask_col + 1 != air.n_cols || air.n_c2 < 2
                || rows < h + points - 1 + fibres
                || !air.padding_fits(rd_u8(b, tau_at), queries as u32, 5 * points + fibres)
            {
                return Err(Error::Masking);
            }
        }
        if air.zc + n > air.n_ch || air.theta >= air.n_ch {
            return Err(Error::Protocol);
        }
        let mut s = 0usize;
        while s < 3 {
            if rd_u16(b, pr + 17 + 2 * s) == 0 {
                return Err(Error::Protocol);
            }
            s += 1;
        }
        if rd_u8(b, pr + 23) != 2 || rd_u8(b, pr + 24) != 2 {
            return Err(Error::Protocol);
        }
        // The two commitment trees C1 and C2 share one multiproof slot size
        // (the verifier core's parser requires it).
        if rd_u16(b, pr + 17) != rd_u16(b, pr + 19) {
            return Err(Error::Protocol);
        }
        if air.seed_len < 1
            || air.seed_len > MAX_SEED_DOMAIN_BYTES as usize
            || air.opening_len < 1
            || air.opening_len > MAX_DOMAIN_BYTES as usize
        {
            return Err(Error::Protocol);
        }

        // Public inputs: types in range, extension inputs last.
        if TRACK {
            loc.section = Some("PublicInputs");
            loc.offset = Some(air.sec_start[SEC_PUBLIC]);
        }
        if air.n_pub > MAX_PUB {
            return Err(Error::PublicTypes);
        }
        let mut p = 0u32;
        while p < air.n_pub {
            if TRACK {
                loc.offset = Some(air.pub_types + p as usize);
            }
            let t = b[air.pub_types + p as usize];
            if t > PUB_EXT || (p >= air.n_small && t != PUB_EXT) {
                return Err(Error::PublicTypes);
            }
            p += 1;
        }

        // Constants.
        if TRACK {
            loc.section = Some("Constants");
            loc.offset = Some(air.sec_start[SEC_CONST]);
        }
        if air.n_const > MAX_CONST {
            return Err(Error::Constant);
        }
        let mut i = 0usize;
        while i < air.n_const as usize {
            if TRACK {
                loc.offset = Some(air.const_at + 4 * i);
            }
            if rd_u32(b, air.const_at + 4 * i) >= P_M31 {
                return Err(Error::Constant);
            }
            i += 1;
        }

        // Poseidon2.
        let po = air.sec_start[SEC_POSEIDON];
        if TRACK {
            loc.section = Some("Poseidon2");
            loc.offset = Some(po);
        }
        if b[po] > 1 {
            return Err(Error::Poseidon);
        }
        if air.poseidon_present {
            let mut i = 0usize;
            while i < 2 * POSEIDON_RC_EXT + POSEIDON_RC_INT {
                if TRACK {
                    loc.offset = Some(air.poseidon_at + 4 * i);
                }
                if rd_u32(b, air.poseidon_at + 4 * i) >= P_M31 {
                    return Err(Error::Poseidon);
                }
                i += 1;
            }
            let sh_at = air.poseidon_at + 4 * (2 * POSEIDON_RC_EXT + POSEIDON_RC_INT);
            let mut i = 0usize;
            while i < POSEIDON_SHIFTS {
                if TRACK {
                    loc.offset = Some(sh_at + i);
                }
                if b[sh_at + i] > MAX_SHIFT {
                    return Err(Error::Poseidon);
                }
                i += 1;
            }
        }

        // Row sets and tables.
        if TRACK {
            loc.section = Some("RowSets");
            loc.offset = Some(air.sec_start[SEC_ROWSETS]);
        }
        let mut s = 0usize;
        while s < air.n_sets as usize {
            if TRACK {
                loc.offset = Some(air.set_at[s]);
            }
            check_rowset(&air, air.set_at[s])?;
            s += 1;
        }
        if TRACK {
            loc.section = Some("LogUpTables");
            loc.offset = Some(air.sec_start[SEC_LOGUP]);
        }
        let mut tables: [Option<TableView>; 4] = [None; 4];
        let mut t = 0usize;
        while t < air.n_tables as usize {
            if TRACK {
                loc.offset = Some(air.table_at[t]);
            }
            let tv = table_view(b, air.table_at[t])?;
            check_table(&air, &tv)?;
            tables[t] = Some(tv);
            t += 1;
        }

        // Program.
        if TRACK {
            loc.section = Some("Program");
            loc.offset = Some(air.sec_start[SEC_PROGRAM]);
        }
        let n_regs = air.n_regs as usize;
        if n_regs < 2 || air.n_regs > MAX_REGS || air.n_instr < 1 || air.n_instr > MAX_INSTR {
            return Err(Error::ProgramHeader);
        }
        let mut ck = Checker::<TRACK> { n_regs, def: vec![false; n_regs], deg: vec![ZERO_DEG; n_regs], loc_reg: &mut loc.register };
        ck.def[0] = true;
        ck.def[1] = true;
        let code = &b[air.code_at..air.code_end];
        let mut pc = 0usize;
        let mut n_emit = 0u32;
        let mut n_lanes_instr = 0u32;
        let mut n_sum = 0u32;
        // Helper sums: two per LOGUP helper column (the `h` and `(1 - act) h` terms).
        let mut helpers = 0u32;
        let mut cdeg = ZERO_DEG;
        let mut sdeg = ZERO_DEG;
        let mut cu_total: u64 = 0;
        // Gate ledger of the ceiling (section 7): [bit = 1, bit = 0] per input.
        let mut ledger: Vec<[u64; 2]> = vec![[0u64; 2]; air.n_pub as usize];
        let mut left = air.n_instr;
        let full_deg = {
            let mut d = ZERO_DEG;
            let mut j = 0usize;
            while j < n as usize {
                dset(&mut d, j, 1);
                j += 1;
            }
            d
        };
        while left > 0 {
            if TRACK {
                loc.instr = Some(air.n_instr - left);
                loc.offset = Some(air.code_at + pc);
            }
            if pc >= code.len() {
                return Err(Error::Truncated);
            }
            let op = code[pc];
            let need = match op {
                OP_ADD | OP_SUB | OP_MUL => 7,
                OP_SQR | OP_SQSUB | OP_LDPUB | OP_LDCH => 5,
                OP_MULC | OP_ADDC | OP_FMA | OP_SEL => 9,
                OP_PACK4 => 11,
                OP_PMA => 15,
                OP_SUM | OP_LINC => 4,
                OP_LDCOL => 6,
                OP_LDCOLS | OP_SELSUM => 8,
                OP_LDCHS | OP_LDK | OP_MULP | OP_ROWSEL => 7,
                OP_EMIT | OP_EMITSUM => 3,
                OP_SELPROD => 5,
                OP_DOTS => 6,
                OP_POS2 => 16,
                OP_LOGUP => 13,
                OP_LANES if air.flags & FLAG_LANES as u32 != 0 => 4,
                _ => return Err(Error::Opcode),
            };
            if pc + need > code.len() {
                return Err(Error::Truncated);
            }
            let ins = &code[pc..];
            let d = rd_u16(ins, 1);
            let len: usize;
            match op {
                OP_ADD | OP_SUB | OP_MUL => {
                    let a = ck.read(rd_u16(ins, 3))?;
                    let c = ck.read(rd_u16(ins, 5))?;
                    let deg = if op == OP_MUL { dadd(&a, &c) } else { dmax(&a, &c) };
                    ck.write(d, deg)?;
                    len = 7;
                }
                OP_SQR | OP_SQSUB => {
                    let a = ck.read(rd_u16(ins, 3))?;
                    ck.write(d, dscale(&a, 2))?;
                    len = 5;
                }
                OP_MULC | OP_ADDC => {
                    let a = ck.read(rd_u16(ins, 3))?;
                    if rd_u32(ins, 5) >= P_M31 {
                        return Err(Error::Operand);
                    }
                    ck.write(d, a)?;
                    len = 9;
                }
                OP_FMA => {
                    let a = ck.read(rd_u16(ins, 3))?;
                    let c = ck.read(rd_u16(ins, 5))?;
                    let e = ck.read(rd_u16(ins, 7))?;
                    ck.write(d, dmax(&dadd(&a, &c), &e))?;
                    len = 9;
                }
                OP_PACK4 => {
                    let mut m = ZERO_DEG;
                    let mut i = 0usize;
                    while i < 4 {
                        m = dmax(&m, &ck.read(rd_u16(ins, 3 + 2 * i))?);
                        i += 1;
                    }
                    ck.write(d, m)?;
                    len = 11;
                }
                OP_PMA => {
                    let acc = ck.read(rd_u16(ins, 3))?;
                    let sdg = ck.read(rd_u16(ins, 5))?;
                    let mut m = ZERO_DEG;
                    let mut i = 0usize;
                    while i < 4 {
                        m = dmax(&m, &ck.read(rd_u16(ins, 7 + 2 * i))?);
                        i += 1;
                    }
                    ck.write(d, dmax(&acc, &dadd(&sdg, &m)))?;
                    len = 15;
                }
                OP_SUM => {
                    let m = rd_u8(ins, 3) as usize;
                    if m < 1 {
                        return Err(Error::Operand);
                    }
                    len = 4 + 2 * m;
                    if pc + len > code.len() {
                        return Err(Error::Truncated);
                    }
                    let mut dg = ZERO_DEG;
                    let mut t = 0usize;
                    while t < m {
                        dg = dmax(&dg, &ck.read(rd_u16(ins, 4 + 2 * t))?);
                        t += 1;
                    }
                    ck.write(d, dg)?;
                }
                OP_LINC => {
                    let m = rd_u8(ins, 3) as usize;
                    if m < 1 {
                        return Err(Error::Operand);
                    }
                    len = 4 + LINC_TERM_BYTES * m;
                    if pc + len > code.len() {
                        return Err(Error::Truncated);
                    }
                    let mut dg = ZERO_DEG;
                    let mut t = 0usize;
                    while t < m {
                        let at = 4 + LINC_TERM_BYTES * t;
                        dg = dmax(&dg, &ck.read(rd_u16(ins, at))?);
                        check_sref(&air, rd_u32(ins, at + 2))?;
                        t += 1;
                    }
                    ck.write(d, dg)?;
                }
                OP_LDCOL => {
                    let col = rd_u16(ins, 3) as u32;
                    let o = rd_u8(ins, 5) as u32;
                    if col >= air.n_cols || o >= air.n_open {
                        return Err(Error::Index);
                    }
                    if (air.masked && col + 1 > air.n_cols - 3) || (air.declared() && col + 1 > air.mask_col) {
                        return Err(Error::Masking);
                    }
                    ck.write(d, opening_degree(open_kind[o as usize], n as usize))?;
                    len = 6;
                }
                OP_LDCOLS => {
                    let col = rd_u16(ins, 3) as u32;
                    let m = rd_u16(ins, 5) as u32;
                    let o = rd_u8(ins, 7) as u32;
                    if m < 1 {
                        return Err(Error::Operand);
                    }
                    if col + m > air.n_cols || o >= air.n_open {
                        return Err(Error::Index);
                    }
                    if (air.masked && col + m > air.n_cols - 3) || (air.declared() && col + m > air.mask_col) {
                        return Err(Error::Masking);
                    }
                    ck.write_block(d, m as usize, opening_degree(open_kind[o as usize], n as usize))?;
                    len = 8;
                }
                OP_LDPUB => {
                    if rd_u16(ins, 3) as u32 >= air.n_pub {
                        return Err(Error::Index);
                    }
                    ck.write(d, ZERO_DEG)?;
                    len = 5;
                }
                OP_LDCH => {
                    if rd_u16(ins, 3) as u32 >= air.n_ch {
                        return Err(Error::Index);
                    }
                    ck.write(d, ZERO_DEG)?;
                    len = 5;
                }
                OP_LDCHS => {
                    let i = rd_u16(ins, 3) as u32;
                    let m = rd_u16(ins, 5) as u32;
                    if m < 1 {
                        return Err(Error::Operand);
                    }
                    if i + m > air.n_ch {
                        return Err(Error::Index);
                    }
                    ck.write_block(d, m as usize, ZERO_DEG)?;
                    len = 7;
                }
                OP_LDK => {
                    if rd_u32(ins, 3) >= P_M31 {
                        return Err(Error::Operand);
                    }
                    ck.write(d, ZERO_DEG)?;
                    len = 7;
                }
                OP_MULP => {
                    let a = ck.read(rd_u16(ins, 3))?;
                    check_sref(&air, PUB_REF + rd_u16(ins, 5) as u32)?;
                    ck.write(d, a)?;
                    len = 7;
                }
                OP_SEL => {
                    check_bit_pub(&air, rd_u16(ins, 3) as u32)?;
                    let a = ck.read(rd_u16(ins, 5))?;
                    let c = ck.read(rd_u16(ins, 7))?;
                    ck.write(d, dmax(&a, &c))?;
                    len = 9;
                }
                OP_EMIT | OP_EMITSUM => {
                    let a = ck.read(d)?;
                    if op == OP_EMIT {
                        cdeg = dmax(&cdeg, &a);
                        n_emit += 1;
                    } else {
                        sdeg = dmax(&sdeg, &a);
                        n_sum += 1;
                    }
                    len = 3;
                }
                OP_SELPROD => {
                    let first = rd_u8(ins, 3) as u32;
                    let l = rd_u8(ins, 4) as u32;
                    if l < 1 || l > MAX_SEL_BITS || first + l > n {
                        return Err(Error::Operand);
                    }
                    let mut dg = ZERO_DEG;
                    let mut j = first;
                    while j < first + l {
                        dset(&mut dg, j as usize, 1);
                        j += 1;
                    }
                    ck.write_block(d, 1usize << l, dg)?;
                    len = 5;
                }
                OP_ROWSEL => {
                    if rd_u32(ins, 3) as u64 >= (1u64 << n) {
                        return Err(Error::Index);
                    }
                    ck.write(d, full_deg)?;
                    len = 7;
                }
                OP_SELSUM => {
                    let set = rd_u8(ins, 3) as u32;
                    if set >= air.n_sets {
                        return Err(Error::Index);
                    }
                    let at = air.set_at[set as usize];
                    let nl = rd_u8(b, at) as u32;
                    let hd = ck.read_block(rd_u16(ins, 4), 1usize << (n - nl))?;
                    let ld = ck.read_block(rd_u16(ins, 6), 1usize << nl)?;
                    ck.write(d, dadd(&hd, &ld))?;
                    len = 8;
                }
                OP_DOTS => {
                    let m = rd_u8(ins, 3) as usize;
                    let k = rd_u8(ins, 4) as u32;
                    let flags = rd_u8(ins, 5);
                    if m < 1 || k < 1 || k > MAX_DOT_K || flags > 1 {
                        return Err(Error::Operand);
                    }
                    len = 6 + DOTS_TERM_BYTES * m;
                    if pc + len > code.len() {
                        return Err(Error::Truncated);
                    }
                    let outs = k as usize + flags as usize;
                    ck.check_out(d, outs)?;
                    let mut dg = ZERO_DEG;
                    let mut t = 0usize;
                    while t < m {
                        let at = 6 + DOTS_TERM_BYTES * t;
                        let src = rd_u16(ins, at);
                        dg = dmax(&dg, &ck.read(src)?);
                        if overlaps(d, outs, src, 1) {
                            return Err(Error::Alias);
                        }
                        check_bref(&air, rd_u32(ins, at + 2), k)?;
                        let gate = rd_u8(ins, at + 6);
                        let gp = rd_u16(ins, at + 7) as u32;
                        if gate == 0 {
                            if gp != 0 {
                                return Err(Error::Operand);
                            }
                        } else if gate <= 2 {
                            check_bit_pub(&air, gp)?;
                        } else {
                            return Err(Error::Operand);
                        }
                        t += 1;
                    }
                    ck.write_block(d, outs, dg)?;
                }
                OP_LANES => {
                    n_lanes_instr += 1;
                    let m = rd_u8(ins, 3) as usize;
                    if m < 1 {
                        return Err(Error::Operand);
                    }
                    len = 4 + LANES_TERM_BYTES * m;
                    if pc + len > code.len() {
                        return Err(Error::Truncated);
                    }
                    let mut dg = ZERO_DEG;
                    // Worst-case accumulator: sum over terms of (p - 1) times the
                    // largest value of the scalar (section 4.10); must stay below 2^64.
                    let mut bound: u128 = 0;
                    let mut t = 0usize;
                    while t < m {
                        let at = 4 + LANES_TERM_BYTES * t;
                        dg = dmax(&dg, &ck.read(rd_u16(ins, at))?);
                        let sr = rd_u32(ins, at + 2);
                        check_sref(&air, sr)?;
                        let smax: u128 = if sr < P_M31 {
                            sr as u128
                        } else if air.bytes[air.pub_types + (sr - PUB_REF) as usize] == PUB_BIT {
                            1
                        } else {
                            (P_M31 - 1) as u128
                        };
                        bound += smax * (P_M31 - 1) as u128;
                        let gate = rd_u8(ins, at + 6);
                        let gp = rd_u16(ins, at + 7) as u32;
                        if gate == 0 {
                            if gp != 0 {
                                return Err(Error::Operand);
                            }
                        } else if gate <= 2 {
                            check_bit_pub(&air, gp)?;
                        } else {
                            return Err(Error::Operand);
                        }
                        t += 1;
                    }
                    if bound > u64::MAX as u128 {
                        return Err(Error::Operand);
                    }
                    ck.write(d, dg)?;
                }
                OP_POS2 => {
                    if !air.poseidon_present {
                        return Err(Error::NoPoseidon);
                    }
                    let regs_in = [
                        (rd_u16(ins, 3), 24usize),
                        (rd_u16(ins, 5), 24),
                        (rd_u16(ins, 7), 24),
                        (rd_u16(ins, 9), 3),
                        (rd_u16(ins, 11), 1),
                        (rd_u16(ins, 13), 16),
                    ];
                    let rate = rd_u8(ins, 15) as usize;
                    if rate > 24 {
                        return Err(Error::Operand);
                    }
                    ck.check_out(d, 7)?;
                    let mut i = 0usize;
                    while i < 6 {
                        ck.read_block(regs_in[i].0, regs_in[i].1)?;
                        if overlaps(d, 7, regs_in[i].0, regs_in[i].1) {
                            return Err(Error::Alias);
                        }
                        i += 1;
                    }
                    let zall = ck.read_block(regs_in[0].0, 24)?;
                    let sall = ck.read_block(regs_in[1].0, 24)?;
                    let xr = if rate == 0 { ZERO_DEG } else { ck.read_block(regs_in[2].0, rate)? };
                    let z0 = ck.deg[regs_in[0].0 as usize];
                    let blk = ck.deg[regs_in[4].0 as usize];
                    let ub = regs_in[3].0 as usize;
                    let lb = regs_in[5].0 as usize;
                    let od = pos2_degree(&zall, &z0, &xr, &sall, &ck.deg[ub..ub + 3], &blk, &ck.deg[lb..lb + 16]);
                    let mut g = 0usize;
                    while g < 7 {
                        ck.write(d + g as u16, od[g])?;
                        g += 1;
                    }
                    len = 16;
                }
                OP_LOGUP => {
                    let tbl = rd_u8(ins, 3) as u32;
                    let k = rd_u8(ins, 4) as usize;
                    if tbl >= air.n_tables {
                        return Err(Error::Index);
                    }
                    if k < 1 || k as u32 > MAX_LOGUP_K {
                        return Err(Error::Operand);
                    }
                    helpers += 2 * k as u32;
                    len = 13 + 6 * k;
                    if pc + len > code.len() {
                        return Err(Error::Truncated);
                    }
                    let tv = match tables[tbl as usize] {
                        Some(t) => t,
                        None => return Err(Error::Index),
                    };
                    ck.check_out(d, k)?;
                    let z = rd_u16(ins, 5);
                    let hi = rd_u16(ins, 7);
                    let lo = rd_u16(ins, 9);
                    let act = rd_u16(ins, 11);
                    let nh = 1usize << (n - tv.nl);
                    let nlo = 1usize << tv.nl;
                    let blocks = [(z, tv.n_lanes as usize), (hi, nh), (lo, nlo), (act, 1)];
                    let mut i = 0usize;
                    while i < 4 {
                        ck.read_block(blocks[i].0, blocks[i].1)?;
                        if overlaps(d, k, blocks[i].0, blocks[i].1) {
                            return Err(Error::Alias);
                        }
                        i += 1;
                    }
                    let zd = ck.read_block(z, tv.n_lanes as usize)?;
                    let rho = dadd(&ck.read_block(hi, nh)?, &ck.read_block(lo, nlo)?);
                    let actd = ck.read(act)?;
                    let mut hmax = ZERO_DEG;
                    let mut j = 0usize;
                    while j < k {
                        let at = 13 + 6 * j;
                        let mut q = 0usize;
                        while q < 3 {
                            let r = rd_u16(ins, at + 2 * q);
                            let dg = ck.read(r)?;
                            if overlaps(d, k, r, 1) {
                                return Err(Error::Alias);
                            }
                            if q == 2 {
                                hmax = dmax(&hmax, &dg);
                            }
                            q += 1;
                        }
                        j += 1;
                    }
                    // Degrees of section 4.8 (challenges have degree 0 in alpha only
                    // when loaded from the transcript; their register degree is used).
                    let mut chd = ZERO_DEG;
                    let mut j = 0usize;
                    while j < k {
                        let at = 13 + 6 * j;
                        chd = dmax(&chd, &ck.read(rd_u16(ins, at))?);
                        chd = dmax(&chd, &ck.read(rd_u16(ins, at + 2))?);
                        j += 1;
                    }
                    let lam_pow = dscale(&chd, MAX_WINDOW_LEN as u8);
                    let v = dadd(&rho, &dmax(&dadd(&lam_pow, &zd), &ZERO_DEG));
                    let delta = dmax(&v, &chd);
                    let np = tv.n_p as u8;
                    let nc = tv.n_c as u8;
                    let dp = dscale(&delta, np);
                    let dc = dscale(&delta, nc);
                    let npd = dadd(&rho, &dscale(&delta, np - 1));
                    let ncd = dadd(&rho, &dscale(&delta, nc - 1));
                    let inner = dmax(&dadd(&dp, &dmax(&dadd(&hmax, &dc), &ncd)), &dadd(&dc, &npd));
                    let od = dadd(&actd, &dadd(&dadd(&dp, &dc), &inner));
                    ck.write_block(d, k, od)?;
                }
                _ => return Err(Error::Opcode),
            }
            cu_total += cu::instruction_parts(&air, ins, &mut |p, gate, e| {
                ledger[p as usize][if gate == 1 { 0 } else { 1 }] += e;
            });
            pc += len;
            left -= 1;
        }
        if pc != code.len() {
            return Err(Error::Length);
        }
        if TRACK {
            loc.instr = None;
            loc.register = None;
            loc.offset = Some(air.sec_start[SEC_PROTOCOL]);
            loc.section = Some("Protocol");
        }
        // One encoding per AIR: FLAG_LANES exactly when a LANES occurs, FLAG_RUNS
        // only with a table.
        if (air.flags & FLAG_LANES as u32 != 0) != (n_lanes_instr > 0)
            || (air.flags & FLAG_RUNS as u32 != 0 && air.n_tables == 0)
        {
            return Err(Error::Reserved);
        }
        if n_emit < 1 || n_emit > MAX_EMIT || n_sum > MAX_SUM_TERMS {
            return Err(Error::EmitCount);
        }
        let gate_bits = if air.masked { n - air.alignment().trailing_zeros() } else { 0 };
        let mut degree = 0u32;
        let mut saturated = false;
        let mut j = 0usize;
        while j < n as usize {
            if dget(&cdeg, j) == 255 || dget(&sdeg, j) == 255 {
                saturated = true;
            }
            let c = dget(&cdeg, j) as u32 + 1;
            let s = dget(&sdeg, j) as u32;
            let m = c.max(s) + (j < gate_bits as usize) as u32;
            if m > degree {
                degree = m;
            }
            j += 1;
        }
        if degree > air.sumcheck_degree {
            return Err(Error::Degree);
        }
        cu_total += cu::gated_worst(&ledger) + cu::epilogue(&air);
        if cu_total > CU_LIMIT {
            return Err(Error::Ceiling);
        }

        // Soundness counts declared in the Protocol section.
        let mut links = 0u32;
        let mut link_degree = 0u32;
        let mut t = 0usize;
        while t < air.n_tables as usize {
            if let Some(tv) = tables[t] {
                let es = solmath_stark_air::air::table_entries(b, &tv);
                let mut e = 0usize;
                while e < es.len() {
                    if air.masked && !air.is_active(((es[e].block as u32) << tv.nl) | es[e].lo as u32) {
                        return Err(Error::Masking);
                    }
                    if (es[e].side as u32) < tv.n_p {
                        links += 1;
                    }
                    e += 1;
                }
                if tv.n_lanes > link_degree {
                    link_degree = tv.n_lanes;
                }
            }
            t += 1;
        }
        let pc_at = air.sec_start[SEC_PROTOCOL] + PROTOCOL_COUNTS;
        if rd_u16(b, pc_at) as u32 != n_emit
            || rd_u16(b, pc_at + 2) as u32 != helpers
            || rd_u16(b, pc_at + 4) as u32 != links
            || rd_u8(b, pc_at + 6) as u32 != link_degree
        {
            return Err(Error::Counts);
        }
        // Rule 11, S11: degrees saturate at 255 (u8), so a computed 255 may stand
        // for any larger true degree and is rejected. Checked last, so that this
        // error means every other rule of `validate` holds.
        if saturated {
            return Err(Error::DegreeSaturated);
        }
        Ok(Info { n_emit, n_sum, degree, cu_ceiling: cu_total })
    }
}

use solmath_stark_air::builder::*;
use solmath_stark_air::format::*;
use solmath_stark_air::{validate, validate_located};
use common::p2::{EXTERNAL_FINAL_24, EXTERNAL_INITIAL_24, INTERNAL_24, INTERNAL_SHIFTS_24};
use common::plain_protocol;
use std::collections::BTreeSet;
use std::path::Path;

struct Prng(u64);
impl Prng {
    fn next(&mut self) -> u64 {
        let mut x = self.0;
        x ^= x << 13;
        x ^= x >> 7;
        x ^= x << 17;
        self.0 = x;
        x
    }
    fn usize(&mut self, n: usize) -> usize {
        (self.next() % (n.max(1) as u64)) as usize
    }
    fn u8(&mut self) -> u8 {
        self.next() as u8
    }
}

fn poseidon_params() -> Poseidon2Params {
    Poseidon2Params {
        rc_initial: EXTERNAL_INITIAL_24,
        rc_final: EXTERNAL_FINAL_24,
        rc_internal: INTERNAL_24,
        shifts: INTERNAL_SHIFTS_24,
    }
}

fn decode_hex(hex: &str) -> Vec<u8> {
    let mut out = Vec::with_capacity(hex.len() / 2);
    for i in (0..hex.len()).step_by(2) {
        out.push(u8::from_str_radix(&hex[i..i + 2], 16).unwrap());
    }
    out
}

/// Rich v1 description exercising every section and every v1 opcode.
fn fixture_v1_all_opcodes() -> Desc {
    let n: u8 = 8;
    let mut p = Prog::new();
    let z = p.ldcols(0, 24, 0);
    let u = p.ldcols(24, 3, 0);
    let s = p.ldcols(0, 24, 1);
    let h = p.ldcol(27, 0);
    let hi = p.selprod(0, 4);
    let lo = p.selprod(4, 4);
    let pos = p.pos2(z, s, z, u, ONE, lo, 14);
    let act = p.selsum(0, hi, lo);
    let lc = p.ldchs(0, 2);
    let lg = p.logup(0, z, hi, lo, act, &[(lc, lc + 1, h)]);
    let a = p.add(z, s);
    let b = p.sub(a, u);
    let c = p.mul(b, a);
    let d = p.sqr(c);
    let e = p.mulc(d, 7);
    let f = p.addc(e, 9);
    let g = p.fma(f, a, b);
    let q = p.sqsub(g);
    let pk = p.pack4([q, a, b, c]);
    let pm = p.pma(pk, d, [e, f, g, q]);
    let sm = p.sum(&[pm, pos, pos + 6]);
    let li = p.linc(&[(sm, 3), (lg, 5)]);
    let pb = p.ldpub(1);
    let pe = p.ldpub(2);
    let ch = p.ldch(3);
    let k = p.ldk(11);
    let mp = p.mulp(li, 1);
    let se = p.sel(0, mp, k);
    let rs = p.rowsel(5);
    let dt = p.dots(
        2,
        true,
        &[
            DotTerm { src: rs, br: 0, gate: 0, gate_pub: 0 },
            DotTerm { src: se, br: pub_ref(0), gate: 1, gate_pub: 0 },
            DotTerm { src: a, br: pub_ref(0), gate: 2, gate_pub: 0 },
        ],
    );
    let x = p.sum(&[dt, dt + 1, dt + 2, pb, pe, ch]);
    let y = p.mul(x, act);
    p.emit(y);
    p.emit(lg);
    let hs = p.mul(h, ch);
    p.emit_sum(hs);
    let mut d = Desc {
        version: VERSION_1,
        masked: false,
        declared: None,
        active: vec![],
        runs: false,
        log_rows: n,
        n_base: 27,
        n_c2: 1,
        n_c1: 0,
        openings: vec![IDENTITY, SUCCESSOR, xor(4)],
        tau: vec![1, 0, 3, 2],
        protocol: plain_protocol(n, 255),
        pub_types: vec![PUB_BIT, PUB_BASE, PUB_EXT],
        consts: vec![1, 2, 3, 4],
        poseidon: Some(poseidon_params()),
        rowsets: vec![RowSet {
            nl: 4,
            groups: vec![
                RowGroup { lo: vec![0, 1], hi: vec![0, 2] },
                RowGroup { lo: vec![0, 2], hi: vec![1, 3] },
                RowGroup { lo: vec![3], hi: vec![1, 2, 15] },
            ],
        }],
        tables: vec![Table {
            n_p: 1,
            n_c: 1,
            nl: 4,
            n_lanes: 4,
            tag_base: 0x4400_0000,
            windows: vec![
                Window::Direct { start: 0, len: 2 },
                Window::Direct { start: 2, len: 2 },
                Window::Concat { a: 0, b: 1 },
            ],
            entries: vec![
                Entry { side: 0, block: 0, lo: 0, tag_delta: 1, window: 2, cond: 0, cond_pub: 0 },
                Entry { side: 0, block: 3, lo: 0, tag_delta: 2, window: 0, cond: 1, cond_pub: 0 },
                Entry { side: 1, block: 1, lo: 4, tag_delta: 1, window: 2, cond: 0, cond_pub: 0 },
                Entry { side: 1, block: 2, lo: 7, tag_delta: 2, window: 0, cond: 2, cond_pub: 0 },
            ],
        }],
        n_regs: p.next,
        program: p.instrs,
    };
    d.fill_counts();
    let info = oracle::validate(&encode(&d)).expect("fixture_v1_all_opcodes valid");
    d.protocol.sumcheck_degree = info.degree as u8;
    d
}

/// Rich v2 description with RUNS, LANES, Poseidon2, RowSet, and LogUp.
fn fixture_v2_base() -> Desc {
    let n: u8 = 10;
    let mut p = Prog::new();
    let z = p.ldcols(0, 2, 0);
    let hi = p.selprod(0, 5);
    let lo = p.selprod(5, 5);
    let act = p.selsum(0, hi, lo);
    let ch = p.ldchs(0, 4);
    let h = p.ldcols(3, 2, 0);
    let lu = p.logup(0, z, hi, lo, act, &[(ch, ch + 1, h), (ch + 2, ch + 3, h + 1)]);
    let c0 = p.ldcol(0, 0);
    let l1 = p.lanes(&[
        LaneTerm { r: c0, sr: 7, gate: 0, gate_pub: 0 },
        LaneTerm { r: c0, sr: pub_ref(0), gate: 1, gate_pub: 0 },
        LaneTerm { r: c0, sr: pub_ref(1), gate: 2, gate_pub: 0 },
    ]);
    let rs = p.rowsel(3);
    let k = p.ldk(42);
    let dt = p.dots(2, true, &[DotTerm { src: c0, br: 0, gate: 0, gate_pub: 0 }]);
    let s1 = p.sum(&[l1, rs, k, dt]);
    p.emit(s1);
    p.emit(lu);
    p.emit(lu + 1);
    let m = p.ldch(n as u16 + 5);
    let m2 = p.sqr(m);
    let na = p.sub(ONE, act);
    let c = p.fma(m2, na, m);
    let hc = p.fma(m2, h + 1, h);
    let s = p.mul(c, hc);
    p.emit_sum(s);

    let tbl = Table {
        n_p: 1,
        n_c: 1,
        nl: 5,
        n_lanes: 2,
        tag_base: 0x100,
        windows: vec![
            Window::Direct { start: 0, len: 1 },
            Window::Direct { start: 1, len: 1 },
            Window::Concat { a: 0, b: 1 },
        ],
        entries: vec![
            Entry { side: 0, block: 0, lo: 0, tag_delta: 1, window: 2, cond: 0, cond_pub: 0 },
            Entry { side: 0, block: 1, lo: 0, tag_delta: 2, window: 0, cond: 1, cond_pub: 0 },
            Entry { side: 1, block: 0, lo: 1, tag_delta: 1, window: 2, cond: 0, cond_pub: 0 },
            Entry { side: 1, block: 2, lo: 3, tag_delta: 2, window: 0, cond: 2, cond_pub: 0 },
        ],
    };
    let rowset = RowSet {
        nl: 5,
        groups: vec![RowGroup { lo: vec![0, 1, 3], hi: vec![0, 1, 2] }],
    };
    let mut d = Desc {
        declared: None,
        version: VERSION_2,
        masked: false,
        active: vec![],
        runs: true,
        log_rows: n,
        n_base: 3,
        n_c2: 4,
        n_c1: 1,
        openings: vec![IDENTITY, SUCCESSOR, xor(4)],
        tau: (0..n / 2).collect(),
        protocol: Protocol {
            log_blowup: 13,
            queries: 21,
            query_blocks: 8,
            query_draws: 64,
            ood_points: 3,
            ood_max_attempts: 16,
            sumcheck_degree: 27,
            pre_c2: 4,
            post_c2: n + 2,
            zk: Some(7),
            zc: 5,
            theta: 4,
            slot_nodes: [347, 347, 307],
            fold_log_arity: [2, 2],
            magic: *b"ASPISAIR",
            variant: 1,
            lanes: 0,
            helpers: 0,
            links: 0,
            link_degree: 0,
            seed_domain: b"diff-seed".to_vec(),
            opening_domain: b"diff-open".to_vec(),
        },
        pub_types: vec![PUB_BIT, PUB_BASE, PUB_EXT],
        consts: vec![1, 2, 3, 4],
        poseidon: Some(poseidon_params()),
        rowsets: vec![rowset],
        tables: vec![tbl],
        n_regs: p.next,
        program: p.instrs,
    };
    d.fill_counts();
    d
}

/// Minimal Fibonacci v1 description (no tables, no rowsets, no Poseidon2).
fn fixture_fib_minimal() -> Desc {
    let n: u8 = 10;
    let mut p = Prog::new();
    let a = p.ldcol(0, 0);
    let b = p.ldcol(1, 0);
    let bn = p.ldcol(1, 1);
    let sum = p.add(a, b);
    let diff = p.sub(bn, sum);
    p.emit(diff);
    let mut d = Desc {
        declared: None,
        version: VERSION_1,
        masked: false,
        active: vec![],
        runs: false,
        log_rows: n,
        n_base: 2,
        n_c2: 1,
        n_c1: 1,
        openings: vec![IDENTITY, SUCCESSOR],
        tau: (0..n / 2).collect(),
        protocol: plain_protocol(n, 16),
        pub_types: vec![PUB_BASE, PUB_BASE],
        consts: vec![],
        poseidon: None,
        rowsets: vec![],
        tables: vec![],
        n_regs: p.next,
        program: p.instrs,
    };
    d.protocol.zk = Some(3);
    d.fill_counts();
    d
}

/// Multi-table description (2 tables) to exercise multi-table loops.
fn fixture_two_tables(runs: bool) -> Desc {
    let mut d = fixture_v2_base();
    d.version = if runs { VERSION_2 } else { VERSION_1 };
    d.runs = runs;
    if !runs {
        // Remove LANES instruction so v1 is valid.
        d.program.retain(|i| !matches!(i, Instr::Lanes { .. }));
        // Rebuild clean program with 2 LOGUPs on 2 tables.
        let n = d.log_rows;
        let mut p = Prog::new();
        let z = p.ldcols(0, 2, 0);
        let hi = p.selprod(0, 5);
        let lo = p.selprod(5, 5);
        let act = p.selsum(0, hi, lo);
        let ch = p.ldchs(0, 4);
        let h = p.ldcols(3, 2, 0);
        let lu0 = p.logup(0, z, hi, lo, act, &[(ch, ch + 1, h)]);
        let lu1 = p.logup(1, z, hi, lo, act, &[(ch + 2, ch + 3, h + 1)]);
        p.emit(lu0);
        p.emit(lu1);
        d.n_regs = p.next;
        d.program = p.instrs;
        let _ = n;
    }
    let t2 = d.tables[0].clone();
    d.tables.push(t2);
    d.fill_counts();
    d
}

fn build_seed_fixtures() -> Vec<(&'static str, Vec<u8>)> {
    let mut seeds: Vec<(&'static str, Vec<u8>)> = Vec::new();

    let s0 = encode(&fixture_v1_all_opcodes());
    assert!(oracle::validate(&s0).is_ok());
    seeds.push(("v1_all_opcodes", s0));

    let s1 = encode(&fixture_v2_base());
    assert!(oracle::validate(&s1).is_ok());
    seeds.push(("v2_runs_lanes", s1));

    let mut d_pref = fixture_v2_base();
    d_pref.masked = true;
    d_pref.active = vec![];
    let s2 = encode(&d_pref);
    assert!(oracle::validate(&s2).is_ok());
    seeds.push(("v2_prefix_implicit", s2));

    let mut d_int = fixture_v2_base();
    d_int.masked = true;
    d_int.active = vec![(0, 128)];
    let s3 = encode(&d_int);
    assert!(oracle::validate(&s3).is_ok());
    seeds.push(("v2_prefix_interval", s3));

    let mut d_ar = fixture_v2_base();
    d_ar.masked = true;
    d_ar.active = vec![(0, 40), (64, 96)];
    let s4 = encode(&d_ar);
    assert!(oracle::validate(&s4).is_ok());
    seeds.push(("v2_prefix_active_runs", s4));

    let mut d_decl_pairs = fixture_v2_base();
    let mut bnd = vec![0u16; 64];
    bnd[0] = 0x00ff;
    d_decl_pairs.declared = Some(DeclaredMask {
        positions: Positions::Pairs(vec![(0, 2, 10)]),
        boundary: bnd.clone(),
    });
    let s5 = encode(&d_decl_pairs);
    assert!(oracle::validate(&s5).is_ok());
    seeds.push(("v2_declared_pairs", s5));

    let mut d_decl_exp = fixture_v2_base();
    let width = d_decl_exp.protocol.sumcheck_degree as usize + 1;
    let exp_pos: Vec<u16> = (0..(10 * width) as u16).collect();
    d_decl_exp.declared = Some(DeclaredMask {
        positions: Positions::Table(exp_pos),
        boundary: bnd,
    });
    let s6 = encode(&d_decl_exp);
    assert!(oracle::validate(&s6).is_ok());
    seeds.push(("v2_declared_explicit", s6));

    let s7 = encode(&fixture_fib_minimal());
    assert!(oracle::validate(&s7).is_ok());
    seeds.push(("v1_fib_minimal", s7));

    let s8 = encode(&fixture_two_tables(false));
    assert!(oracle::validate(&s8).is_ok());
    seeds.push(("v1_two_tables", s8));

    let s9 = encode(&fixture_two_tables(true));
    assert!(oracle::validate(&s9).is_ok());
    seeds.push(("v2_two_tables", s9));

    seeds
}

struct Stats {
    total: usize,
    ok_count: usize,
    err_count: usize,
    s12_diff_count: usize,
    errors: BTreeSet<u32>,
    sections: BTreeSet<Option<&'static str>>,
}

impl Stats {
    fn new() -> Self {
        Stats {
            total: 0,
            ok_count: 0,
            err_count: 0,
            s12_diff_count: 0,
            errors: BTreeSet::new(),
            sections: BTreeSet::new(),
        }
    }

    fn check(&mut self, bytes: &[u8], tag: &str) {
        let got = validate(bytes);
        let want = oracle::validate(bytes);
        let got_loc = validate_located(bytes);
        let want_loc = oracle::validate_located(bytes);

        let is_s12_diff = want.is_ok() && got == Err(solmath_stark_air::Error::ScopeDomains);
        if is_s12_diff {
            assert!(
                want_loc.is_ok(),
                "validate_located oracle expected Ok on S12 diff {tag} (len={})",
                bytes.len()
            );
            match got_loc {
                Err((solmath_stark_air::Error::ScopeDomains, loc)) => {
                    assert_eq!(
                        loc.section,
                        Some("Protocol"),
                        "S12 Located section mismatch on {tag}"
                    );
                }
                other => panic!(
                    "validate_located expected Err((ScopeDomains, Protocol)) on S12 diff {tag}, got {other:?}"
                ),
            }
            self.s12_diff_count += 1;
        } else {
            assert_eq!(got, want, "validate mismatch on {tag} (len={})", bytes.len());
            assert_eq!(
                got_loc,
                want_loc,
                "validate_located mismatch on {tag} (len={})",
                bytes.len()
            );
        }

        self.total += 1;
        match got_loc {
            Ok(_) => self.ok_count += 1,
            Err((e, loc)) => {
                self.err_count += 1;
                self.errors.insert(e as u32);
                self.sections.insert(loc.section);
            }
        }
    }
}

#[test]
fn differential_against_verbatim_oracle_200k() {
    let seeds = build_seed_fixtures();
    let mut stats = Stats::new();
    let mut rng = Prng(0x57a2_45b1_17c0_ffee);

    // 1. Valid fixtures themselves + all truncations + over-long extensions.
    for (name, seed) in &seeds {
        stats.check(seed, name);
        for len in 0..seed.len() {
            stats.check(&seed[..len], name);
        }
        for extra in [1usize, 4, 64] {
            let mut ext = seed.clone();
            ext.resize(seed.len() + extra, 0);
            stats.check(&ext, name);
        }
    }

    // 1b. Targeted edge cases covering TotalLen, Ceiling, DegreeSaturated, and NoPoseidon.
    {
        // TotalLen (> MAX_TOTAL_LEN)
        let oversized = vec![0u8; MAX_TOTAL_LEN + 1];
        stats.check(&oversized, "oversized");
        // NoPoseidon
        let mut d_nop = fixture_v1_all_opcodes();
        d_nop.poseidon = None;
        stats.check(&encode(&d_nop), "no_poseidon");
        // DegreeSaturated (repeated squaring reaches degree 255)
        let mut d_sat = fixture_fib_minimal();
        let mut p = Prog::new();
        let mut r = p.ldcol(0, 0);
        for _ in 0..8 {
            r = p.sqr(r);
        }
        p.emit(r);
        d_sat.n_regs = p.next;
        d_sat.program = p.instrs;
        d_sat.protocol.sumcheck_degree = 255;
        d_sat.fill_counts();
        stats.check(&encode(&d_sat), "degree_saturated");
        // Ceiling (many POS2 calls exceed CU_LIMIT)
        let mut d_ceil = fixture_v1_all_opcodes();
        let mut p = Prog::new();
        let z = p.ldcols(0, 24, 0);
        let u = p.ldcols(24, 3, 0);
        let s = p.ldcols(0, 24, 1);
        let lo = p.selprod(4, 4);
        let mut last = z;
        for _ in 0..16 {
            last = p.pos2(z, s, z, u, ONE, lo, 14);
        }
        p.emit(last);
        d_ceil.n_regs = p.next;
        d_ceil.program = p.instrs;
        d_ceil.tables.clear();
        d_ceil.protocol.sumcheck_degree = 255;
        d_ceil.fill_counts();
        stats.check(&encode(&d_ceil), "ceiling");
    }

    // 2. Embedded B3 public-input delta vectors and S12 domain-separation vectors.
    let b3_tsv = include_str!("vectors/b3_public_input_delta.tsv");
    for line in b3_tsv.lines() {
        let hex = line.split('\t').nth(4).expect("b3 hex");
        let bytes = decode_hex(hex);
        stats.check(&bytes, "b3_delta");
    }
    let s12_tsv = include_str!("vectors/s12_domains.tsv");
    for line in s12_tsv.lines() {
        let hex = line.split('\t').nth(3).expect("s12 hex");
        let bytes = decode_hex(hex);
        stats.check(&bytes, "s12_domains");
    }

    // 3. Repository Lean differential corpora + payment.v1 / payment.v2 (when present).
    let mut extra_valid: Vec<Vec<u8>> = Vec::new();
    let vec_root = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../proofs/v2/starkgen/StarkGen/Bytecode/vectors");
    if vec_root.is_dir() {
        if let Ok(text) = std::fs::read_to_string(vec_root.join("agreement.tsv")) {
            for line in text.lines() {
                let hex = line.split('\t').nth(2).expect("agreement hex");
                let bytes = decode_hex(hex);
                stats.check(&bytes, "agreement.tsv");
            }
        }
        if let Ok(text) = std::fs::read_to_string(vec_root.join("active.tsv")) {
            for line in text.lines() {
                let hex = line.split('\t').nth(3).expect("active hex");
                let bytes = decode_hex(hex);
                stats.check(&bytes, "active.tsv");
            }
        }
        for pfile in ["payment.v1", "payment.v2"] {
            if let Ok(bytes) = std::fs::read(vec_root.join(pfile)) {
                stats.check(&bytes, pfile);
                extra_valid.push(bytes);
            }
        }
    }

    // 4. Exhaustive single-byte mutations across every byte of every fixture seed
    //    (plus sampled single-byte mutations of payment.v1/v2 when present).
    let single_ops: [fn(u8) -> u8; 5] = [
        |b| b ^ 0x01,
        |b| b ^ 0x80,
        |_| 0x00,
        |_| 0xff,
        |b| b.wrapping_add(1),
    ];
    for (name, seed) in &seeds {
        let mut buf = seed.clone();
        for pos in 0..seed.len() {
            let orig = seed[pos];
            for op in single_ops {
                let v = op(orig);
                if v != orig {
                    buf[pos] = v;
                    stats.check(&buf, name);
                }
            }
            buf[pos] = orig;
        }
    }
    for (pi, pay) in extra_valid.iter().enumerate() {
        let mut buf = pay.clone();
        let tag = if pi == 0 { "payment.v1_mut" } else { "payment.v2_mut" };
        // Every byte with XOR 1, plus every 4th byte with 0x00 and 0xff.
        for pos in 0..pay.len() {
            let orig = pay[pos];
            buf[pos] = orig ^ 0x01;
            stats.check(&buf, tag);
            if pos % 4 == 0 {
                buf[pos] = 0x00;
                stats.check(&buf, tag);
                buf[pos] = 0xff;
                stats.check(&buf, tag);
            }
            buf[pos] = orig;
        }
    }

    // 5. Multi-byte mutations biased past the 48-byte header/directory so they
    //    reach deep inside Shape, Protocol, PublicInputs, Constants, Poseidon2,
    //    RowSets, LogUpTables, Program, and post-program checks.
    let target_multi = 100_000usize;
    for _ in 0..target_multi {
        let (_, seed) = &seeds[rng.usize(seeds.len())];
        let mut buf = seed.clone();
        let body_start = if rng.next() % 10 == 0 { 0 } else { PREFIX_BYTES.min(buf.len()) };
        let n_flips = 2 + rng.usize(7);
        for _ in 0..n_flips {
            let pos = body_start + rng.usize(buf.len() - body_start);
            match rng.usize(4) {
                0 => buf[pos] ^= 1u8 << rng.usize(8),
                1 => buf[pos] = rng.u8(),
                2 => buf[pos] = 0,
                _ => buf[pos] = 0xff,
            }
        }
        stats.check(&buf, "multi_mut");
    }

    // 6. Random buffers (both raw random and valid-magic random payloads).
    let target_rand = 30_000usize;
    for i in 0..target_rand {
        let len = rng.usize(512);
        let mut buf = vec![0u8; len];
        for b in &mut buf {
            *b = rng.u8();
        }
        if i % 2 == 0 && len >= PREFIX_BYTES {
            buf[0..8].copy_from_slice(&MAGIC);
            let ver: u16 = if i % 4 == 0 { VERSION_1 } else { VERSION_2 };
            buf[8..10].copy_from_slice(&ver.to_le_bytes());
        }
        stats.check(&buf, "random");
    }

    // Top up to guarantee > 200,000 even if external vectors dir is absent.
    while stats.total < 220_000 {
        let (_, seed) = &seeds[rng.usize(seeds.len())];
        let mut buf = seed.clone();
        let pos = PREFIX_BYTES + rng.usize(buf.len().saturating_sub(PREFIX_BYTES));
        buf[pos] = rng.u8();
        stats.check(&buf, "topup");
    }

    eprintln!(
        "validate_diff: total={} ok={} err={} s12_diff={} distinct_errors={} distinct_sections={}",
        stats.total,
        stats.ok_count,
        stats.err_count,
        stats.s12_diff_count,
        stats.errors.len(),
        stats.sections.len(),
    );
    assert!(stats.total >= 200_000, "expected >= 200,000 inputs, ran {}", stats.total);
    assert!(stats.ok_count >= seeds.len());
    assert!(stats.errors.len() >= 18, "expected broad error coverage, got {}", stats.errors.len());
}
