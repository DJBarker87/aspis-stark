//! Verbatim-oracle differential tests for `register::{scope, scope_lanes, config_ok128, register}`.
#![cfg(feature = "builder")]

#[cfg(test)]
#[allow(dead_code, clippy::all)]
mod oracle {
    use solmath_stark_air::air::{table_entries, table_view, view, Air, Error};
    use solmath_stark_air::format::*;
    use solmath_stark_air::interface::{config_params, RowOffset};
    use solmath_stark_air::ok128;
    use solmath_stark_air::register::{config_wf, model_params};
    use solmath_stark_air::validate::{validate, Info};

    const PROV_OTHER: u32 = 0;
    const PROV_COL: u32 = 1 << 28;
    const PROV_CH: u32 = 2 << 28;
    const PROV_LOGUP: u32 = 3 << 28;
    const PROV_KIND: u32 = 0xf << 28;
    const PROV_VAL: u32 = (1 << 28) - 1;

    pub fn derive(air: &Air) -> Option<Box<ok128::ModelConfig>> {
        ok128::derive(&model_params(air)).map(Box::new)
    }

    pub fn config_ok128(air: &Air) -> bool {
        let cp = config_params(air);
        match derive(air) {
            Some(c) => {
                (config_wf(&c) && ok128::side(&c))
                    && ok128::fits128(
                        &c,
                        cp.ood_max_attempts as u32,
                        cp.query_blocks as u32,
                        [
                            cp.slot_nodes[0] as u32,
                            cp.slot_nodes[1] as u32,
                            cp.slot_nodes[2] as u32,
                        ],
                    )
            }
            None => false,
        }
    }

    pub fn register(bytes: &[u8]) -> Result<Info, Error> {
        let info = validate(bytes)?;
        let air = view(bytes)?;
        if solmath_stark_air::air::public_buffer_len(&air) > MAX_PUBLIC_INPUT_BYTES {
            return Err(Error::PublicTypes);
        }
        scope(&air)?;
        scope_lanes(&air)?;
        if !config_ok128(&air) {
            return Err(Error::Security);
        }
        Ok(info)
    }

    pub fn scope(air: &Air) -> Result<(), Error> {
        let b = air.bytes;
        let n = air.log_rows;
        if !air.zk || air.n_c1 != 1 || air.mask_col != air.n_base + air.n_c2 {
            return Err(Error::ScopeShape);
        }
        let pc = air.sec_start[SEC_PROTOCOL] + PROTOCOL_COUNTS;
        let links = rd_u16(b, pc + 4) as u32;
        if rd_u16(b, pc + 2) > 64 {
            return Err(Error::ScopeOutputs);
        }
        if air.pre_c2 != 4 || air.theta != 4 || air.zc != 5 || air.post_c2 + air.zk as u32 != n + 3 {
            return Err(Error::ScopeChallenges);
        }
        if air.n_tables > 1 {
            return Err(Error::ScopeCopy);
        }
        let cp = config_params(air);
        let identity = |o: u32| matches!(cp.points[o as usize], RowOffset::Current);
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
            let len = match op {
                OP_LDCOL | OP_LDCOLS => {
                    let (col, m, open, l) = if op == OP_LDCOL {
                        (rd_u16(ins, 3) as u32, 1usize, rd_u8(ins, 5) as u32, 6usize)
                    } else {
                        (
                            rd_u16(ins, 3) as u32,
                            rd_u16(ins, 5) as usize,
                            rd_u8(ins, 7) as u32,
                            8usize,
                        )
                    };
                    let mut i = 0usize;
                    while i < m {
                        prov[d + i] = if identity(open) {
                            PROV_COL | (col + i as u32)
                        } else {
                            PROV_OTHER
                        };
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
        if air.n_tables == 1 {
            let tv = table_view(b, air.table_at[0])?;
            let mut e: Vec<(u32, bool, u8, u16)> = Vec::with_capacity(tv.n_entries as usize);
            for x in table_entries(b, &tv) {
                e.push((x.tag_delta, (x.side as u32) < tv.n_p, x.cond, x.cond_pub));
            }
            e.sort_unstable();
            if e.len() % 2 != 0 {
                return Err(Error::ScopeCopy);
            }
            let mut i = 0usize;
            while i < e.len() {
                let (c, p) = (e[i], e[i + 1]);
                if c.0 != p.0 || c.1 || !p.1 || (i + 2 < e.len() && e[i + 2].0 == p.0) {
                    return Err(Error::ScopeCopy);
                }
                if c.2 != p.2 || c.3 != p.3 {
                    return Err(Error::ScopeConditions);
                }
                i += 2;
            }
        }
        if links >= 0x7fff_ffff {
            return Err(Error::ScopeCopy);
        }
        Ok(())
    }

    #[derive(Clone, Copy, PartialEq, Eq, Debug)]
    enum Tag {
        Clean,
        SelProd { first: u8, len: u8, idx: u16 },
        SelSum { set: u8, hi: u16, lo: u16 },
        Col { col: u16, identity: bool },
        Mu,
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

    pub fn scope_lanes(air: &Air) -> Result<(), Error> {
        let b = air.bytes;
        let n = air.log_rows;
        let mu_row = n + 5;
        let cp = config_params(air);
        let identity = |o: u32| matches!(cp.points[o as usize], RowOffset::Current);
        let n_regs = air.n_regs as usize;
        let mut tag: Vec<Tag> = vec![Tag::Dirty; n_regs];
        tag[0] = Tag::Clean;
        tag[1] = Tag::Clean;
        let code = &b[air.code_at..air.code_end];
        let mut reads: Vec<(usize, usize)> = Vec::with_capacity(8);
        let mut n_emit = 0usize;
        let mut last = [Tag::Dirty; 2];
        let mut first_dirty = usize::MAX;
        let mut starts: Vec<usize> = Vec::with_capacity(air.n_instr as usize);
        let mut logup: Option<(usize, usize, usize, Option<u16>, Option<u16>, usize)> = None;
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
                    let open = if op == OP_LDCOL {
                        rd_u8(ins, 5) as u32
                    } else {
                        rd_u8(ins, 7) as u32
                    };
                    let id = identity(open);
                    let mut i = 0usize;
                    while i < outs {
                        tag[d + i] = Tag::Col { col: c + i as u16, identity: id };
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
                    let (z, hi, lo, act) = (
                        rd_u16(ins, 5) as usize,
                        rd_u16(ins, 7),
                        rd_u16(ins, 9),
                        rd_u16(ins, 11) as usize,
                    );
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
                                    let mut cur_lo = u32::MAX;
                                    let mut his = [0u64; 16];
                                    for e in table_entries(b, &tv) {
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
                    let helper_col = |r: usize| match tag[r] {
                        Tag::Col { col, identity: true }
                            if (col as u32) >= air.n_base && (col as u32) < air.n_base + air.n_c2 =>
                        {
                            Some(col)
                        }
                        _ => None,
                    };
                    let h1_col = helper_col(h1);
                    let h2_col = helper_col(h2);
                    let mut j = 0usize;
                    while j < outs {
                        tag[d + j] = Tag::Logup(j as u8);
                        j += 1;
                    }
                    logup = Some((act, h1, h2, h1_col, h2_col, starts.len()));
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
        if air.n_tables == 1
            && (n_emit < 2 || first_dirty < n_emit - 2 || last[0] != Tag::Logup(0) || last[1] != Tag::Logup(1))
        {
            return Err(Error::ScopeLanes);
        }
        if air.n_tables == 0 {
            if n_sum != 0 {
                return Err(Error::ScopeSums);
            }
            return Ok(());
        }
        let (act, h1, h2, h1_col, h2_col, after) = match logup {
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
        let mut i = after;
        while i < k - 7 {
            let ins = &code[starts[i]..];
            let (_, d, outs) = regs_of(air, ins, &mut reads);
            if [act, h1, h2].iter().any(|&x| x >= d && x < d + outs) {
                return Err(Error::ScopeSums);
            }
            i += 1;
        }
        match (h1_col, h2_col) {
            (Some(c1), Some(c2)) if c1 != c2 => {}
            _ => return Err(Error::ScopeHelperAlias),
        }
        Ok(())
    }
}

use solmath_stark_air::air::view;
use solmath_stark_air::register::{config_ok128, register, scope, scope_lanes};
use solmath_stark_air::validate::validate;
use std::collections::BTreeMap;
use std::fs;
use std::path::Path;

fn decode_hex(s: &str) -> Vec<u8> {
    let bytes = s.as_bytes();
    let mut out = Vec::with_capacity(bytes.len() / 2);
    let mut i = 0;
    while i + 1 < bytes.len() {
        let hi = (bytes[i] as char).to_digit(16).unwrap() as u8;
        let lo = (bytes[i + 1] as char).to_digit(16).unwrap() as u8;
        out.push((hi << 4) | lo);
        i += 2;
    }
    out
}

fn load_tsv_hexes(path: &Path) -> Vec<Vec<u8>> {
    let mut out = Vec::new();
    let Ok(txt) = fs::read_to_string(path) else {
        return out;
    };
    for line in txt.lines() {
        let line = line.trim();
        if line.is_empty() || line.starts_with('#') {
            continue;
        }
        let cols: Vec<&str> = line.split('\t').collect();
        if let Some(hex) = cols.iter().find(|c| {
            c.len() >= 8 && c.len() % 2 == 0 && c.bytes().all(|b| b.is_ascii_hexdigit())
        }) {
            out.push(decode_hex(hex));
        }
    }
    out
}

#[test]
fn register_differential_oracle() {
    let mut all_descs: Vec<Vec<u8>> = Vec::new();
    let vec_root = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../proofs/v2/starkgen/StarkGen/Bytecode/vectors");
    for name in ["agreement.tsv", "active.tsv"] {
        all_descs.extend(load_tsv_hexes(&vec_root.join(name)));
    }
    let s12_path = Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/vectors/s12_domains.tsv");
    all_descs.extend(load_tsv_hexes(&s12_path));
    for bin in ["payment.v1", "payment.v2"] {
        if let Ok(b) = fs::read(vec_root.join(bin)) {
            all_descs.push(b);
        }
    }

    // Add single-byte mutations of payment.v1 / payment.v2 across shape, protocol,
    // tables and code to cover edge cases in register/scope/scope_lanes.
    let seeds: Vec<Vec<u8>> = ["payment.v1", "payment.v2"]
        .iter()
        .filter_map(|bin| fs::read(vec_root.join(bin)).ok())
        .collect();
    let mut rng = 0x517c_c1b7_2722_0a95u64;
    let mut next = || {
        rng ^= rng << 13;
        rng ^= rng >> 7;
        rng ^= rng << 17;
        rng
    };
    for base in &seeds {
        for _ in 0..4_000 {
            let mut m = base.clone();
            let pos = (next() as usize) % m.len();
            m[pos] ^= (next() as u8) | 1;
            all_descs.push(m);
        }
    }

    let mut reg_outcomes: BTreeMap<String, usize> = BTreeMap::new();
    let mut scope_checked = 0usize;
    let mut lanes_checked = 0usize;
    let mut ok128_checked = 0usize;

    for (idx, bytes) in all_descs.iter().enumerate() {
        let got_reg = register(bytes);
        let want_reg = oracle::register(bytes);
        assert_eq!(got_reg, want_reg, "register mismatch at idx={idx}");
        let key = match &got_reg {
            Ok(_) => "Ok".to_string(),
            Err(e) => format!("{e:?}"),
        };
        *reg_outcomes.entry(key).or_default() += 1;

        if validate(bytes).is_ok() {
            let air = view(bytes).expect("validated desc views");
            let got_s = scope(&air);
            let want_s = oracle::scope(&air);
            assert_eq!(got_s, want_s, "scope mismatch at idx={idx}");
            scope_checked += 1;

            if got_s.is_ok() {
                let got_l = scope_lanes(&air);
                let want_l = oracle::scope_lanes(&air);
                assert_eq!(got_l, want_l, "scope_lanes mismatch at idx={idx}");
                lanes_checked += 1;
            }

            let got_ok = config_ok128(&air);
            let want_ok = oracle::config_ok128(&air);
            assert_eq!(got_ok, want_ok, "config_ok128 mismatch at idx={idx}");
            ok128_checked += 1;
        }
    }

    eprintln!(
        "register_diff: total={} scope_checked={} lanes_checked={} ok128_checked={} outcomes={:?}",
        all_descs.len(),
        scope_checked,
        lanes_checked,
        ok128_checked,
        reg_outcomes
    );
    assert!(all_descs.len() >= 14_000);
    assert!(scope_checked >= 4_300);
    assert!(lanes_checked >= 100);
    assert!(ok128_checked >= 4_300);
}
