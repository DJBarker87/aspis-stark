//! Builder library (std): a structured AIR description, its canonical
//! encoder and decoder, and a register-allocating program builder.

use crate::air::Error;
use crate::format::*;
use std::vec::Vec;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Opening {
    pub kind: u8,
    pub param: u32,
}

pub const IDENTITY: Opening = Opening { kind: OPEN_IDENTITY, param: 0 };
pub const SUCCESSOR: Opening = Opening { kind: OPEN_SUCCESSOR, param: 0 };
pub const fn xor(mask: u32) -> Opening {
    Opening { kind: OPEN_XOR, param: mask }
}

/// The Protocol section: the verifier-core parameters (aspis-stark `Config`)
/// and the two challenge indices the combination reads.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Protocol {
    pub log_blowup: u8,
    pub queries: u8,
    pub query_blocks: u8,
    pub query_draws: u16,
    pub ood_points: u8,
    pub ood_max_attempts: u8,
    pub sumcheck_degree: u8,
    pub pre_c2: u8,
    pub post_c2: u8,
    /// `Some(mask_col)` enables zero knowledge.
    pub zk: Option<u16>,
    pub zc: u16,
    pub theta: u16,
    pub slot_nodes: [u16; 3],
    pub fold_log_arity: [u8; 2],
    pub magic: [u8; 8],
    pub variant: u8,
    /// Soundness counts: constraint lanes (`EMIT`s), helper sums (two per
    /// `LOGUP` helper column), copy links (producer-side table entries) and
    /// link degree (largest table lane count). `Desc::fill_counts` sets them.
    pub lanes: u16,
    pub helpers: u16,
    pub links: u16,
    pub link_degree: u8,
    pub seed_domain: Vec<u8>,
    pub opening_domain: Vec<u8>,
}

impl Protocol {
    /// Number of challenges handed to an evaluation.
    pub fn n_ch(&self) -> u16 {
        self.pre_c2 as u16 + self.post_c2 as u16 + self.zk.is_some() as u16
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Poseidon2Params {
    pub rc_initial: [[u32; 24]; 4],
    pub rc_final: [[u32; 24]; 4],
    pub rc_internal: [u32; 22],
    pub shifts: [u8; 23],
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RowGroup {
    pub lo: Vec<u8>,
    pub hi: Vec<u16>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RowSet {
    pub nl: u8,
    pub groups: Vec<RowGroup>,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Window {
    Direct { start: u8, len: u8 },
    Concat { a: u8, b: u8 },
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Entry {
    pub side: u8,
    pub block: u16,
    pub lo: u8,
    pub tag_delta: u32,
    pub window: u8,
    pub cond: u8,
    pub cond_pub: u16,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Table {
    pub n_p: u8,
    pub n_c: u8,
    pub nl: u8,
    pub n_lanes: u8,
    pub tag_base: u32,
    pub windows: Vec<Window>,
    pub entries: Vec<Entry>,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct DotTerm {
    pub src: u16,
    pub br: u32,
    pub gate: u8,
    pub gate_pub: u16,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Instr {
    Add { d: u16, a: u16, b: u16 },
    Sub { d: u16, a: u16, b: u16 },
    Mul { d: u16, a: u16, b: u16 },
    Sqr { d: u16, a: u16 },
    MulC { d: u16, a: u16, k: u32 },
    AddC { d: u16, a: u16, k: u32 },
    Fma { d: u16, a: u16, b: u16, c: u16 },
    SqSub { d: u16, a: u16 },
    Pack4 { d: u16, v: [u16; 4] },
    Pma { d: u16, acc: u16, s: u16, v: [u16; 4] },
    Sum { d: u16, r: Vec<u16> },
    Linc { d: u16, t: Vec<(u16, u32)> },
    LdCol { d: u16, col: u16, open: u8 },
    LdCols { d: u16, col: u16, m: u16, open: u8 },
    LdPub { d: u16, p: u16 },
    LdCh { d: u16, i: u16 },
    LdChs { d: u16, i: u16, m: u16 },
    LdK { d: u16, k: u32 },
    MulP { d: u16, a: u16, p: u16 },
    Sel { d: u16, p: u16, a: u16, b: u16 },
    Emit { a: u16 },
    EmitSum { a: u16 },
    SelProd { d: u16, first: u8, len: u8 },
    RowSel { d: u16, row: u32 },
    SelSum { d: u16, set: u8, hi: u16, lo: u16 },
    Dots { d: u16, k: u8, flags: u8, t: Vec<DotTerm> },
    Pos2 { d: u16, z: u16, s: u16, x: u16, u: u16, blk: u16, loc: u16, rate: u8 },
    LogUp { d: u16, tbl: u8, z: u16, hi: u16, lo: u16, act: u16, lch: Vec<(u16, u16, u16)> },
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Desc {
    pub log_rows: u8,
    pub n_base: u16,
    pub n_c2: u16,
    pub n_c1: u16,
    pub openings: Vec<Opening>,
    pub tau: Vec<u8>,
    pub protocol: Protocol,
    pub pub_types: Vec<u8>,
    pub consts: Vec<u32>,
    pub poseidon: Option<Poseidon2Params>,
    pub rowsets: Vec<RowSet>,
    pub tables: Vec<Table>,
    pub n_regs: u16,
    pub program: Vec<Instr>,
}

impl Desc {
    /// Set the soundness counts of the Protocol section from the program and tables.
    pub fn fill_counts(&mut self) {
        let mut lanes = 0u16;
        let mut helpers = 0u16;
        for ins in &self.program {
            match ins {
                Instr::Emit { .. } => lanes += 1,
                Instr::LogUp { lch, .. } => helpers += 2 * lch.len() as u16,
                _ => {}
            }
        }
        let mut links = 0u16;
        let mut link_degree = 0u8;
        for t in &self.tables {
            links += t.entries.iter().filter(|e| e.side < t.n_p).count() as u16;
            link_degree = link_degree.max(t.n_lanes);
        }
        self.protocol.lanes = lanes;
        self.protocol.helpers = helpers;
        self.protocol.links = links;
        self.protocol.link_degree = link_degree;
    }
}

fn p8(o: &mut Vec<u8>, v: u8) {
    o.push(v);
}
fn p16(o: &mut Vec<u8>, v: u16) {
    o.extend_from_slice(&v.to_le_bytes());
}
fn p32(o: &mut Vec<u8>, v: u32) {
    o.extend_from_slice(&v.to_le_bytes());
}

pub fn encode_instr(o: &mut Vec<u8>, ins: &Instr) {
    match ins {
        Instr::Add { d, a, b } | Instr::Sub { d, a, b } | Instr::Mul { d, a, b } => {
            p8(o, match ins {
                Instr::Add { .. } => OP_ADD,
                Instr::Sub { .. } => OP_SUB,
                _ => OP_MUL,
            });
            p16(o, *d);
            p16(o, *a);
            p16(o, *b);
        }
        Instr::Sqr { d, a } => {
            p8(o, OP_SQR);
            p16(o, *d);
            p16(o, *a);
        }
        Instr::SqSub { d, a } => {
            p8(o, OP_SQSUB);
            p16(o, *d);
            p16(o, *a);
        }
        Instr::MulC { d, a, k } => {
            p8(o, OP_MULC);
            p16(o, *d);
            p16(o, *a);
            p32(o, *k);
        }
        Instr::AddC { d, a, k } => {
            p8(o, OP_ADDC);
            p16(o, *d);
            p16(o, *a);
            p32(o, *k);
        }
        Instr::Fma { d, a, b, c } => {
            p8(o, OP_FMA);
            p16(o, *d);
            p16(o, *a);
            p16(o, *b);
            p16(o, *c);
        }
        Instr::Pack4 { d, v } => {
            p8(o, OP_PACK4);
            p16(o, *d);
            for x in v {
                p16(o, *x);
            }
        }
        Instr::Pma { d, acc, s, v } => {
            p8(o, OP_PMA);
            p16(o, *d);
            p16(o, *acc);
            p16(o, *s);
            for x in v {
                p16(o, *x);
            }
        }
        Instr::Sum { d, r } => {
            p8(o, OP_SUM);
            p16(o, *d);
            p8(o, r.len() as u8);
            for x in r {
                p16(o, *x);
            }
        }
        Instr::Linc { d, t } => {
            p8(o, OP_LINC);
            p16(o, *d);
            p8(o, t.len() as u8);
            for (r, s) in t {
                p16(o, *r);
                p32(o, *s);
            }
        }
        Instr::LdCol { d, col, open } => {
            p8(o, OP_LDCOL);
            p16(o, *d);
            p16(o, *col);
            p8(o, *open);
        }
        Instr::LdCols { d, col, m, open } => {
            p8(o, OP_LDCOLS);
            p16(o, *d);
            p16(o, *col);
            p16(o, *m);
            p8(o, *open);
        }
        Instr::LdPub { d, p } => {
            p8(o, OP_LDPUB);
            p16(o, *d);
            p16(o, *p);
        }
        Instr::LdCh { d, i } => {
            p8(o, OP_LDCH);
            p16(o, *d);
            p16(o, *i);
        }
        Instr::LdChs { d, i, m } => {
            p8(o, OP_LDCHS);
            p16(o, *d);
            p16(o, *i);
            p16(o, *m);
        }
        Instr::LdK { d, k } => {
            p8(o, OP_LDK);
            p16(o, *d);
            p32(o, *k);
        }
        Instr::MulP { d, a, p } => {
            p8(o, OP_MULP);
            p16(o, *d);
            p16(o, *a);
            p16(o, *p);
        }
        Instr::Sel { d, p, a, b } => {
            p8(o, OP_SEL);
            p16(o, *d);
            p16(o, *p);
            p16(o, *a);
            p16(o, *b);
        }
        Instr::Emit { a } => {
            p8(o, OP_EMIT);
            p16(o, *a);
        }
        Instr::EmitSum { a } => {
            p8(o, OP_EMITSUM);
            p16(o, *a);
        }
        Instr::SelProd { d, first, len } => {
            p8(o, OP_SELPROD);
            p16(o, *d);
            p8(o, *first);
            p8(o, *len);
        }
        Instr::RowSel { d, row } => {
            p8(o, OP_ROWSEL);
            p16(o, *d);
            p32(o, *row);
        }
        Instr::SelSum { d, set, hi, lo } => {
            p8(o, OP_SELSUM);
            p16(o, *d);
            p8(o, *set);
            p16(o, *hi);
            p16(o, *lo);
        }
        Instr::Dots { d, k, flags, t } => {
            p8(o, OP_DOTS);
            p16(o, *d);
            p8(o, t.len() as u8);
            p8(o, *k);
            p8(o, *flags);
            for x in t {
                p16(o, x.src);
                p32(o, x.br);
                p8(o, x.gate);
                p16(o, x.gate_pub);
            }
        }
        Instr::Pos2 { d, z, s, x, u, blk, loc, rate } => {
            p8(o, OP_POS2);
            for v in [d, z, s, x, u, blk, loc] {
                p16(o, *v);
            }
            p8(o, *rate);
        }
        Instr::LogUp { d, tbl, z, hi, lo, act, lch } => {
            p8(o, OP_LOGUP);
            p16(o, *d);
            p8(o, *tbl);
            p8(o, lch.len() as u8);
            p16(o, *z);
            p16(o, *hi);
            p16(o, *lo);
            p16(o, *act);
            for (l, c, h) in lch {
                p16(o, *l);
                p16(o, *c);
                p16(o, *h);
            }
        }
    }
}

/// Canonical encoding of a structured description (section 3).
pub fn encode(desc: &Desc) -> Vec<u8> {
    let mut secs: [Vec<u8>; N_SECTIONS] = Default::default();
    {
        let o = &mut secs[SEC_SHAPE];
        p8(o, desc.log_rows);
        p16(o, desc.n_base);
        p16(o, desc.n_c2);
        p16(o, desc.n_c1);
        p8(o, desc.openings.len() as u8);
        for op in &desc.openings {
            p8(o, op.kind);
            p32(o, op.param);
        }
        o.extend_from_slice(&desc.tau);
    }
    {
        let o = &mut secs[SEC_PROTOCOL];
        let p = &desc.protocol;
        p8(o, p.log_blowup);
        p8(o, p.queries);
        p8(o, p.query_blocks);
        p16(o, p.query_draws);
        p8(o, p.ood_points);
        p8(o, p.ood_max_attempts);
        p8(o, p.sumcheck_degree);
        p8(o, p.pre_c2);
        p8(o, p.post_c2);
        p8(o, p.zk.is_some() as u8);
        p16(o, p.zk.unwrap_or(0));
        p16(o, p.zc);
        p16(o, p.theta);
        for s in p.slot_nodes {
            p16(o, s);
        }
        p8(o, p.fold_log_arity[0]);
        p8(o, p.fold_log_arity[1]);
        o.extend_from_slice(&p.magic);
        p8(o, p.variant);
        p16(o, p.lanes);
        p16(o, p.helpers);
        p16(o, p.links);
        p8(o, p.link_degree);
        p16(o, p.seed_domain.len() as u16);
        o.extend_from_slice(&p.seed_domain);
        p16(o, p.opening_domain.len() as u16);
        o.extend_from_slice(&p.opening_domain);
    }
    {
        let o = &mut secs[SEC_PUBLIC];
        p16(o, desc.pub_types.len() as u16);
        o.extend_from_slice(&desc.pub_types);
    }
    {
        let o = &mut secs[SEC_CONST];
        p16(o, desc.consts.len() as u16);
        for c in &desc.consts {
            p32(o, *c);
        }
    }
    {
        let o = &mut secs[SEC_POSEIDON];
        match &desc.poseidon {
            None => p8(o, 0),
            Some(pp) => {
                p8(o, 1);
                for r in &pp.rc_initial {
                    for c in r {
                        p32(o, *c);
                    }
                }
                for r in &pp.rc_final {
                    for c in r {
                        p32(o, *c);
                    }
                }
                for c in &pp.rc_internal {
                    p32(o, *c);
                }
                o.extend_from_slice(&pp.shifts);
            }
        }
    }
    {
        let o = &mut secs[SEC_ROWSETS];
        p8(o, desc.rowsets.len() as u8);
        for rs in &desc.rowsets {
            p8(o, rs.nl);
            p8(o, rs.groups.len() as u8);
            for g in &rs.groups {
                p8(o, g.lo.len() as u8);
                o.extend_from_slice(&g.lo);
                p16(o, g.hi.len() as u16);
                for h in &g.hi {
                    p16(o, *h);
                }
            }
        }
    }
    {
        let o = &mut secs[SEC_LOGUP];
        p8(o, desc.tables.len() as u8);
        for t in &desc.tables {
            p8(o, t.n_p);
            p8(o, t.n_c);
            p8(o, t.nl);
            p8(o, t.n_lanes);
            p32(o, t.tag_base);
            p8(o, t.windows.len() as u8);
            for w in &t.windows {
                match w {
                    Window::Direct { start, len } => {
                        p8(o, WINDOW_DIRECT);
                        p8(o, *start);
                        p8(o, *len);
                    }
                    Window::Concat { a, b } => {
                        p8(o, WINDOW_CONCAT);
                        p8(o, *a);
                        p8(o, *b);
                    }
                }
            }
            p16(o, t.entries.len() as u16);
            for e in &t.entries {
                p8(o, e.side);
                p16(o, e.block);
                p8(o, e.lo);
                p32(o, e.tag_delta);
                p8(o, e.window);
                p8(o, e.cond);
                p16(o, e.cond_pub);
            }
        }
    }
    {
        let o = &mut secs[SEC_PROGRAM];
        p16(o, desc.n_regs);
        p16(o, desc.program.len() as u16);
        for ins in &desc.program {
            encode_instr(o, ins);
        }
    }
    let total: usize = PREFIX_BYTES + secs.iter().map(|s| s.len()).sum::<usize>();
    let mut out = Vec::with_capacity(total);
    out.extend_from_slice(&MAGIC);
    p16(&mut out, VERSION);
    p16(&mut out, 0);
    p32(&mut out, total as u32);
    for s in &secs {
        p32(&mut out, s.len() as u32);
    }
    for s in &secs {
        out.extend_from_slice(s);
    }
    out
}

struct Rd<'a> {
    b: &'a [u8],
    at: usize,
    end: usize,
}

impl<'a> Rd<'a> {
    fn u8(&mut self) -> Result<u8, Error> {
        if self.at + 1 > self.end {
            return Err(Error::Truncated);
        }
        self.at += 1;
        Ok(self.b[self.at - 1])
    }
    fn u16(&mut self) -> Result<u16, Error> {
        if self.at + 2 > self.end {
            return Err(Error::Truncated);
        }
        self.at += 2;
        Ok(rd_u16(self.b, self.at - 2))
    }
    fn u32(&mut self) -> Result<u32, Error> {
        if self.at + 4 > self.end {
            return Err(Error::Truncated);
        }
        self.at += 4;
        Ok(rd_u32(self.b, self.at - 4))
    }
    fn done(&self) -> Result<(), Error> {
        if self.at == self.end {
            Ok(())
        } else {
            Err(Error::Length)
        }
    }
}

fn decode_instr(r: &mut Rd) -> Result<Instr, Error> {
    let op = r.u8()?;
    Ok(match op {
        OP_ADD => Instr::Add { d: r.u16()?, a: r.u16()?, b: r.u16()? },
        OP_SUB => Instr::Sub { d: r.u16()?, a: r.u16()?, b: r.u16()? },
        OP_MUL => Instr::Mul { d: r.u16()?, a: r.u16()?, b: r.u16()? },
        OP_SQR => Instr::Sqr { d: r.u16()?, a: r.u16()? },
        OP_SQSUB => Instr::SqSub { d: r.u16()?, a: r.u16()? },
        OP_MULC => Instr::MulC { d: r.u16()?, a: r.u16()?, k: r.u32()? },
        OP_ADDC => Instr::AddC { d: r.u16()?, a: r.u16()?, k: r.u32()? },
        OP_FMA => Instr::Fma { d: r.u16()?, a: r.u16()?, b: r.u16()?, c: r.u16()? },
        OP_PACK4 => Instr::Pack4 { d: r.u16()?, v: [r.u16()?, r.u16()?, r.u16()?, r.u16()?] },
        OP_PMA => Instr::Pma {
            d: r.u16()?,
            acc: r.u16()?,
            s: r.u16()?,
            v: [r.u16()?, r.u16()?, r.u16()?, r.u16()?],
        },
        OP_SUM => {
            let d = r.u16()?;
            let m = r.u8()?;
            let mut v = Vec::new();
            for _ in 0..m {
                v.push(r.u16()?);
            }
            Instr::Sum { d, r: v }
        }
        OP_LINC => {
            let d = r.u16()?;
            let m = r.u8()?;
            let mut v = Vec::new();
            for _ in 0..m {
                v.push((r.u16()?, r.u32()?));
            }
            Instr::Linc { d, t: v }
        }
        OP_LDCOL => Instr::LdCol { d: r.u16()?, col: r.u16()?, open: r.u8()? },
        OP_LDCOLS => Instr::LdCols { d: r.u16()?, col: r.u16()?, m: r.u16()?, open: r.u8()? },
        OP_LDPUB => Instr::LdPub { d: r.u16()?, p: r.u16()? },
        OP_LDCH => Instr::LdCh { d: r.u16()?, i: r.u16()? },
        OP_LDCHS => Instr::LdChs { d: r.u16()?, i: r.u16()?, m: r.u16()? },
        OP_LDK => Instr::LdK { d: r.u16()?, k: r.u32()? },
        OP_MULP => Instr::MulP { d: r.u16()?, a: r.u16()?, p: r.u16()? },
        OP_SEL => Instr::Sel { d: r.u16()?, p: r.u16()?, a: r.u16()?, b: r.u16()? },
        OP_EMIT => Instr::Emit { a: r.u16()? },
        OP_EMITSUM => Instr::EmitSum { a: r.u16()? },
        OP_SELPROD => Instr::SelProd { d: r.u16()?, first: r.u8()?, len: r.u8()? },
        OP_ROWSEL => Instr::RowSel { d: r.u16()?, row: r.u32()? },
        OP_SELSUM => Instr::SelSum { d: r.u16()?, set: r.u8()?, hi: r.u16()?, lo: r.u16()? },
        OP_DOTS => {
            let d = r.u16()?;
            let m = r.u8()?;
            let k = r.u8()?;
            let flags = r.u8()?;
            let mut t = Vec::new();
            for _ in 0..m {
                t.push(DotTerm { src: r.u16()?, br: r.u32()?, gate: r.u8()?, gate_pub: r.u16()? });
            }
            Instr::Dots { d, k, flags, t }
        }
        OP_POS2 => Instr::Pos2 {
            d: r.u16()?,
            z: r.u16()?,
            s: r.u16()?,
            x: r.u16()?,
            u: r.u16()?,
            blk: r.u16()?,
            loc: r.u16()?,
            rate: r.u8()?,
        },
        OP_LOGUP => {
            let d = r.u16()?;
            let tbl = r.u8()?;
            let k = r.u8()?;
            let z = r.u16()?;
            let hi = r.u16()?;
            let lo = r.u16()?;
            let act = r.u16()?;
            let mut lch = Vec::new();
            for _ in 0..k {
                lch.push((r.u16()?, r.u16()?, r.u16()?));
            }
            Instr::LogUp { d, tbl, z, hi, lo, act, lch }
        }
        _ => return Err(Error::Opcode),
    })
}

/// Parse the grammar of section 3 without the semantic checks of `validate`.
pub fn decode(b: &[u8]) -> Result<Desc, Error> {
    let air = crate::air::view(b)?;
    let sec = |s: usize| Rd { b, at: air.sec_start[s], end: air.sec_start[s] + air.sec_len[s] };
    let mut r = sec(SEC_SHAPE);
    let log_rows = r.u8()?;
    let n_base = r.u16()?;
    let n_c2 = r.u16()?;
    let n_c1 = r.u16()?;
    let n_open = r.u8()?;
    let mut openings = Vec::new();
    for _ in 0..n_open {
        openings.push(Opening { kind: r.u8()?, param: r.u32()? });
    }
    let mut tau = Vec::new();
    for _ in 0..log_rows / 2 {
        tau.push(r.u8()?);
    }
    r.done()?;
    let mut r = sec(SEC_PROTOCOL);
    let log_blowup = r.u8()?;
    let queries = r.u8()?;
    let query_blocks = r.u8()?;
    let query_draws = r.u16()?;
    let ood_points = r.u8()?;
    let ood_max_attempts = r.u8()?;
    let sumcheck_degree = r.u8()?;
    let pre_c2 = r.u8()?;
    let post_c2 = r.u8()?;
    let zk_flag = r.u8()?;
    let mask = r.u16()?;
    let zk = match zk_flag {
        0 if mask == 0 => None,
        1 => Some(mask),
        _ => return Err(Error::Protocol),
    };
    let zc = r.u16()?;
    let theta = r.u16()?;
    let slot_nodes = [r.u16()?, r.u16()?, r.u16()?];
    let fold_log_arity = [r.u8()?, r.u8()?];
    let mut magic = [0u8; 8];
    for m in magic.iter_mut() {
        *m = r.u8()?;
    }
    let variant = r.u8()?;
    let lanes = r.u16()?;
    let helpers = r.u16()?;
    let links = r.u16()?;
    let link_degree = r.u8()?;
    let sl = r.u16()?;
    let mut seed_domain = Vec::new();
    for _ in 0..sl {
        seed_domain.push(r.u8()?);
    }
    let ol = r.u16()?;
    let mut opening_domain = Vec::new();
    for _ in 0..ol {
        opening_domain.push(r.u8()?);
    }
    r.done()?;
    let protocol = Protocol {
        log_blowup,
        queries,
        query_blocks,
        query_draws,
        ood_points,
        ood_max_attempts,
        sumcheck_degree,
        pre_c2,
        post_c2,
        zk,
        zc,
        theta,
        slot_nodes,
        fold_log_arity,
        magic,
        variant,
        lanes,
        helpers,
        links,
        link_degree,
        seed_domain,
        opening_domain,
    };
    let mut r = sec(SEC_PUBLIC);
    let n_pub = r.u16()?;
    let mut pub_types = Vec::new();
    for _ in 0..n_pub {
        pub_types.push(r.u8()?);
    }
    r.done()?;
    let mut r = sec(SEC_CONST);
    let n_const = r.u16()?;
    let mut consts = Vec::new();
    for _ in 0..n_const {
        consts.push(r.u32()?);
    }
    r.done()?;
    let mut r = sec(SEC_POSEIDON);
    let present = r.u8()?;
    let poseidon = if present == 1 {
        let mut pp = Poseidon2Params {
            rc_initial: [[0; 24]; 4],
            rc_final: [[0; 24]; 4],
            rc_internal: [0; 22],
            shifts: [0; 23],
        };
        for row in pp.rc_initial.iter_mut() {
            for c in row.iter_mut() {
                *c = r.u32()?;
            }
        }
        for row in pp.rc_final.iter_mut() {
            for c in row.iter_mut() {
                *c = r.u32()?;
            }
        }
        for c in pp.rc_internal.iter_mut() {
            *c = r.u32()?;
        }
        for s in pp.shifts.iter_mut() {
            *s = r.u8()?;
        }
        Some(pp)
    } else if present == 0 {
        None
    } else {
        return Err(Error::Poseidon);
    };
    r.done()?;
    let mut r = sec(SEC_ROWSETS);
    let n_sets = r.u8()?;
    let mut rowsets = Vec::new();
    for _ in 0..n_sets {
        let nl = r.u8()?;
        let ng = r.u8()?;
        let mut groups = Vec::new();
        for _ in 0..ng {
            let nlo = r.u8()?;
            let mut lo = Vec::new();
            for _ in 0..nlo {
                lo.push(r.u8()?);
            }
            let nhi = r.u16()?;
            let mut hi = Vec::new();
            for _ in 0..nhi {
                hi.push(r.u16()?);
            }
            groups.push(RowGroup { lo, hi });
        }
        rowsets.push(RowSet { nl, groups });
    }
    r.done()?;
    let mut r = sec(SEC_LOGUP);
    let n_tables = r.u8()?;
    let mut tables = Vec::new();
    for _ in 0..n_tables {
        let n_p = r.u8()?;
        let n_c = r.u8()?;
        let nl = r.u8()?;
        let n_lanes = r.u8()?;
        let tag_base = r.u32()?;
        let nw = r.u8()?;
        let mut windows = Vec::new();
        for _ in 0..nw {
            let kind = r.u8()?;
            let a = r.u8()?;
            let c = r.u8()?;
            windows.push(match kind {
                WINDOW_DIRECT => Window::Direct { start: a, len: c },
                WINDOW_CONCAT => Window::Concat { a, b: c },
                _ => return Err(Error::LogUp),
            });
        }
        let ne = r.u16()?;
        let mut entries = Vec::new();
        for _ in 0..ne {
            entries.push(Entry {
                side: r.u8()?,
                block: r.u16()?,
                lo: r.u8()?,
                tag_delta: r.u32()?,
                window: r.u8()?,
                cond: r.u8()?,
                cond_pub: r.u16()?,
            });
        }
        tables.push(Table { n_p, n_c, nl, n_lanes, tag_base, windows, entries });
    }
    r.done()?;
    let mut r = sec(SEC_PROGRAM);
    let n_regs = r.u16()?;
    let n_instr = r.u16()?;
    let mut program = Vec::new();
    for _ in 0..n_instr {
        program.push(decode_instr(&mut r)?);
    }
    r.done()?;
    Ok(Desc {
        log_rows,
        n_base,
        n_c2,
        n_c1,
        openings,
        tau,
        protocol,
        pub_types,
        consts,
        poseidon,
        rowsets,
        tables,
        n_regs,
        program,
    })
}

/// Register 0 holds 0 and register 1 holds 1.
pub const ZERO: u16 = 0;
pub const ONE: u16 = 1;

/// Program builder with monotone register allocation.
#[derive(Clone, Debug, Default)]
pub struct Prog {
    pub instrs: Vec<Instr>,
    pub next: u16,
}

impl Prog {
    pub fn new() -> Self {
        Prog { instrs: Vec::new(), next: 2 }
    }
    pub fn alloc(&mut self, m: u16) -> u16 {
        let r = self.next;
        self.next += m;
        r
    }
    fn one(&mut self, f: impl FnOnce(u16) -> Instr) -> u16 {
        let d = self.alloc(1);
        self.instrs.push(f(d));
        d
    }
    pub fn add(&mut self, a: u16, b: u16) -> u16 {
        self.one(|d| Instr::Add { d, a, b })
    }
    pub fn sub(&mut self, a: u16, b: u16) -> u16 {
        self.one(|d| Instr::Sub { d, a, b })
    }
    pub fn mul(&mut self, a: u16, b: u16) -> u16 {
        self.one(|d| Instr::Mul { d, a, b })
    }
    pub fn sqr(&mut self, a: u16) -> u16 {
        self.one(|d| Instr::Sqr { d, a })
    }
    pub fn sqsub(&mut self, a: u16) -> u16 {
        self.one(|d| Instr::SqSub { d, a })
    }
    pub fn mulc(&mut self, a: u16, k: u32) -> u16 {
        self.one(|d| Instr::MulC { d, a, k })
    }
    pub fn addc(&mut self, a: u16, k: u32) -> u16 {
        self.one(|d| Instr::AddC { d, a, k })
    }
    pub fn fma(&mut self, a: u16, b: u16, c: u16) -> u16 {
        self.one(|d| Instr::Fma { d, a, b, c })
    }
    pub fn pack4(&mut self, v: [u16; 4]) -> u16 {
        self.one(|d| Instr::Pack4 { d, v })
    }
    pub fn pma(&mut self, acc: u16, s: u16, v: [u16; 4]) -> u16 {
        self.one(|d| Instr::Pma { d, acc, s, v })
    }
    pub fn sum(&mut self, r: &[u16]) -> u16 {
        let r = r.to_vec();
        self.one(|d| Instr::Sum { d, r })
    }
    pub fn linc(&mut self, t: &[(u16, u32)]) -> u16 {
        let t = t.to_vec();
        self.one(|d| Instr::Linc { d, t })
    }
    pub fn ldcol(&mut self, col: u16, open: u8) -> u16 {
        self.one(|d| Instr::LdCol { d, col, open })
    }
    pub fn ldcols(&mut self, col: u16, m: u16, open: u8) -> u16 {
        let d = self.alloc(m);
        self.instrs.push(Instr::LdCols { d, col, m, open });
        d
    }
    pub fn ldpub(&mut self, p: u16) -> u16 {
        self.one(|d| Instr::LdPub { d, p })
    }
    pub fn ldch(&mut self, i: u16) -> u16 {
        self.one(|d| Instr::LdCh { d, i })
    }
    pub fn ldchs(&mut self, i: u16, m: u16) -> u16 {
        let d = self.alloc(m);
        self.instrs.push(Instr::LdChs { d, i, m });
        d
    }
    pub fn ldk(&mut self, k: u32) -> u16 {
        self.one(|d| Instr::LdK { d, k })
    }
    pub fn mulp(&mut self, a: u16, p: u16) -> u16 {
        self.one(|d| Instr::MulP { d, a, p })
    }
    pub fn sel(&mut self, p: u16, a: u16, b: u16) -> u16 {
        self.one(|d| Instr::Sel { d, p, a, b })
    }
    pub fn emit(&mut self, a: u16) {
        self.instrs.push(Instr::Emit { a });
    }
    pub fn emit_sum(&mut self, a: u16) {
        self.instrs.push(Instr::EmitSum { a });
    }
    pub fn selprod(&mut self, first: u8, len: u8) -> u16 {
        let d = self.alloc(1u16 << len);
        self.instrs.push(Instr::SelProd { d, first, len });
        d
    }
    pub fn rowsel(&mut self, row: u32) -> u16 {
        self.one(|d| Instr::RowSel { d, row })
    }
    pub fn selsum(&mut self, set: u8, hi: u16, lo: u16) -> u16 {
        self.one(|d| Instr::SelSum { d, set, hi, lo })
    }
    /// Returns the first of `k` (or `k + 1` when `with_sum`) output registers.
    pub fn dots(&mut self, k: u8, with_sum: bool, t: &[DotTerm]) -> u16 {
        let d = self.alloc(k as u16 + with_sum as u16);
        self.instrs.push(Instr::Dots { d, k, flags: with_sum as u8, t: t.to_vec() });
        d
    }
    pub fn pos2(&mut self, z: u16, s: u16, x: u16, u: u16, blk: u16, loc: u16, rate: u8) -> u16 {
        let d = self.alloc(7);
        self.instrs.push(Instr::Pos2 { d, z, s, x, u, blk, loc, rate });
        d
    }
    pub fn logup(&mut self, tbl: u8, z: u16, hi: u16, lo: u16, act: u16, lch: &[(u16, u16, u16)]) -> u16 {
        let d = self.alloc(lch.len() as u16);
        self.instrs.push(Instr::LogUp { d, tbl, z, hi, lo, act, lch: lch.to_vec() });
        d
    }
}

/// Scalar reference to public input `p`.
pub const fn pub_ref(p: u16) -> u32 {
    PUB_REF + p as u32
}
