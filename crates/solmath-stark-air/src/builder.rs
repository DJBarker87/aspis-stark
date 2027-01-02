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

/// The Protocol section: the verifier-core parameters (solmath-stark `Config`)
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
    /// `Some(mask_col)` enables the mask slots. Prefix masking also requires `Desc::masked`.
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
    /// Version 2: `d = sum_{t open} sr_t r_t`.
    Lanes { d: u16, t: Vec<LaneTerm> },
}

/// One `LANES` term: register, scalar reference (constant below `P` or
/// `pub_ref(p)` of a base or bit input), gate (0 always, 1 when the bit input
/// `gate_pub` is 1, 2 when it is 0).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct LaneTerm {
    pub r: u16,
    pub sr: u32,
    pub gate: u8,
    pub gate_pub: u16,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Positions {
    /// First block, stride in blocks, number of rounds.
    Pairs(Vec<(u16, u16, u8)>),
    Table(Vec<u16>),
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct DeclaredMask {
    pub positions: Positions,
    /// One boundary word per block of sixteen coefficients.
    pub boundary: Vec<u16>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Desc {
    pub declared: Option<DeclaredMask>,
    /// Format version: 1, or 2 for compiled copy tables, `LANES` and prefix masking.
    pub version: u16,
    /// Version 2 prefix masking (flag `FLAG_PREFIX`).
    pub masked: bool,
    /// Half-open active intervals. Empty uses the original implicit layout.
    pub active: Vec<(u32, u32)>,
    /// Version 2 run-encoded copy tables (flag `FLAG_RUNS`). The flag
    /// `FLAG_LANES` is set exactly when the program has a `LANES`.
    pub runs: bool,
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

/// Largest value a `LANES` scalar reference can take: the constant itself,
/// 1 for a bit input, `P - 1` for a base input (section 4.10).
pub fn lanes_scalar_max(pub_types: &[u8], sr: u32) -> u64 {
    if sr < PUB_REF {
        sr as u64
    } else if pub_types.get((sr - PUB_REF) as usize) == Some(&PUB_BIT) {
        1
    } else {
        0x7fff_fffe_u64
    }
}

/// Whether `LANES` terms with these scalar references meet the accumulator
/// bound of section 4.10: `sum_t (P - 1) * max(sr_t) < 2^64`.
pub fn lanes_fit(pub_types: &[u8], srs: &[u32]) -> bool {
    let b: u128 = srs.iter().map(|&s| 0x7fff_fffe_u128 * lanes_scalar_max(pub_types, s) as u128).sum();
    !srs.is_empty() && srs.len() <= 255 && b <= u64::MAX as u128
}

impl Desc {
    /// The header flags of the encoding. They are written in version 1 too,
    /// where any flag makes the bytes invalid (a version-2 feature in a
    /// version-1 description is rejected, not dropped).
    pub fn flags(&self) -> u16 {
        let lanes = self.program.iter().any(|i| matches!(i, Instr::Lanes { .. }));
        let layout = match self.active.as_slice() {
            [] => 0,
            [(0, _)] => FLAG_INTERVAL,
            _ => FLAG_ACTIVE_RUNS,
        };
        layout + (self.declared.is_some() as u16) * FLAG_DECLARED + (self.masked as u16) * FLAG_PREFIX + (lanes as u16) * FLAG_LANES + (self.runs as u16) * FLAG_RUNS
    }

    /// The same AIR as a version-2 description: the table is encoded as runs
    /// (section 3.8.1), every `LINC` whose scalars meet the `LANES` bound
    /// becomes a `LANES`, a `SEL p a 0` or `SEL p 0 b` whose only reader is a
    /// `SUM` or such a `LANES` becomes a gate of that term (the `SUM` becoming
    /// a `LANES`), and a `SUM` that gains no gate stays a `SUM`. Every
    /// emitted register keeps its value, so the evaluation result is the same
    /// field element.
    pub fn to_v2(&self) -> Desc {
        let mut d = self.clone();
        d.version = VERSION_2;
        d.runs = !d.tables.is_empty();
        let mut prog: Vec<Instr> = Vec::with_capacity(d.program.len());
        for ins in &d.program {
            prog.push(match ins {
                Instr::Sum { d: t, r } => Instr::Lanes { d: *t, t: r.iter().map(|&x| LaneTerm { r: x, sr: 1, gate: 0, gate_pub: 0 }).collect() },
                Instr::Linc { d: t, t: ts } if lanes_fit(&d.pub_types, &ts.iter().map(|q| q.1).collect::<Vec<_>>()) => {
                    Instr::Lanes { d: *t, t: ts.iter().map(|&(x, sr)| LaneTerm { r: x, sr, gate: 0, gate_pub: 0 }).collect() }
                }
                other => other.clone(),
            });
        }
        // Fold single-use zero selections into LANES gates.
        let reads_of = |ins: &Instr| -> Vec<u16> {
            let mut o = Vec::new();
            let mut tmp = ins.clone();
            crate::builder::for_each_read(&mut tmp, &mut |r: &mut u16| o.push(*r));
            o
        };
        let mut i = 0usize;
        while i < prog.len() {
            if let Instr::Sel { d: sd, p, a, b } = prog[i].clone() {
                let (src, gate) = if b == ZERO {
                    (a, 1u8)
                } else if a == ZERO {
                    (b, 2u8)
                } else {
                    i += 1;
                    continue;
                };
                // The readers of `sd` before it is written again.
                let mut readers = Vec::new();
                let mut j = i + 1;
                let mut src_rewritten = false;
                while j < prog.len() {
                    let rs = reads_of(&prog[j]);
                    let n = rs.iter().filter(|&&r| r == sd).count();
                    if n > 0 {
                        readers.push((j, n));
                    }
                    let ws = writes_of(&prog[j]);
                    if ws.contains(&src) {
                        src_rewritten = true;
                    }
                    if ws.contains(&sd) {
                        break;
                    }
                    if src_rewritten && !readers.is_empty() {
                        break;
                    }
                    j += 1;
                }
                let ok = readers.len() == 1
                    && readers[0].1 == 1
                    && !src_rewritten
                    && matches!(&prog[readers[0].0], Instr::Lanes { t, .. } if t.iter().any(|q| q.r == sd && q.gate == 0));
                if ok {
                    if let Instr::Lanes { t, .. } = &mut prog[readers[0].0] {
                        for q in t.iter_mut() {
                            if q.r == sd && q.gate == 0 {
                                q.r = src;
                                q.gate = gate;
                                q.gate_pub = p;
                            }
                        }
                    }
                    prog.remove(i);
                    continue;
                }
            }
            i += 1;
        }
        // A SUM that gained no gate is cheaper as a SUM.
        for ins in prog.iter_mut() {
            if let Instr::Lanes { d: t, t: ts } = ins {
                if ts.iter().all(|q| q.sr == 1 && q.gate == 0) && self_was_sum(&self.program, *t) {
                    *ins = Instr::Sum { d: *t, r: ts.iter().map(|q| q.r).collect() };
                }
            }
        }
        d.program = prog;
        // Nothing to flag: the description stays in version 1.
        if d.flags() == 0 {
            return self.clone();
        }
        d
    }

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
        Instr::Lanes { d, t } => {
            p8(o, OP_LANES);
            p16(o, *d);
            p8(o, t.len() as u8);
            for x in t {
                p16(o, x.r);
                p32(o, x.sr);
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
        if let Some(mask) = &desc.declared {
            p8(o, matches!(mask.positions, Positions::Table(_)) as u8);
            let mut words = mask.boundary.clone();
            words.sort_unstable();
            words.dedup();
            // Invalid sizes always produce an invalid dictionary count.
            let valid = desc.log_rows >= 4 && desc.log_rows <= 16
                && mask.boundary.len() == 1 << (desc.log_rows - 4) && words.len() <= 16;
            p8(o, if valid { words.len() as u8 } else { 0 });
            for &word in &words { p16(o, word); }
            for word in &mask.boundary { p8(o, words.binary_search(word).unwrap() as u8); }
            match &mask.positions {
                Positions::Pairs(pairs) => for &(start, stride, count) in pairs {
                    p16(o, start);
                    p16(o, stride);
                    p8(o, count);
                },
                Positions::Table(js) => for &j in js { p16(o, j); },
            }
        }
        match desc.active.as_slice() {
            [] => (),
            [(0, end)] => p32(o, *end),
            ranges => for &(a, b) in ranges { p32(o, a); p32(o, b); },
        }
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
            if desc.version == VERSION_2 && desc.runs {
                let recs: Vec<crate::air::EntryRec> = t
                    .entries
                    .iter()
                    .map(|e| crate::air::EntryRec {
                        side: e.side,
                        block: e.block,
                        lo: e.lo,
                        tag_delta: e.tag_delta,
                        window: e.window,
                        cond: e.cond,
                        cond_pub: e.cond_pub,
                    })
                    .collect();
                o.extend_from_slice(&crate::air::compile_runs(&recs));
            } else {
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
    p16(&mut out, desc.version);
    p16(&mut out, desc.flags());
    p32(&mut out, total as u32);
    for s in &secs {
        p32(&mut out, s.len() as u32);
    }
    for s in &secs {
        out.extend_from_slice(s);
    }
    out
}

#[derive(Clone, Copy)]
struct Cursor {
    at: usize,
    end: usize,
}

impl Cursor {
    fn new(at: usize, len: usize) -> Self {
        Cursor { at, end: at + len }
    }
    fn u8(&mut self, b: &[u8]) -> Result<u8, Error> {
        if self.at + 1 > self.end {
            return Err(Error::Truncated);
        }
        let v = b[self.at];
        self.at += 1;
        Ok(v)
    }
    fn u16(&mut self, b: &[u8]) -> Result<u16, Error> {
        if self.at + 2 > self.end {
            return Err(Error::Truncated);
        }
        let v = rd_u16(b, self.at);
        self.at += 2;
        Ok(v)
    }
    fn u32(&mut self, b: &[u8]) -> Result<u32, Error> {
        if self.at + 4 > self.end {
            return Err(Error::Truncated);
        }
        let v = rd_u32(b, self.at);
        self.at += 4;
        Ok(v)
    }
    fn done(&self) -> Result<(), Error> {
        if self.at == self.end {
            Ok(())
        } else {
            Err(Error::Length)
        }
    }
}

fn decode_u8_vec(b: &[u8], r: &mut Cursor, n: usize) -> Result<Vec<u8>, Error> {
    let mut out = Vec::new();
    let mut err: Option<Error> = None;
    let mut i = 0usize;
    while i < n && err.is_none() {
        match r.u8(b) {
            Ok(v) => out.push(v),
            Err(e) => err = Some(e),
        }
        i += 1;
    }
    match err {
        Some(e) => Err(e),
        None => Ok(out),
    }
}

fn decode_u16_vec(b: &[u8], r: &mut Cursor, n: usize) -> Result<Vec<u16>, Error> {
    let mut out = Vec::new();
    let mut err: Option<Error> = None;
    let mut i = 0usize;
    while i < n && err.is_none() {
        match r.u16(b) {
            Ok(v) => out.push(v),
            Err(e) => err = Some(e),
        }
        i += 1;
    }
    match err {
        Some(e) => Err(e),
        None => Ok(out),
    }
}

fn decode_u32_vec(b: &[u8], r: &mut Cursor, n: usize) -> Result<Vec<u32>, Error> {
    let mut out = Vec::new();
    let mut err: Option<Error> = None;
    let mut i = 0usize;
    while i < n && err.is_none() {
        match r.u32(b) {
            Ok(v) => out.push(v),
            Err(e) => err = Some(e),
        }
        i += 1;
    }
    match err {
        Some(e) => Err(e),
        None => Ok(out),
    }
}

fn decode_one_linc_term(b: &[u8], r: &mut Cursor) -> Result<(u16, u32), Error> {
    let reg = r.u16(b)?;
    let k = r.u32(b)?;
    Ok((reg, k))
}

fn decode_linc_terms(b: &[u8], r: &mut Cursor, m: usize) -> Result<Vec<(u16, u32)>, Error> {
    let mut out = Vec::new();
    let mut err: Option<Error> = None;
    let mut i = 0usize;
    while i < m && err.is_none() {
        match decode_one_linc_term(b, r) {
            Ok(v) => out.push(v),
            Err(e) => err = Some(e),
        }
        i += 1;
    }
    match err {
        Some(e) => Err(e),
        None => Ok(out),
    }
}

fn decode_one_dot_term(b: &[u8], r: &mut Cursor) -> Result<DotTerm, Error> {
    let src = r.u16(b)?;
    let br = r.u32(b)?;
    let gate = r.u8(b)?;
    let gate_pub = r.u16(b)?;
    Ok(DotTerm { src, br, gate, gate_pub })
}

fn decode_dot_terms(b: &[u8], r: &mut Cursor, m: usize) -> Result<Vec<DotTerm>, Error> {
    let mut out = Vec::new();
    let mut err: Option<Error> = None;
    let mut i = 0usize;
    while i < m && err.is_none() {
        match decode_one_dot_term(b, r) {
            Ok(v) => out.push(v),
            Err(e) => err = Some(e),
        }
        i += 1;
    }
    match err {
        Some(e) => Err(e),
        None => Ok(out),
    }
}

fn decode_one_lane_term(b: &[u8], r: &mut Cursor) -> Result<LaneTerm, Error> {
    let reg = r.u16(b)?;
    let sr = r.u32(b)?;
    let gate = r.u8(b)?;
    let gate_pub = r.u16(b)?;
    Ok(LaneTerm { r: reg, sr, gate, gate_pub })
}

fn decode_lane_terms(b: &[u8], r: &mut Cursor, m: usize) -> Result<Vec<LaneTerm>, Error> {
    let mut out = Vec::new();
    let mut err: Option<Error> = None;
    let mut i = 0usize;
    while i < m && err.is_none() {
        match decode_one_lane_term(b, r) {
            Ok(v) => out.push(v),
            Err(e) => err = Some(e),
        }
        i += 1;
    }
    match err {
        Some(e) => Err(e),
        None => Ok(out),
    }
}

fn decode_one_logup_lch(b: &[u8], r: &mut Cursor) -> Result<(u16, u16, u16), Error> {
    let a = r.u16(b)?;
    let c = r.u16(b)?;
    let h = r.u16(b)?;
    Ok((a, c, h))
}

fn decode_logup_lch(b: &[u8], r: &mut Cursor, k: usize) -> Result<Vec<(u16, u16, u16)>, Error> {
    let mut out = Vec::new();
    let mut err: Option<Error> = None;
    let mut i = 0usize;
    while i < k && err.is_none() {
        match decode_one_logup_lch(b, r) {
            Ok(v) => out.push(v),
            Err(e) => err = Some(e),
        }
        i += 1;
    }
    match err {
        Some(e) => Err(e),
        None => Ok(out),
    }
}

fn decode_instr_arith(b: &[u8], r: &mut Cursor, op: u8) -> Result<Instr, Error> {
    match op {
        OP_ADD => Ok(Instr::Add { d: r.u16(b)?, a: r.u16(b)?, b: r.u16(b)? }),
        OP_SUB => Ok(Instr::Sub { d: r.u16(b)?, a: r.u16(b)?, b: r.u16(b)? }),
        OP_MUL => Ok(Instr::Mul { d: r.u16(b)?, a: r.u16(b)?, b: r.u16(b)? }),
        OP_SQR => Ok(Instr::Sqr { d: r.u16(b)?, a: r.u16(b)? }),
        OP_SQSUB => Ok(Instr::SqSub { d: r.u16(b)?, a: r.u16(b)? }),
        OP_MULC => Ok(Instr::MulC { d: r.u16(b)?, a: r.u16(b)?, k: r.u32(b)? }),
        OP_ADDC => Ok(Instr::AddC { d: r.u16(b)?, a: r.u16(b)?, k: r.u32(b)? }),
        OP_FMA => Ok(Instr::Fma { d: r.u16(b)?, a: r.u16(b)?, b: r.u16(b)?, c: r.u16(b)? }),
        OP_PACK4 => {
            let d = r.u16(b)?;
            let v0 = r.u16(b)?;
            let v1 = r.u16(b)?;
            let v2 = r.u16(b)?;
            let v3 = r.u16(b)?;
            Ok(Instr::Pack4 { d, v: [v0, v1, v2, v3] })
        }
        OP_PMA => {
            let d = r.u16(b)?;
            let acc = r.u16(b)?;
            let s = r.u16(b)?;
            let v0 = r.u16(b)?;
            let v1 = r.u16(b)?;
            let v2 = r.u16(b)?;
            let v3 = r.u16(b)?;
            Ok(Instr::Pma { d, acc, s, v: [v0, v1, v2, v3] })
        }
        OP_SUM => {
            let d = r.u16(b)?;
            let m = r.u8(b)? as usize;
            let v = decode_u16_vec(b, r, m)?;
            Ok(Instr::Sum { d, r: v })
        }
        OP_LINC => {
            let d = r.u16(b)?;
            let m = r.u8(b)? as usize;
            let v = decode_linc_terms(b, r, m)?;
            Ok(Instr::Linc { d, t: v })
        }
        _ => Err(Error::Opcode),
    }
}

fn decode_instr_load_misc(b: &[u8], r: &mut Cursor, op: u8) -> Result<Instr, Error> {
    match op {
        OP_LDCOL => Ok(Instr::LdCol { d: r.u16(b)?, col: r.u16(b)?, open: r.u8(b)? }),
        OP_LDCOLS => Ok(Instr::LdCols { d: r.u16(b)?, col: r.u16(b)?, m: r.u16(b)?, open: r.u8(b)? }),
        OP_LDPUB => Ok(Instr::LdPub { d: r.u16(b)?, p: r.u16(b)? }),
        OP_LDCH => Ok(Instr::LdCh { d: r.u16(b)?, i: r.u16(b)? }),
        OP_LDCHS => Ok(Instr::LdChs { d: r.u16(b)?, i: r.u16(b)?, m: r.u16(b)? }),
        OP_LDK => Ok(Instr::LdK { d: r.u16(b)?, k: r.u32(b)? }),
        OP_MULP => Ok(Instr::MulP { d: r.u16(b)?, a: r.u16(b)?, p: r.u16(b)? }),
        OP_SEL => Ok(Instr::Sel { d: r.u16(b)?, p: r.u16(b)?, a: r.u16(b)?, b: r.u16(b)? }),
        OP_EMIT => Ok(Instr::Emit { a: r.u16(b)? }),
        OP_EMITSUM => Ok(Instr::EmitSum { a: r.u16(b)? }),
        OP_SELPROD => Ok(Instr::SelProd { d: r.u16(b)?, first: r.u8(b)?, len: r.u8(b)? }),
        OP_ROWSEL => Ok(Instr::RowSel { d: r.u16(b)?, row: r.u32(b)? }),
        OP_SELSUM => Ok(Instr::SelSum { d: r.u16(b)?, set: r.u8(b)?, hi: r.u16(b)?, lo: r.u16(b)? }),
        _ => Err(Error::Opcode),
    }
}

fn decode_instr_complex(b: &[u8], r: &mut Cursor, op: u8) -> Result<Instr, Error> {
    match op {
        OP_DOTS => {
            let d = r.u16(b)?;
            let m = r.u8(b)? as usize;
            let k = r.u8(b)?;
            let flags = r.u8(b)?;
            let t = decode_dot_terms(b, r, m)?;
            Ok(Instr::Dots { d, k, flags, t })
        }
        OP_LANES => {
            let d = r.u16(b)?;
            let m = r.u8(b)? as usize;
            let t = decode_lane_terms(b, r, m)?;
            Ok(Instr::Lanes { d, t })
        }
        OP_POS2 => Ok(Instr::Pos2 {
            d: r.u16(b)?,
            z: r.u16(b)?,
            s: r.u16(b)?,
            x: r.u16(b)?,
            u: r.u16(b)?,
            blk: r.u16(b)?,
            loc: r.u16(b)?,
            rate: r.u8(b)?,
        }),
        OP_LOGUP => {
            let d = r.u16(b)?;
            let tbl = r.u8(b)?;
            let k = r.u8(b)? as usize;
            let z = r.u16(b)?;
            let hi = r.u16(b)?;
            let lo = r.u16(b)?;
            let act = r.u16(b)?;
            let lch = decode_logup_lch(b, r, k)?;
            Ok(Instr::LogUp { d, tbl, z, hi, lo, act, lch })
        }
        _ => Err(Error::Opcode),
    }
}

fn decode_instr(b: &[u8], r: &mut Cursor) -> Result<Instr, Error> {
    let op = r.u8(b)?;
    match op {
        OP_ADD | OP_SUB | OP_MUL | OP_SQR | OP_SQSUB | OP_MULC | OP_ADDC | OP_FMA | OP_PACK4
        | OP_PMA | OP_SUM | OP_LINC => decode_instr_arith(b, r, op),
        OP_LDCOL | OP_LDCOLS | OP_LDPUB | OP_LDCH | OP_LDCHS | OP_LDK | OP_MULP | OP_SEL
        | OP_EMIT | OP_EMITSUM | OP_SELPROD | OP_ROWSEL | OP_SELSUM => {
            decode_instr_load_misc(b, r, op)
        }
        OP_DOTS | OP_LANES | OP_POS2 | OP_LOGUP => decode_instr_complex(b, r, op),
        _ => Err(Error::Opcode),
    }
}

struct ShapeDecoded {
    log_rows: u8,
    n_base: u16,
    n_c2: u16,
    n_c1: u16,
    openings: Vec<Opening>,
    tau: Vec<u8>,
    declared: Option<DeclaredMask>,
    active: Vec<(u32, u32)>,
}

fn decode_one_opening(b: &[u8], r: &mut Cursor) -> Result<Opening, Error> {
    let kind = r.u8(b)?;
    let param = r.u32(b)?;
    Ok(Opening { kind, param })
}

fn decode_openings(b: &[u8], r: &mut Cursor, n_open: usize) -> Result<Vec<Opening>, Error> {
    let mut out = Vec::new();
    let mut err: Option<Error> = None;
    let mut i = 0usize;
    while i < n_open && err.is_none() {
        match decode_one_opening(b, r) {
            Ok(v) => out.push(v),
            Err(e) => err = Some(e),
        }
        i += 1;
    }
    match err {
        Some(e) => Err(e),
        None => Ok(out),
    }
}

fn decode_one_boundary(b: &[u8], r: &mut Cursor, words: &[u16]) -> Result<u16, Error> {
    let idx = r.u8(b)? as usize;
    if idx >= words.len() {
        return Err(Error::Masking);
    }
    Ok(words[idx])
}

fn decode_boundary(
    b: &[u8],
    r: &mut Cursor,
    words: &[u16],
    n_boundary: usize,
) -> Result<Vec<u16>, Error> {
    let mut boundary = Vec::new();
    let mut err: Option<Error> = None;
    let mut i = 0usize;
    while i < n_boundary && err.is_none() {
        match decode_one_boundary(b, r, words) {
            Ok(v) => boundary.push(v),
            Err(e) => err = Some(e),
        }
        i += 1;
    }
    match err {
        Some(e) => Err(e),
        None => Ok(boundary),
    }
}

fn decode_one_pair(b: &[u8], r: &mut Cursor) -> Result<(u16, u16, u8), Error> {
    let start = r.u16(b)?;
    let stride = r.u16(b)?;
    let count = r.u8(b)?;
    Ok((start, stride, count))
}

fn decode_pairs_rest(b: &[u8], r: &mut Cursor) -> Result<Vec<(u16, u16, u8)>, Error> {
    let mut pairs = Vec::new();
    let mut err: Option<Error> = None;
    while r.at < r.end && err.is_none() {
        match decode_one_pair(b, r) {
            Ok(v) => pairs.push(v),
            Err(e) => err = Some(e),
        }
    }
    match err {
        Some(e) => Err(e),
        None => Ok(pairs),
    }
}

fn decode_u16_rest(b: &[u8], r: &mut Cursor) -> Result<Vec<u16>, Error> {
    let mut js = Vec::new();
    let mut err: Option<Error> = None;
    while r.at < r.end && err.is_none() {
        match r.u16(b) {
            Ok(v) => js.push(v),
            Err(e) => err = Some(e),
        }
    }
    match err {
        Some(e) => Err(e),
        None => Ok(js),
    }
}

fn decode_declared(b: &[u8], r: &mut Cursor, log_rows: u8) -> Result<DeclaredMask, Error> {
    if log_rows < 8 || log_rows > 16 {
        return Err(Error::Masking);
    }
    let kind = r.u8(b)?;
    let n_words = r.u8(b)? as usize;
    let words = decode_u16_vec(b, r, n_words)?;
    let n_boundary = 1usize << ((log_rows - 4) as u32);
    let boundary = decode_boundary(b, r, &words, n_boundary)?;
    let positions = match kind {
        0 => Positions::Pairs(decode_pairs_rest(b, r)?),
        1 => Positions::Table(decode_u16_rest(b, r)?),
        _ => return Err(Error::Masking),
    };
    Ok(DeclaredMask { positions, boundary })
}

fn decode_one_active_run(b: &[u8], r: &mut Cursor) -> Result<(u32, u32), Error> {
    let lo = r.u32(b)?;
    let hi = r.u32(b)?;
    Ok((lo, hi))
}

fn decode_active_runs(b: &[u8], r: &mut Cursor) -> Result<Vec<(u32, u32)>, Error> {
    let mut active = Vec::new();
    let mut err: Option<Error> = None;
    while r.at < r.end && err.is_none() {
        match decode_one_active_run(b, r) {
            Ok(v) => active.push(v),
            Err(e) => err = Some(e),
        }
    }
    match err {
        Some(e) => Err(e),
        None => Ok(active),
    }
}

fn decode_shape(
    b: &[u8],
    at: usize,
    len: usize,
    is_declared: bool,
    flags: u32,
) -> Result<ShapeDecoded, Error> {
    let mut r = Cursor::new(at, len);
    let log_rows = r.u8(b)?;
    let n_base = r.u16(b)?;
    let n_c2 = r.u16(b)?;
    let n_c1 = r.u16(b)?;
    let n_open = r.u8(b)? as usize;
    let openings = decode_openings(b, &mut r, n_open)?;
    let tau = decode_u8_vec(b, &mut r, (log_rows / 2) as usize)?;
    let declared = if is_declared {
        Some(decode_declared(b, &mut r, log_rows)?)
    } else {
        None
    };
    let active = if flags & FLAG_INTERVAL as u32 != 0 {
        let mut v = Vec::new();
        v.push((0u32, r.u32(b)?));
        v
    } else if flags & FLAG_ACTIVE_RUNS as u32 != 0 {
        decode_active_runs(b, &mut r)?
    } else {
        Vec::new()
    };
    r.done()?;
    Ok(ShapeDecoded { log_rows, n_base, n_c2, n_c1, openings, tau, declared, active })
}

fn decode_magic(b: &[u8], r: &mut Cursor) -> Result<[u8; 8], Error> {
    let m0 = r.u8(b)?;
    let m1 = r.u8(b)?;
    let m2 = r.u8(b)?;
    let m3 = r.u8(b)?;
    let m4 = r.u8(b)?;
    let m5 = r.u8(b)?;
    let m6 = r.u8(b)?;
    let m7 = r.u8(b)?;
    Ok([m0, m1, m2, m3, m4, m5, m6, m7])
}

fn decode_protocol(b: &[u8], at: usize, len: usize) -> Result<Protocol, Error> {
    let mut r = Cursor::new(at, len);
    let log_blowup = r.u8(b)?;
    let queries = r.u8(b)?;
    let query_blocks = r.u8(b)?;
    let query_draws = r.u16(b)?;
    let ood_points = r.u8(b)?;
    let ood_max_attempts = r.u8(b)?;
    let sumcheck_degree = r.u8(b)?;
    let pre_c2 = r.u8(b)?;
    let post_c2 = r.u8(b)?;
    let zk_flag = r.u8(b)?;
    let mask = r.u16(b)?;
    let zk = if zk_flag == 0 && mask == 0 {
        None
    } else if zk_flag == 1 {
        Some(mask)
    } else {
        return Err(Error::Protocol);
    };
    let zc = r.u16(b)?;
    let theta = r.u16(b)?;
    let s0 = r.u16(b)?;
    let s1 = r.u16(b)?;
    let s2 = r.u16(b)?;
    let slot_nodes = [s0, s1, s2];
    let f0 = r.u8(b)?;
    let f1 = r.u8(b)?;
    let fold_log_arity = [f0, f1];
    let magic = decode_magic(b, &mut r)?;
    let variant = r.u8(b)?;
    let lanes = r.u16(b)?;
    let helpers = r.u16(b)?;
    let links = r.u16(b)?;
    let link_degree = r.u8(b)?;
    let sl = r.u16(b)? as usize;
    let seed_domain = decode_u8_vec(b, &mut r, sl)?;
    let ol = r.u16(b)? as usize;
    let opening_domain = decode_u8_vec(b, &mut r, ol)?;
    r.done()?;
    Ok(Protocol {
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
    })
}

fn decode_publics(b: &[u8], at: usize, len: usize) -> Result<Vec<u8>, Error> {
    let mut r = Cursor::new(at, len);
    let n_pub = r.u16(b)? as usize;
    let pub_types = decode_u8_vec(b, &mut r, n_pub)?;
    r.done()?;
    Ok(pub_types)
}

fn decode_consts(b: &[u8], at: usize, len: usize) -> Result<Vec<u32>, Error> {
    let mut r = Cursor::new(at, len);
    let n_const = r.u16(b)? as usize;
    let consts = decode_u32_vec(b, &mut r, n_const)?;
    r.done()?;
    Ok(consts)
}

fn decode_poseidon_row24(b: &[u8], r: &mut Cursor) -> Result<[u32; 24], Error> {
    let mut row = [0u32; 24];
    let mut err: Option<Error> = None;
    let mut j = 0usize;
    while j < 24 && err.is_none() {
        match r.u32(b) {
            Ok(v) => row[j] = v,
            Err(e) => err = Some(e),
        }
        j += 1;
    }
    match err {
        Some(e) => Err(e),
        None => Ok(row),
    }
}

fn decode_poseidon_mat4x24(b: &[u8], r: &mut Cursor) -> Result<[[u32; 24]; 4], Error> {
    let r0 = decode_poseidon_row24(b, r)?;
    let r1 = decode_poseidon_row24(b, r)?;
    let r2 = decode_poseidon_row24(b, r)?;
    let r3 = decode_poseidon_row24(b, r)?;
    Ok([r0, r1, r2, r3])
}

fn decode_poseidon_internal(b: &[u8], r: &mut Cursor) -> Result<[u32; 22], Error> {
    let mut out = [0u32; 22];
    let mut err: Option<Error> = None;
    let mut i = 0usize;
    while i < 22 && err.is_none() {
        match r.u32(b) {
            Ok(v) => out[i] = v,
            Err(e) => err = Some(e),
        }
        i += 1;
    }
    match err {
        Some(e) => Err(e),
        None => Ok(out),
    }
}

fn decode_poseidon_shifts(b: &[u8], r: &mut Cursor) -> Result<[u8; 23], Error> {
    let mut out = [0u8; 23];
    let mut err: Option<Error> = None;
    let mut i = 0usize;
    while i < 23 && err.is_none() {
        match r.u8(b) {
            Ok(v) => out[i] = v,
            Err(e) => err = Some(e),
        }
        i += 1;
    }
    match err {
        Some(e) => Err(e),
        None => Ok(out),
    }
}

fn decode_poseidon(b: &[u8], at: usize, len: usize) -> Result<Option<Poseidon2Params>, Error> {
    let mut r = Cursor::new(at, len);
    let present = r.u8(b)?;
    let poseidon = if present == 1 {
        let rc_initial = decode_poseidon_mat4x24(b, &mut r)?;
        let rc_final = decode_poseidon_mat4x24(b, &mut r)?;
        let rc_internal = decode_poseidon_internal(b, &mut r)?;
        let shifts = decode_poseidon_shifts(b, &mut r)?;
        Some(Poseidon2Params { rc_initial, rc_final, rc_internal, shifts })
    } else if present == 0 {
        None
    } else {
        return Err(Error::Poseidon);
    };
    r.done()?;
    Ok(poseidon)
}

fn decode_rowgroup(b: &[u8], r: &mut Cursor) -> Result<RowGroup, Error> {
    let nlo = r.u8(b)? as usize;
    let lo = decode_u8_vec(b, r, nlo)?;
    let nhi = r.u16(b)? as usize;
    let hi = decode_u16_vec(b, r, nhi)?;
    Ok(RowGroup { lo, hi })
}

fn decode_rowset(b: &[u8], r: &mut Cursor) -> Result<RowSet, Error> {
    let nl = r.u8(b)?;
    let ng = r.u8(b)? as usize;
    let mut groups = Vec::new();
    let mut err: Option<Error> = None;
    let mut i = 0usize;
    while i < ng && err.is_none() {
        match decode_rowgroup(b, r) {
            Ok(v) => groups.push(v),
            Err(e) => err = Some(e),
        }
        i += 1;
    }
    match err {
        Some(e) => Err(e),
        None => Ok(RowSet { nl, groups }),
    }
}

fn decode_rowsets(b: &[u8], at: usize, len: usize) -> Result<Vec<RowSet>, Error> {
    let mut r = Cursor::new(at, len);
    let n_sets = r.u8(b)? as usize;
    let mut rowsets = Vec::new();
    let mut err: Option<Error> = None;
    let mut i = 0usize;
    while i < n_sets && err.is_none() {
        match decode_rowset(b, &mut r) {
            Ok(v) => rowsets.push(v),
            Err(e) => err = Some(e),
        }
        i += 1;
    }
    if let Some(e) = err {
        return Err(e);
    }
    r.done()?;
    Ok(rowsets)
}

fn decode_one_window(b: &[u8], r: &mut Cursor) -> Result<Window, Error> {
    let kind = r.u8(b)?;
    let a = r.u8(b)?;
    let c = r.u8(b)?;
    match kind {
        WINDOW_DIRECT => Ok(Window::Direct { start: a, len: c }),
        WINDOW_CONCAT => Ok(Window::Concat { a, b: c }),
        _ => Err(Error::LogUp),
    }
}

fn decode_windows(b: &[u8], r: &mut Cursor, nw: usize) -> Result<Vec<Window>, Error> {
    let mut windows = Vec::new();
    let mut err: Option<Error> = None;
    let mut i = 0usize;
    while i < nw && err.is_none() {
        match decode_one_window(b, r) {
            Ok(v) => windows.push(v),
            Err(e) => err = Some(e),
        }
        i += 1;
    }
    match err {
        Some(e) => Err(e),
        None => Ok(windows),
    }
}

#[inline(always)]
fn entry_key_le(a: Entry, b: Entry) -> bool {
    if a.side != b.side {
        a.side < b.side
    } else if a.lo != b.lo {
        a.lo < b.lo
    } else {
        a.block <= b.block
    }
}

fn merge_entry_run(src: &[Entry], lo: usize, mid: usize, hi: usize, dst: &mut Vec<Entry>) {
    let mut i = lo;
    let mut j = mid;
    while i < mid && j < hi {
        if entry_key_le(src[i], src[j]) {
            dst.push(src[i]);
            i += 1;
        } else {
            dst.push(src[j]);
            j += 1;
        }
    }
    while i < mid {
        dst.push(src[i]);
        i += 1;
    }
    while j < hi {
        dst.push(src[j]);
        j += 1;
    }
}

fn merge_entries_pass(src: &[Entry], width: usize) -> Vec<Entry> {
    let n = src.len();
    let mut dst = Vec::with_capacity(n);
    let mut lo = 0usize;
    while lo < n {
        let mid = if lo + width < n { lo + width } else { n };
        let hi = if mid + width < n { mid + width } else { n };
        merge_entry_run(src, lo, mid, hi, &mut dst);
        lo += 2 * width;
    }
    dst
}

fn sort_entries_by_key(mut entries: Vec<Entry>) -> Vec<Entry> {
    let n = entries.len();
    let mut width = 1usize;
    while width < n {
        entries = merge_entries_pass(&entries, width);
        width *= 2;
    }
    entries
}

fn decode_one_run_item(
    b: &[u8],
    r: &mut Cursor,
    side: u8,
    lo: u8,
    window: u8,
    cond: u8,
    cond_pub: u16,
) -> Result<Entry, Error> {
    let block = r.u16(b)?;
    let tag_delta = r.u32(b)?;
    Ok(Entry { side, block, lo, tag_delta, window, cond, cond_pub })
}

fn decode_one_run(b: &[u8], r: &mut Cursor, entries: &mut Vec<Entry>) -> Result<(), Error> {
    let side = r.u8(b)?;
    let lo = r.u8(b)?;
    let window = r.u8(b)?;
    let cond = r.u8(b)?;
    let cond_pub = r.u16(b)?;
    let count = r.u16(b)? as usize;
    let mut err: Option<Error> = None;
    let mut i = 0usize;
    while i < count && err.is_none() {
        match decode_one_run_item(b, r, side, lo, window, cond, cond_pub) {
            Ok(v) => entries.push(v),
            Err(e) => err = Some(e),
        }
        i += 1;
    }
    match err {
        Some(e) => Err(e),
        None => Ok(()),
    }
}

fn decode_table_runs(b: &[u8], r: &mut Cursor, ne: usize) -> Result<Vec<Entry>, Error> {
    let n_runs = r.u16(b)? as usize;
    let mut entries = Vec::new();
    let mut err: Option<Error> = None;
    let mut i = 0usize;
    while i < n_runs && err.is_none() {
        if let Err(e) = decode_one_run(b, r, &mut entries) {
            err = Some(e);
        }
        i += 1;
    }
    if let Some(e) = err {
        return Err(e);
    }
    if entries.len() != ne {
        return Err(Error::LogUp);
    }
    // The declared order of the builder is (side, lo, block).
    Ok(sort_entries_by_key(entries))
}

fn decode_one_entry_flat(b: &[u8], r: &mut Cursor) -> Result<Entry, Error> {
    let side = r.u8(b)?;
    let block = r.u16(b)?;
    let lo = r.u8(b)?;
    let tag_delta = r.u32(b)?;
    let window = r.u8(b)?;
    let cond = r.u8(b)?;
    let cond_pub = r.u16(b)?;
    Ok(Entry { side, block, lo, tag_delta, window, cond, cond_pub })
}

fn decode_table_entries_flat(b: &[u8], r: &mut Cursor, ne: usize) -> Result<Vec<Entry>, Error> {
    let mut entries = Vec::new();
    let mut err: Option<Error> = None;
    let mut i = 0usize;
    while i < ne && err.is_none() {
        match decode_one_entry_flat(b, r) {
            Ok(v) => entries.push(v),
            Err(e) => err = Some(e),
        }
        i += 1;
    }
    match err {
        Some(e) => Err(e),
        None => Ok(entries),
    }
}

fn decode_one_table(b: &[u8], r: &mut Cursor, has_runs: bool) -> Result<Table, Error> {
    let n_p = r.u8(b)?;
    let n_c = r.u8(b)?;
    let nl = r.u8(b)?;
    let n_lanes = r.u8(b)?;
    let tag_base = r.u32(b)?;
    let nw = r.u8(b)? as usize;
    let windows = decode_windows(b, r, nw)?;
    let ne = r.u16(b)? as usize;
    let entries = if has_runs {
        decode_table_runs(b, r, ne)?
    } else {
        decode_table_entries_flat(b, r, ne)?
    };
    Ok(Table { n_p, n_c, nl, n_lanes, tag_base, windows, entries })
}

fn decode_tables(b: &[u8], at: usize, len: usize, has_runs: bool) -> Result<Vec<Table>, Error> {
    let mut r = Cursor::new(at, len);
    let n_tables = r.u8(b)? as usize;
    let mut tables = Vec::new();
    let mut err: Option<Error> = None;
    let mut i = 0usize;
    while i < n_tables && err.is_none() {
        match decode_one_table(b, &mut r, has_runs) {
            Ok(v) => tables.push(v),
            Err(e) => err = Some(e),
        }
        i += 1;
    }
    if let Some(e) = err {
        return Err(e);
    }
    r.done()?;
    Ok(tables)
}

fn decode_program(b: &[u8], at: usize, len: usize) -> Result<(u16, Vec<Instr>), Error> {
    let mut r = Cursor::new(at, len);
    let n_regs = r.u16(b)?;
    let n_instr = r.u16(b)? as usize;
    let mut program = Vec::new();
    let mut err: Option<Error> = None;
    let mut i = 0usize;
    while i < n_instr && err.is_none() {
        match decode_instr(b, &mut r) {
            Ok(v) => program.push(v),
            Err(e) => err = Some(e),
        }
        i += 1;
    }
    if let Some(e) = err {
        return Err(e);
    }
    r.done()?;
    Ok((n_regs, program))
}

/// Parse the grammar of section 3 without the semantic checks of `validate`.
pub fn decode(b: &[u8]) -> Result<Desc, Error> {
    let air = crate::air::view(b)?;
    let has_runs = air.flags & FLAG_RUNS as u32 != 0;
    let is_declared = air.declared();
    let version = air.version as u16;
    let masked = air.masked;
    let flags = air.flags;
    let sh_at = air.sec_start[SEC_SHAPE];
    let sh_len = air.sec_len[SEC_SHAPE];
    let pr_at = air.sec_start[SEC_PROTOCOL];
    let pr_len = air.sec_len[SEC_PROTOCOL];
    let pu_at = air.sec_start[SEC_PUBLIC];
    let pu_len = air.sec_len[SEC_PUBLIC];
    let co_at = air.sec_start[SEC_CONST];
    let co_len = air.sec_len[SEC_CONST];
    let po_at = air.sec_start[SEC_POSEIDON];
    let po_len = air.sec_len[SEC_POSEIDON];
    let rs_at = air.sec_start[SEC_ROWSETS];
    let rs_len = air.sec_len[SEC_ROWSETS];
    let lu_at = air.sec_start[SEC_LOGUP];
    let lu_len = air.sec_len[SEC_LOGUP];
    let pg_at = air.sec_start[SEC_PROGRAM];
    let pg_len = air.sec_len[SEC_PROGRAM];
    let shape = decode_shape(b, sh_at, sh_len, is_declared, flags)?;
    let protocol = decode_protocol(b, pr_at, pr_len)?;
    let pub_types = decode_publics(b, pu_at, pu_len)?;
    let consts = decode_consts(b, co_at, co_len)?;
    let poseidon = decode_poseidon(b, po_at, po_len)?;
    let rowsets = decode_rowsets(b, rs_at, rs_len)?;
    let tables = decode_tables(b, lu_at, lu_len, has_runs)?;
    let (n_regs, program) = decode_program(b, pg_at, pg_len)?;
    Ok(Desc {
        version,
        declared: shape.declared,
        masked,
        active: shape.active,
        runs: has_runs,
        log_rows: shape.log_rows,
        n_base: shape.n_base,
        n_c2: shape.n_c2,
        n_c1: shape.n_c1,
        openings: shape.openings,
        tau: shape.tau,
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
    /// Version 2: `d = sum_t [gate_t] sr_t r_t`.
    pub fn lanes(&mut self, t: &[LaneTerm]) -> u16 {
        let d = self.alloc(1);
        self.instrs.push(Instr::Lanes { d, t: t.to_vec() });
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

/// Call `f` on every register operand an instruction reads.
pub fn for_each_read(ins: &mut Instr, f: &mut dyn FnMut(&mut u16)) {
    match ins {
        Instr::Add { a, b, .. } | Instr::Sub { a, b, .. } | Instr::Mul { a, b, .. } | Instr::Sel { a, b, .. } => {
            f(a);
            f(b)
        }
        Instr::Sqr { a, .. } | Instr::SqSub { a, .. } | Instr::MulC { a, .. } | Instr::AddC { a, .. } | Instr::MulP { a, .. } => f(a),
        Instr::Fma { a, b, c, .. } => {
            f(a);
            f(b);
            f(c)
        }
        Instr::Pack4 { v, .. } => v.iter_mut().for_each(|x| f(x)),
        Instr::Pma { acc, s, v, .. } => {
            f(acc);
            f(s);
            v.iter_mut().for_each(|x| f(x))
        }
        Instr::Sum { r, .. } => r.iter_mut().for_each(|x| f(x)),
        Instr::Linc { t, .. } => t.iter_mut().for_each(|q| f(&mut q.0)),
        Instr::Lanes { t, .. } => t.iter_mut().for_each(|q| f(&mut q.r)),
        Instr::Dots { t, .. } => t.iter_mut().for_each(|q| f(&mut q.src)),
        Instr::Emit { a } | Instr::EmitSum { a } => f(a),
        // Blocks: only the first register is passed; callers that need the
        // whole block use the Lean-style `reads` of the test transcription.
        Instr::SelSum { hi, lo, .. } => {
            f(hi);
            f(lo)
        }
        Instr::Pos2 { z, s, x, u, blk, loc, .. } => {
            f(z);
            f(s);
            f(x);
            f(u);
            f(blk);
            f(loc)
        }
        Instr::LogUp { z, hi, lo, act, lch, .. } => {
            f(z);
            f(hi);
            f(lo);
            f(act);
            for q in lch.iter_mut() {
                f(&mut q.0);
                f(&mut q.1);
                f(&mut q.2)
            }
        }
        Instr::LdCol { .. } | Instr::LdCols { .. } | Instr::LdPub { .. } | Instr::LdCh { .. } | Instr::LdChs { .. } | Instr::LdK { .. } => {}
        Instr::SelProd { .. } | Instr::RowSel { .. } => {}
    }
}

/// The first output register and the output count of an instruction.
fn writes_of(ins: &Instr) -> Vec<u16> {
    let (d, m): (u16, u16) = match ins {
        Instr::LdCols { d, m, .. } | Instr::LdChs { d, m, .. } => (*d, *m),
        Instr::SelProd { d, len, .. } => (*d, 1 << len),
        Instr::Dots { d, k, flags, .. } => (*d, *k as u16 + *flags as u16),
        Instr::Pos2 { d, .. } => (*d, 7),
        Instr::LogUp { d, lch, .. } => (*d, lch.len() as u16),
        Instr::Emit { .. } | Instr::EmitSum { .. } => (0, 0),
        Instr::Add { d, .. }
        | Instr::Sub { d, .. }
        | Instr::Mul { d, .. }
        | Instr::Sqr { d, .. }
        | Instr::MulC { d, .. }
        | Instr::AddC { d, .. }
        | Instr::Fma { d, .. }
        | Instr::SqSub { d, .. }
        | Instr::Pack4 { d, .. }
        | Instr::Pma { d, .. }
        | Instr::Sum { d, .. }
        | Instr::Linc { d, .. }
        | Instr::Lanes { d, .. }
        | Instr::LdCol { d, .. }
        | Instr::LdPub { d, .. }
        | Instr::LdCh { d, .. }
        | Instr::LdK { d, .. }
        | Instr::MulP { d, .. }
        | Instr::Sel { d, .. }
        | Instr::RowSel { d, .. }
        | Instr::SelSum { d, .. } => (*d, 1),
    };
    (d..d + m).collect()
}

/// Whether some `SUM` of `prog` writes register `d` (the conversion in
/// `Desc::to_v2` keeps output registers).
fn self_was_sum(prog: &[Instr], d: u16) -> bool {
    prog.iter().any(|i| matches!(i, Instr::Sum { d: t, .. } if *t == d))
}
