//! A direct transcription of the Lean predicates `s8`, `s9`, `s10` and `s11`
//! of `proofs/v2/starkgen/StarkGen/Bytecode/Checks.lean` over a decoded
//! description, written from the Lean text (lists, folds, the `Tag` type)
//! and not from `src/register.rs`, for the differential test against
//! `register`. `s10` is the corrected rule: every register of the `hi` and
//! `lo` blocks, and of the blocks a `SELSUM` activity read when it ran.
#![allow(dead_code)]

use solmath_stark_air::builder::*;

fn block(x: u16, m: usize) -> Vec<usize> {
    (0..m).map(|i| x as usize + i).collect()
}

fn set_nl(d: &Desc, s: u8) -> u32 {
    d.rowsets.get(s as usize).map(|r| r.nl as u32).unwrap_or(0)
}

fn set_rows(d: &Desc, s: u8) -> Vec<u32> {
    let Some(r) = d.rowsets.get(s as usize) else { return vec![] };
    let mut out = vec![];
    for g in &r.groups {
        for &h in &g.hi {
            for &l in &g.lo {
                out.push(((h as u32) << r.nl) + l as u32);
            }
        }
    }
    out
}

/// `reads` of the Lean model.
pub fn reads(d: &Desc, ins: &Instr) -> Vec<usize> {
    let n = d.log_rows as u32;
    match ins {
        Instr::Add { a, b, .. } | Instr::Sub { a, b, .. } | Instr::Mul { a, b, .. } => vec![*a as usize, *b as usize],
        Instr::Sqr { a, .. } | Instr::SqSub { a, .. } | Instr::MulC { a, .. } | Instr::AddC { a, .. } | Instr::MulP { a, .. } => {
            vec![*a as usize]
        }
        Instr::Fma { a, b, c, .. } => vec![*a as usize, *b as usize, *c as usize],
        Instr::Pack4 { v, .. } => v.iter().map(|&x| x as usize).collect(),
        Instr::Pma { acc, s, v, .. } => {
            let mut r = vec![*acc as usize, *s as usize];
            r.extend(v.iter().map(|&x| x as usize));
            r
        }
        Instr::Sum { r, .. } => r.iter().map(|&x| x as usize).collect(),
        Instr::Linc { t, .. } => t.iter().map(|q| q.0 as usize).collect(),
        Instr::LdCol { .. } | Instr::LdCols { .. } | Instr::LdPub { .. } | Instr::LdCh { .. } | Instr::LdChs { .. } | Instr::LdK { .. } => {
            vec![]
        }
        Instr::Sel { a, b, .. } => vec![*a as usize, *b as usize],
        Instr::Emit { a } | Instr::EmitSum { a } => vec![*a as usize],
        Instr::SelProd { .. } | Instr::RowSel { .. } => vec![],
        Instr::SelSum { set, hi, lo, .. } => {
            let nl = set_nl(d, *set);
            let mut r = block(*hi, 1 << (n - nl));
            r.extend(block(*lo, 1 << nl));
            r
        }
        Instr::Dots { t, .. } => t.iter().map(|q| q.src as usize).collect(),
        // Version 2 (the appendix of AIR-LEAN-INTERFACE.md).
        Instr::Lanes { t, .. } => t.iter().map(|q| q.r as usize).collect(),
        Instr::Pos2 { z, s, x, u, blk, loc, .. } => {
            let mut r = block(*z, 24);
            r.extend(block(*s, 24));
            r.extend(block(*x, 24));
            r.extend(block(*u, 3));
            r.push(*blk as usize);
            r.extend(block(*loc, 16));
            r
        }
        Instr::LogUp { tbl, z, hi, lo, act, lch, .. } => {
            let tb = &d.tables[*tbl as usize];
            let nl = tb.nl as u32;
            let mut r = block(*z, tb.n_lanes as usize);
            r.extend(block(*hi, 1 << (n - nl)));
            r.extend(block(*lo, 1 << nl));
            r.push(*act as usize);
            for q in lch {
                r.extend([q.0 as usize, q.1 as usize, q.2 as usize]);
            }
            r
        }
    }
}

/// `writes` of the Lean model.
pub fn writes(ins: &Instr) -> Vec<usize> {
    match ins {
        Instr::LdCols { d, m, .. } | Instr::LdChs { d, m, .. } => block(*d, *m as usize),
        Instr::SelProd { d, len, .. } => block(*d, 1 << len),
        Instr::Dots { d, k, flags, .. } => block(*d, *k as usize + *flags as usize),
        Instr::Pos2 { d, .. } => block(*d, 7),
        Instr::LogUp { d, lch, .. } => block(*d, lch.len()),
        Instr::Emit { .. } | Instr::EmitSum { .. } => vec![],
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
        | Instr::LdCol { d, .. }
        | Instr::LdPub { d, .. }
        | Instr::LdCh { d, .. }
        | Instr::LdK { d, .. }
        | Instr::MulP { d, .. }
        | Instr::Sel { d, .. }
        | Instr::RowSel { d, .. }
        | Instr::SelSum { d, .. }
        | Instr::Lanes { d, .. } => vec![*d as usize],
    }
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Tag {
    Clean,
    SelProd(u32, u32, usize),
    /// `SELSUM` of a set; the flag records whether, when it ran, its two
    /// blocks carried the `SELPROD` tags of the set's split (corrected s10).
    SelSum(u8, bool),
    Col(u16, bool),
    Mu,
    Logup(usize),
    Dirty,
}

fn is_clean(d: &Desc, t: Tag) -> bool {
    match t {
        Tag::Clean | Tag::SelProd(..) | Tag::SelSum(..) => true,
        Tag::Col(c, _) => (c as u32) < d.n_base as u32,
        _ => false,
    }
}

struct Walk {
    tag: Vec<Tag>,
    /// (hi, lo, act, h1, h2, h1_col, h2_col, table)
    logup: Option<(usize, usize, usize, usize, usize, Option<u16>, Option<u16>, u8)>,
    lanes: Vec<Tag>,
    ok: bool,
}

fn blocks_are_selprod(tag: &[Tag], hi: u16, lo: u16, n: u32, nl: u32) -> bool {
    (0..1usize << (n - nl)).all(|i| tag[hi as usize + i] == Tag::SelProd(0, n - nl, i))
        && (0..1usize << nl).all(|i| tag[lo as usize + i] == Tag::SelProd(n - nl, nl, i))
}

fn scope_walk(d: &Desc) -> Walk {
    let n = d.log_rows as u32;
    let mut w = Walk { tag: vec![Tag::Dirty; 65536], logup: None, lanes: vec![], ok: true };
    w.tag[0] = Tag::Clean;
    w.tag[1] = Tag::Clean;
    let is_identity = |open: u8| {
        d.openings
            .get(open as usize)
            .map(|op| op.kind == solmath_stark_air::format::OPEN_IDENTITY)
            .unwrap_or(false)
    };
    for ins in &d.program {
        match ins {
            Instr::LdCol { d: t, col, open } => w.tag[*t as usize] = Tag::Col(*col, is_identity(*open)),
            Instr::LdCols { d: t, col, m, open } => {
                let id = is_identity(*open);
                for i in 0..*m {
                    w.tag[(*t + i) as usize] = Tag::Col(col + i, id);
                }
            }
            Instr::LdCh { d: t, i } => w.tag[*t as usize] = if *i as u32 == n + 5 { Tag::Mu } else { Tag::Dirty },
            Instr::LdChs { d: t, i, m } => {
                for k in 0..*m {
                    w.tag[(*t + k) as usize] = if (*i + k) as u32 == n + 5 { Tag::Mu } else { Tag::Dirty };
                }
            }
            Instr::SelProd { d: t, first, len } => {
                for i in 0..1usize << len {
                    w.tag[*t as usize + i] = Tag::SelProd(*first as u32, *len as u32, i);
                }
            }
            Instr::SelSum { d: t, set, hi, lo } => {
                let clean = reads(d, ins).iter().all(|&r| is_clean(d, w.tag[r]));
                let nl = set_nl(d, *set);
                let sel = nl >= 1 && n - nl >= 1 && blocks_are_selprod(&w.tag, *hi, *lo, n, nl);
                w.tag[*t as usize] = if clean { Tag::SelSum(*set, sel) } else { Tag::Dirty };
            }
            Instr::LogUp { d: t, tbl, z, hi, lo, act, lch } => {
                let tab = &d.tables[*tbl as usize];
                let nl = tab.nl as u32;
                let sel_ok = nl >= 1 && n - nl >= 1 && blocks_are_selprod(&w.tag, *hi, *lo, n, nl);
                let rows: Vec<u32> = tab.entries.iter().map(|e| ((e.block as u32) << nl) + e.lo as u32).collect();
                let act_ok = *act == 1
                    || match w.tag[*act as usize] {
                        Tag::SelSum(set, true) => {
                            let sr = set_rows(d, set);
                            set_nl(d, set) == nl && rows.iter().all(|r| sr.contains(r))
                        }
                        _ => false,
                    };
                let win_ok = block(*z, tab.n_lanes as usize).iter().all(|&r| is_clean(d, w.tag[r]));
                w.ok = w.ok && sel_ok && act_ok && win_ok;
                for j in 0..lch.len() {
                    w.tag[*t as usize + j] = Tag::Logup(j);
                }
                let h = |j: usize| lch.get(j).map(|q| q.2 as usize).unwrap_or(0);
                let hcol = |r: usize| match w.tag[r] {
                    Tag::Col(c, true) if c >= d.n_base && c < d.n_base + d.n_c2 => Some(c),
                    _ => None,
                };
                let (h1, h2) = (h(0), h(1));
                w.logup = Some((*hi as usize, *lo as usize, *act as usize, h1, h2, hcol(h1), hcol(h2), *tbl));
            }
            Instr::Emit { a } => w.lanes.push(w.tag[*a as usize]),
            Instr::EmitSum { .. } => {}
            _ => {
                let clean = reads(d, ins).iter().all(|&r| is_clean(d, w.tag[r]));
                for r in writes(ins) {
                    w.tag[r] = if clean { Tag::Clean } else { Tag::Dirty };
                }
            }
        }
    }
    w
}

/// `s8`.
pub fn s8(d: &Desc) -> bool {
    let s = scope_walk(d);
    let k = s.lanes.len();
    if d.tables.is_empty() {
        s.lanes.iter().all(|&t| is_clean(d, t))
    } else {
        k >= 2 && s.lanes[..k - 2].iter().all(|&t| is_clean(d, t)) && s.lanes[k - 2..] == [Tag::Logup(0), Tag::Logup(1)]
    }
}

/// `s9`.
pub fn s9(d: &Desc) -> bool {
    let code = &d.program;
    let k = code.len();
    let no_sum = |l: &[Instr]| l.iter().all(|i| !matches!(i, Instr::EmitSum { .. }));
    if d.tables.is_empty() {
        return no_sum(code);
    }
    let Some((_, _, act, h1, h2, h1_col, h2_col, _)) = scope_walk(d).logup else { return false };
    let distinct_helpers = matches!((h1_col, h2_col), (Some(c1), Some(c2)) if c1 != c2);
    if !distinct_helpers || k < 7 {
        return false;
    }
    let n = d.log_rows as u16;
    let (pre, tail) = code.split_at(k - 7);
    let (act, h1, h2) = (act as u16, h1 as u16, h2 as u16);
    match tail {
        [Instr::LdCh { d: m, i }, Instr::Sqr { d: m2, a: m_ }, Instr::Sub { d: na, a: one, b: act_ }, Instr::Fma { d: c, a: m2_, b: na_, c: m__ }, Instr::Fma { d: hc, a: m2__, b: h2_, c: h1_ }, Instr::Mul { d: s, a: c_, b: hc_ }, Instr::EmitSum { a: s_ }] =>
        {
            let after: Vec<&Instr> = pre.iter().rev().take_while(|i| !matches!(i, Instr::LogUp { .. })).collect();
            no_sum(pre)
                && *i == n + 5
                && m_ == m
                && *one == 1
                && *act_ == act
                && m2_ == m2
                && na_ == na
                && m__ == m
                && m2__ == m2
                && *h2_ == h2
                && *h1_ == h1
                && c_ == c
                && hc_ == hc
                && s_ == s
                && [act, h1, h2].iter().all(|r| r != m && r != m2 && r != na && r != c && r != hc)
                && m2 != m
                && na != m
                && na != m2
                && c != m2
                && hc != c
                && after.iter().all(|i| writes(i).iter().all(|&w| w != act as usize && w != h1 as usize && w != h2 as usize))
        }
        _ => false,
    }
}

/// `s10`.
pub fn s10(d: &Desc) -> bool {
    scope_walk(d).ok
}

// Degrees of the Lean walk, saturating at 255 (`dmax`, `dadd`, `dscale`).
type Deg = Vec<u32>;

fn dz(n: usize) -> Deg {
    vec![0; n]
}
fn dmax(a: &Deg, b: &Deg) -> Deg {
    a.iter().zip(b).map(|(x, y)| *x.max(y)).collect()
}
fn dadd(a: &Deg, b: &Deg) -> Deg {
    a.iter().zip(b).map(|(x, y)| (x + y).min(255)).collect()
}
fn dscale(a: &Deg, k: u32) -> Deg {
    a.iter().map(|x| (x * k).min(255)).collect()
}
fn dmax_l(n: usize, l: &[Deg]) -> Deg {
    l.iter().fold(dz(n), |a, b| dmax(&a, b))
}

#[allow(clippy::too_many_arguments)]
fn pos2_deg(n: usize, zall: &Deg, z0: &Deg, xr: &Deg, sall: &Deg, u: &[Deg], blk: &Deg, loc: &[Deg]) -> Vec<Deg> {
    let lmax = |idx: &[usize]| dmax_l(n, &idx.iter().map(|&i| loc[i].clone()).collect::<Vec<_>>());
    let a = dscale(&dmax(zall, xr), 5);
    let lead = dscale(&a, 5);
    let cf = lmax(&[1, 9, 10]);
    let m = dscale(&dmax(zall, &cf), 5);
    let full = dscale(&dmax(&m, &cf), 5);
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
    let cd = lmax(&[6, 7, 8]);
    let e0 = dscale(&dmax(z0, &cd), 5);
    let afterd = dmax(&e0, zall);
    let dbl = dmax(&dscale(&dmax(&afterd, &cd), 5), &afterd);
    let km = dmax(
        &dmax(&dmax(&dadd(&loc[0], &dmax(sall, &lead)), &dadd(&cf, &dmax(sall, &full))), &dadd(&cq, &dmax(sall, &quad))),
        &dadd(&cd, &dmax(sall, &dbl)),
    );
    (0..7)
        .map(|g| if g < 6 { dadd(blk, &km) } else { dadd(blk, &dadd(&cq, &dmax(&r1, &dmax(&r2, &r3)))) })
        .collect()
}

fn logup_deg(n: usize, tb: &Table, zd: &Deg, rho: &Deg, actd: &Deg, hmax: &Deg, chd: &Deg) -> Deg {
    let lam_pow = dscale(chd, 64);
    let v = dadd(rho, &dmax(&dadd(&lam_pow, zd), &dz(n)));
    let delta = dmax(&v, chd);
    let dp = dscale(&delta, tb.n_p as u32);
    let dc = dscale(&delta, tb.n_c as u32);
    let npd = dadd(rho, &dscale(&delta, tb.n_p as u32 - 1));
    let ncd = dadd(rho, &dscale(&delta, tb.n_c as u32 - 1));
    let inner = dmax(&dadd(&dp, &dmax(&dadd(hmax, &dc), &ncd)), &dadd(&dc, &npd));
    dadd(actd, &dadd(&dadd(&dp, &dc), &inner))
}

/// `s11`: every coordinate `j < n` of the constraint and sum degrees of the
/// Lean walk is below 255.
pub fn s11(d: &Desc) -> bool {
    let n = d.log_rows as usize;
    let mut deg: Vec<Deg> = vec![dz(n); 65536];
    let (mut cdeg, mut sdeg) = (dz(n), dz(n));
    let bd = |deg: &Vec<Deg>, x: u16, m: usize| dmax_l(n, &block(x, m).iter().map(|&r| deg[r].clone()).collect::<Vec<_>>());
    let open_deg = |o: u8| -> Deg {
        let succ = d.openings.get(o as usize).map(|op| op.kind == solmath_stark_air::format::OPEN_SUCCESSOR).unwrap_or(false);
        (0..n).map(|j| if succ { j as u32 + 1 } else { 1 }).collect()
    };
    for ins in &d.program {
        let out: Vec<Deg> = match ins {
            Instr::Add { a, b, .. } | Instr::Sub { a, b, .. } | Instr::Sel { a, b, .. } => vec![dmax(&deg[*a as usize], &deg[*b as usize])],
            Instr::Mul { a, b, .. } => vec![dadd(&deg[*a as usize], &deg[*b as usize])],
            Instr::Sqr { a, .. } | Instr::SqSub { a, .. } => vec![dscale(&deg[*a as usize], 2)],
            Instr::MulC { a, .. } | Instr::AddC { a, .. } | Instr::MulP { a, .. } => vec![deg[*a as usize].clone()],
            Instr::Fma { a, b, c, .. } => vec![dmax(&dadd(&deg[*a as usize], &deg[*b as usize]), &deg[*c as usize])],
            Instr::Pack4 { v, .. } => vec![dmax_l(n, &v.iter().map(|&x| deg[x as usize].clone()).collect::<Vec<_>>())],
            Instr::Pma { acc, s, v, .. } => {
                let vm = dmax_l(n, &v.iter().map(|&x| deg[x as usize].clone()).collect::<Vec<_>>());
                vec![dmax(&deg[*acc as usize], &dadd(&deg[*s as usize], &vm))]
            }
            Instr::Sum { r, .. } => vec![dmax_l(n, &r.iter().map(|&x| deg[x as usize].clone()).collect::<Vec<_>>())],
            Instr::Linc { t, .. } => vec![dmax_l(n, &t.iter().map(|q| deg[q.0 as usize].clone()).collect::<Vec<_>>())],
            Instr::LdCol { open, .. } | Instr::LdCols { open, .. } => vec![open_deg(*open)],
            Instr::LdPub { .. } | Instr::LdCh { .. } | Instr::LdChs { .. } | Instr::LdK { .. } => vec![dz(n)],
            Instr::SelProd { first, len, .. } => {
                vec![(0..n).map(|j| if (*first as usize) <= j && j < (*first + *len) as usize { 1 } else { 0 }).collect()]
            }
            Instr::RowSel { .. } => vec![vec![1; n]],
            Instr::SelSum { set, hi, lo, .. } => {
                let nl = set_nl(d, *set) as usize;
                vec![dadd(&bd(&deg, *hi, 1 << (n - nl)), &bd(&deg, *lo, 1 << nl))]
            }
            Instr::Dots { t, .. } => vec![dmax_l(n, &t.iter().map(|q| deg[q.src as usize].clone()).collect::<Vec<_>>())],
            Instr::Lanes { t, .. } => vec![dmax_l(n, &t.iter().map(|q| deg[q.r as usize].clone()).collect::<Vec<_>>())],
            Instr::Pos2 { z, s, x, u, blk, loc, rate, .. } => {
                let xr = if *rate == 0 { dz(n) } else { bd(&deg, *x, *rate as usize) };
                let us: Vec<Deg> = (0..3).map(|i| deg[(*u + i) as usize].clone()).collect();
                let ls: Vec<Deg> = (0..16).map(|i| deg[(*loc + i) as usize].clone()).collect();
                pos2_deg(n, &bd(&deg, *z, 24), &deg[*z as usize], &xr, &bd(&deg, *s, 24), &us, &deg[*blk as usize], &ls)
            }
            Instr::LogUp { tbl, z, hi, lo, act, lch, .. } => {
                let tb = &d.tables[*tbl as usize];
                let nl = tb.nl as usize;
                let rho = dadd(&bd(&deg, *hi, 1 << (n - nl)), &bd(&deg, *lo, 1 << nl));
                let hmax = dmax_l(n, &lch.iter().map(|q| deg[q.2 as usize].clone()).collect::<Vec<_>>());
                let chd = dmax_l(n, &lch.iter().flat_map(|q| [deg[q.0 as usize].clone(), deg[q.1 as usize].clone()]).collect::<Vec<_>>());
                vec![logup_deg(n, tb, &bd(&deg, *z, tb.n_lanes as usize), &rho, &deg[*act as usize], &hmax, &chd)]
            }
            Instr::Emit { a } => {
                cdeg = dmax(&cdeg, &deg[*a as usize]);
                vec![]
            }
            Instr::EmitSum { a } => {
                sdeg = dmax(&sdeg, &deg[*a as usize]);
                vec![]
            }
        };
        let ws = writes(ins);
        for (g, r) in ws.iter().enumerate() {
            deg[*r] = if out.len() == 7 { out[g].clone() } else { out[0].clone() };
        }
    }
    (0..n).all(|j| cdeg[j] < 255 && sdeg[j] < 255)
}

/// Deterministic generator (same as `common::Rng`, repeated so that this
/// file can be included on its own).
pub struct MRng(pub u64);
impl MRng {
    pub fn u64(&mut self) -> u64 {
        self.0 = self.0.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
        let mut x = self.0;
        x ^= x >> 29;
        x = x.wrapping_mul(0xbf58476d1ce4e5b9);
        x ^ (x >> 32)
    }
    pub fn below(&mut self, n: usize) -> usize {
        (self.u64() % n.max(1) as u64) as usize
    }
}

fn reg_fields(ins: &mut Instr) -> Vec<&mut u16> {
    match ins {
        Instr::Add { d, a, b } | Instr::Sub { d, a, b } | Instr::Mul { d, a, b } => vec![d, a, b],
        Instr::Sqr { d, a } | Instr::SqSub { d, a } | Instr::MulC { d, a, .. } | Instr::AddC { d, a, .. } | Instr::MulP { d, a, .. } => {
            vec![d, a]
        }
        Instr::Fma { d, a, b, c } => vec![d, a, b, c],
        Instr::Sel { d, a, b, .. } => vec![d, a, b],
        Instr::Pack4 { d, v } => {
            let mut r: Vec<&mut u16> = vec![d];
            r.extend(v.iter_mut());
            r
        }
        Instr::Pma { d, acc, s, v } => {
            let mut r: Vec<&mut u16> = vec![d, acc, s];
            r.extend(v.iter_mut());
            r
        }
        Instr::Sum { d, r } => {
            let mut o: Vec<&mut u16> = vec![d];
            o.extend(r.iter_mut());
            o
        }
        Instr::Linc { d, t } => {
            let mut o: Vec<&mut u16> = vec![d];
            o.extend(t.iter_mut().map(|q| &mut q.0));
            o
        }
        Instr::LdCol { d, .. } | Instr::LdCols { d, .. } | Instr::LdPub { d, .. } | Instr::LdCh { d, .. } | Instr::LdChs { d, .. } => vec![d],
        Instr::LdK { d, .. } | Instr::RowSel { d, .. } | Instr::SelProd { d, .. } => vec![d],
        Instr::Emit { a } | Instr::EmitSum { a } => vec![a],
        Instr::SelSum { d, hi, lo, .. } => vec![d, hi, lo],
        Instr::Dots { d, t, .. } => {
            let mut o: Vec<&mut u16> = vec![d];
            o.extend(t.iter_mut().map(|q| &mut q.src));
            o
        }
        Instr::Lanes { d, t } => {
            let mut o: Vec<&mut u16> = vec![d];
            o.extend(t.iter_mut().map(|q| &mut q.r));
            o
        }
        Instr::Pos2 { d, z, s, x, u, blk, loc, .. } => vec![d, z, s, x, u, blk, loc],
        Instr::LogUp { d, z, hi, lo, act, lch, .. } => {
            let mut o: Vec<&mut u16> = vec![d, z, hi, lo, act];
            for q in lch.iter_mut() {
                o.push(&mut q.0);
                o.push(&mut q.1);
                o.push(&mut q.2);
            }
            o
        }
    }
}

/// One random mutation of the program, row sets or table of `d`.
pub fn mutate(r: &mut MRng, d: &mut Desc) {
    let len = d.program.len();
    let nr = d.n_regs as usize;
    let n = d.log_rows as u16;
    let reg = |r: &mut MRng, old: u16| -> u16 {
        match r.below(5) {
            0 => 0,
            1 => 1,
            2 => old.wrapping_add(1).min(nr as u16 - 1),
            3 => old.saturating_sub(1),
            _ => r.below(nr) as u16,
        }
    };
    match r.below(12) {
        0 | 1 | 2 => {
            let i = r.below(len);
            let mut f = reg_fields(&mut d.program[i]);
            if !f.is_empty() {
                let k = r.below(f.len());
                let v = reg(r, *f[k]);
                *f[k] = v;
            }
        }
        3 => {
            let i = r.below(len);
            if let Instr::LdCh { i: c, .. } | Instr::LdChs { i: c, .. } = &mut d.program[i] {
                *c = [0, 1, 2, 3, 4, n + 5, n + 6, r.below(n as usize + 7) as u16][r.below(8)];
            }
        }
        4 => {
            let i = r.below(len);
            d.program.remove(i);
        }
        5 => {
            if len >= 2 {
                let i = r.below(len - 1);
                d.program.swap(i, i + 1);
            }
        }
        6 => {
            let i = r.below(len);
            let x = d.program[i].clone();
            let j = r.below(len + 1);
            d.program.insert(j, x);
        }
        7 => {
            let j = r.below(len + 1);
            let x = Instr::Add { d: reg(r, 2).max(2), a: reg(r, 0), b: reg(r, 1) };
            d.program.insert(j, x);
        }
        8 => {
            let i = r.below(len);
            match &mut d.program[i] {
                Instr::LdCol { col, .. } | Instr::LdCols { col, .. } => *col = r.below(d.n_base as usize + d.n_c2 as usize + 1) as u16,
                Instr::SelProd { first, len, .. } => {
                    if r.below(2) == 0 {
                        *first = first.wrapping_add(1) % (n as u8)
                    } else {
                        *len = (*len % 10) + 1
                    }
                }
                _ => {}
            }
        }
        9 => {
            let j = r.below(len + 1);
            let a = r.below(nr) as u16;
            d.program.insert(j, Instr::Emit { a });
        }
        10 => {
            if let Some(rs) = d.rowsets.get_mut(0) {
                let g = &mut rs.groups[0];
                if g.lo.len() > 1 {
                    let k = r.below(g.lo.len());
                    g.lo.remove(k);
                }
            }
            if let Some(t) = d.tables.get_mut(0) {
                if r.below(2) == 0 {
                    let k = r.below(t.entries.len());
                    t.entries[k].lo = (t.entries[k].lo + 1) % (1 << t.nl);
                }
            }
        }
        _ => {
            // A chain of SQR ahead of an EMITSUM or EMIT of a random register.
            let mut x = r.below(nr) as u16;
            let k = 6 + r.below(4);
            let mut at = r.below(len + 1);
            let base = d.n_regs;
            for t in 0..k {
                d.program.insert(at, Instr::Sqr { d: base + t as u16, a: x });
                x = base + t as u16;
                at += 1;
            }
            d.n_regs = base + k as u16;
            let e = if r.below(2) == 0 { Instr::EmitSum { a: x } } else { Instr::Emit { a: x } };
            d.program.insert(at, e);
        }
    }
}

/// Lean `s12`: transcript domain separation (`StarkGen/Bytecode/Checks.lean`).
pub fn s12(d: &Desc) -> bool {
    let seed = &d.protocol.seed_domain;
    let open = &d.protocol.opening_domain;
    if seed.is_empty() || seed.len() > 160 || open.len() < 5 || open.len() > 255 {
        return false;
    }
    let pub_bytes: usize = d.pub_types.iter().map(|&t| if t == 2 { 20 } else { 4 }).sum();
    let b_sz = seed.len() + 69 + pub_bytes;
    let u_sz = seed.len() + 37 + pub_bytes;
    let o_sz = open.len() + 33;
    let c = (d.n_base + d.n_c2 + d.n_c1) as usize;
    let frames = [
        39,
        71,
        59,
        39 + 20 * d.protocol.sumcheck_degree as usize,
        39 + 20 * (d.openings.len() + 1) * c,
        38 + 20 * d.protocol.ood_points as usize * c,
        78,
        278,
        310,
        38 + 40 * (1usize << (d.log_rows - 4)),
        38,
        118,
    ];
    let reserved = [
        (66, [0x52u8, 2]),
        (34 + 16 * d.n_base as usize + 80 * d.n_c1 as usize, [0x10, 0x71]),
        (34 + 80 * d.n_c2 as usize, [0x10, 0xf1]),
        (194, [0x10, 0x72]),
    ];
    let tb = [seed[0], if seed.len() >= 2 { seed[1] } else { 1 }];
    let tu = [seed[0], if seed.len() >= 2 { seed[1] } else { 0 }];
    let to = [open[0], open[1]];
    let sep = |n: usize, t: [u8; 2]| {
        n > 37 && !frames.contains(&n) && reserved.iter().all(|&(rn, rt)| n != rn || t != rt)
    };
    (b_sz != o_sz || tb != to)
        && (u_sz != o_sz || tu != to)
        && sep(b_sz, tb)
        && sep(u_sz, tu)
        && sep(o_sz, to)
}

#[derive(Default, Debug)]
pub struct Stats {
    pub tried: usize,
    /// Mutants that satisfy `validOk`, S1 to S7 and rule 14.
    pub domain: usize,
    pub accepted: usize,
    pub rej: [usize; 4],
    pub rej_s12: usize,
}

/// For each mutant in the domain of the old registration checks, `register`
/// accepts exactly when the transcribed `s8 && s9 && s10 && s11 && s12` hold, and
/// each rejection error names a predicate that fails.
pub fn differential(bases: &[Desc], iters: usize, seed: u64) -> Stats {
    use solmath_stark_air::{config_ok128, register, register::scope, validate, view, Error};
    let mut r = MRng(seed);
    let mut st = Stats::default();
    for it in 0..iters {
        let mut d = bases[it % bases.len()].clone();
        let k = 1 + r.below(3);
        for _ in 0..k {
            mutate(&mut r, &mut d);
        }
        if d.program.is_empty() {
            continue;
        }
        d.fill_counts();
        st.tried += 1;
        let mut bytes = encode(&d);
        if validate(&bytes) == Err(Error::Degree) {
            d.protocol.sumcheck_degree = 255;
            bytes = encode(&d);
        }
        match validate(&bytes) {
            Ok(_) | Err(Error::DegreeSaturated) | Err(Error::ScopeDomains) => {}
            _ => continue,
        }
        let air = view(&bytes).unwrap();
        if scope(&air).is_err() || !config_ok128(&air) {
            continue;
        }
        st.domain += 1;
        let dd = decode(&bytes).unwrap();
        let (a8, a9, a10, a11, a12) = (s8(&dd), s9(&dd), s10(&dd), s11(&dd), s12(&dd));
        let lean = a8 && a9 && a10 && a11 && a12;
        let rust = register(&bytes);
        assert_eq!(rust.is_ok(), lean, "mutant {it}: register {rust:?}, s8 {a8} s9 {a9} s10 {a10} s11 {a11} s12 {a12}\n{:?}", dd.program);
        match rust {
            Ok(_) => st.accepted += 1,
            Err(Error::ScopeLanes) => {
                assert!(!a8, "mutant {it}");
                st.rej[0] += 1
            }
            Err(Error::ScopeSums) | Err(Error::ScopeHelperAlias) => {
                assert!(!a9, "mutant {it}");
                st.rej[1] += 1
            }
            Err(Error::ScopeSelectors) => {
                assert!(!a10, "mutant {it}");
                st.rej[2] += 1
            }
            Err(Error::DegreeSaturated) => {
                assert!(!a11, "mutant {it}");
                st.rej[3] += 1
            }
            Err(Error::ScopeDomains) => {
                assert!(!a12, "mutant {it}");
                st.rej_s12 += 1
            }
            Err(e) => panic!("mutant {it}: unexpected {e:?}"),
        }
    }
    st
}
