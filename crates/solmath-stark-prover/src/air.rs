//! Proving from an AIR description (`crates/solmath-stark-air/AIR-FORMAT.md`).
//!
//! * [`AirEvaluator`] is the constraint evaluator of a registered description: it calls the
//!   verifier-side interpreter `solmath_stark_air::evaluate` on the same bytes, so the summand
//!   of the prover's sumcheck and the verifier's terminal check are one function.
//! * [`RowMachine`] runs the program on one Boolean row with the trace values of that row.
//!   It reports the constraint values and sum terms of the row (to locate a failing row),
//!   and in helper mode it solves every `LOGUP` instruction for the value of its helper
//!   column `h_j` on that row. The `POS2` and `LOGUP` macro-instructions are evaluated by
//!   the interpreter's own `poseidon::pos2` and `logup::logup`.
//! * [`build_helpers`] produces the extension columns that `LOGUP` needs from the base trace
//!   and the challenges drawn before the C2 root.

use crate::poly::lift;
use crate::sumcheck::FlatEvaluator;
use crate::F;
use solmath_stark::{Config, ConstraintEvaluator, EvalError};
use solmath_stark_air::air::table_view;
use solmath_stark_air::builder::{Desc, DotTerm, Instr, LaneTerm, RowSet};
use solmath_stark_air::format::MAX_TABLES;
use solmath_stark_air::logup::logup;
use solmath_stark_air::poseidon::{pos2, Pos2In, PoseidonParams};
use solmath_stark_air::{Air, Outputs};
use solmath_fields::quintic::pack_base4;

const NO_SRC: usize = usize::MAX;

/// Concatenation of the public-input pieces (AIR-FORMAT.md section 2: one buffer).
pub fn concat(public: &[&[u8]]) -> Vec<u8> {
    let mut out = Vec::new();
    for p in public {
        out.extend_from_slice(p);
    }
    out
}

/// The constraint evaluator of a description, for the prover and the verifier alike.
#[derive(Clone, Copy)]
pub struct AirEvaluator<'a> {
    pub air: Air<'a>,
}

impl<'a> FlatEvaluator for AirEvaluator<'a> {
    fn evaluate_flat(
        &self,
        public: &[u8],
        claims: &[F],
        point: &[F],
        challenges: &[F],
    ) -> Result<F, EvalError> {
        match solmath_stark_air::evaluate(&self.air, public, claims, point, challenges) {
            Ok(v) => Ok(v),
            Err(_) => Err(EvalError),
        }
    }
}

impl<'a> ConstraintEvaluator for AirEvaluator<'a> {
    fn evaluate(
        &self,
        _cfg: &Config,
        public: &[&[u8]],
        claims: &[F],
        point: &[F],
        challenges: &[F],
    ) -> Result<F, EvalError> {
        let buf;
        let pubs: &[u8] = if public.len() == 1 {
            public[0]
        } else {
            buf = concat(public);
            &buf
        };
        solmath_stark_air::evaluate(&self.air, pubs, claims, point, challenges).map_err(|_| EvalError)
    }
}

fn push_cols_at_row(cols: &[Vec<F>], rr: usize, out: &mut Vec<F>) {
    let mut c = 0usize;
    while c < cols.len() {
        out.push(cols[c][rr]);
        c += 1;
    }
}

/// Values of every column at the openings of Boolean row `r`, opening-major.
pub fn row_claims(desc: &Desc, cols: &[Vec<F>], r: usize) -> Vec<F> {
    let rows = 1usize << desc.log_rows;
    let mut out = Vec::with_capacity(desc.openings.len() * cols.len());
    let mut oi = 0usize;
    while oi < desc.openings.len() {
        let o = &desc.openings[oi];
        let rr = match o.kind {
            0 => r,
            1 => (r + 1) % rows,
            _ => r ^ o.param as usize,
        };
        push_cols_at_row(cols, rr, &mut out);
        oi += 1;
    }
    out
}

/// The Boolean point of row `r` (`x[0]` the most significant bit).
pub fn bits_point(r: usize, n: usize) -> Vec<F> {
    let mut out = Vec::with_capacity(n);
    let mut j = 0usize;
    while j < n {
        let v = if (r >> (n - 1 - j)) & 1 == 1 { F::ONE } else { F::ZERO };
        out.push(v);
        j += 1;
    }
    out
}

fn rd_u32(b: &[u8], at: usize) -> u32 {
    u32::from_le_bytes([b[at], b[at + 1], b[at + 2], b[at + 3]])
}

const PUB_REF: u32 = 0x8000_0000;

fn build_pub_offsets(pub_types: &[u8]) -> Vec<usize> {
    let mut pub_at = Vec::with_capacity(pub_types.len());
    let mut at = 0usize;
    let mut i = 0usize;
    while i < pub_types.len() {
        pub_at.push(at);
        at += if pub_types[i] == 2 { 20 } else { 4 };
        i += 1;
    }
    pub_at
}

fn pub_raw_of(publics: &[u8], pub_at: &[usize], p: usize) -> u32 {
    rd_u32(publics, pub_at[p])
}

fn pub_f_of(pub_types: &[u8], publics: &[u8], pub_at: &[usize], p: usize) -> F {
    let at = pub_at[p];
    if pub_types[p] == 2 {
        F([
            rd_u32(publics, at),
            rd_u32(publics, at + 4),
            rd_u32(publics, at + 8),
            rd_u32(publics, at + 12),
            rd_u32(publics, at + 16),
        ])
    } else {
        lift(rd_u32(publics, at))
    }
}

fn scalar_of(publics: &[u8], pub_at: &[usize], sr: u32) -> u32 {
    if sr < PUB_REF {
        sr
    } else {
        pub_raw_of(publics, pub_at, (sr - PUB_REF) as usize)
    }
}

fn block_scalar_of(consts: &[u32], publics: &[u8], pub_at: &[usize], br: u32, i: usize) -> u32 {
    if br < PUB_REF {
        consts[br as usize + i]
    } else {
        pub_raw_of(publics, pub_at, (br - PUB_REF) as usize + i)
    }
}

fn gate_open_of(publics: &[u8], pub_at: &[usize], gate: u8, gp: u16) -> bool {
    match gate {
        0 => true,
        1 => pub_raw_of(publics, pub_at, gp as usize) == 1,
        _ => pub_raw_of(publics, pub_at, gp as usize) != 1,
    }
}

fn exec_sum(regs: &[F], r: &[u16]) -> F {
    let mut acc = F::ZERO;
    let mut i = 0usize;
    while i < r.len() {
        acc = acc.add(regs[r[i] as usize]);
        i += 1;
    }
    acc
}

fn exec_lanes(regs: &[F], t: &[LaneTerm], publics: &[u8], pub_at: &[usize]) -> F {
    let mut acc = F::ZERO;
    let mut i = 0usize;
    while i < t.len() {
        let term = &t[i];
        if gate_open_of(publics, pub_at, term.gate, term.gate_pub) {
            acc = acc.add(regs[term.r as usize].mul(lift(scalar_of(publics, pub_at, term.sr))));
        }
        i += 1;
    }
    acc
}

fn exec_linc(regs: &[F], t: &[(u16, u32)], publics: &[u8], pub_at: &[usize]) -> F {
    let mut acc = F::ZERO;
    let mut i = 0usize;
    while i < t.len() {
        let (r, sr) = t[i];
        acc = acc.add(regs[r as usize].mul(lift(scalar_of(publics, pub_at, sr))));
        i += 1;
    }
    acc
}

fn exec_ldcols(
    regs: &mut [F],
    src: &mut [usize],
    claims: &[F],
    d: usize,
    col: usize,
    m: usize,
    open: usize,
    ncols: usize,
) {
    let mut i = 0usize;
    while i < m {
        regs[d + i] = claims[open * ncols + col + i];
        src[d + i] = if open == 0 { col + i } else { NO_SRC };
        i += 1;
    }
}

fn exec_ldchs(regs: &mut [F], src: &mut [usize], ch: &[F], d: usize, i0: usize, m: usize) {
    let mut t = 0usize;
    while t < m {
        regs[d + t] = ch[i0 + t];
        src[d + t] = NO_SRC;
        t += 1;
    }
}

fn selprod_term(point: &[F], first: usize, len: usize, i: usize) -> F {
    let mut acc = F::ONE;
    let mut j = 0usize;
    while j < len {
        let x = point[first + j];
        let factor = if (i >> (len - 1 - j)) & 1 == 1 {
            x
        } else {
            F::ONE.sub(x)
        };
        acc = acc.mul(factor);
        j += 1;
    }
    acc
}

fn exec_selprod(
    regs: &mut [F],
    src: &mut [usize],
    point: &[F],
    d: usize,
    first: usize,
    len: usize,
) {
    let count = 1usize << len;
    let mut i = 0usize;
    while i < count {
        regs[d + i] = selprod_term(point, first, len, i);
        src[d + i] = NO_SRC;
        i += 1;
    }
}

fn exec_rowsel(point: &[F], n: usize, row: u32) -> F {
    let mut acc = F::ONE;
    let mut j = 0usize;
    while j < n {
        let x = point[j];
        let factor = if (row >> (n - 1 - j)) & 1 == 1 {
            x
        } else {
            F::ONE.sub(x)
        };
        acc = acc.mul(factor);
        j += 1;
    }
    acc
}

fn sum_u16_indexed_regs(regs: &[F], base: usize, idxs: &[u16]) -> F {
    let mut acc = F::ZERO;
    let mut i = 0usize;
    while i < idxs.len() {
        acc = acc.add(regs[base + idxs[i] as usize]);
        i += 1;
    }
    acc
}

fn sum_u8_indexed_regs(regs: &[F], base: usize, idxs: &[u8]) -> F {
    let mut acc = F::ZERO;
    let mut i = 0usize;
    while i < idxs.len() {
        acc = acc.add(regs[base + idxs[i] as usize]);
        i += 1;
    }
    acc
}

fn exec_selsum(regs: &[F], rs: &RowSet, hi: usize, lo: usize) -> F {
    let mut acc = F::ZERO;
    let mut gi = 0usize;
    while gi < rs.groups.len() {
        let g = &rs.groups[gi];
        let hs = sum_u16_indexed_regs(regs, hi, &g.hi);
        let ls = sum_u8_indexed_regs(regs, lo, &g.lo);
        acc = acc.add(hs.mul(ls));
        gi += 1;
    }
    acc
}

fn accum_dot_term(
    acc: &mut [F],
    x: F,
    k: usize,
    consts: &[u32],
    publics: &[u8],
    pub_at: &[usize],
    br: u32,
) {
    let mut i = 0usize;
    while i < k {
        acc[i] = acc[i].add(x.mul(lift(block_scalar_of(consts, publics, pub_at, br, i))));
        i += 1;
    }
    acc[k] = acc[k].add(x);
}

fn write_regs_clear_src(regs: &mut [F], src: &mut [usize], d: usize, vals: &[F], count: usize) {
    let mut i = 0usize;
    while i < count {
        regs[d + i] = vals[i];
        src[d + i] = NO_SRC;
        i += 1;
    }
}

fn exec_dots(
    regs: &mut [F],
    src: &mut [usize],
    t: &[DotTerm],
    d: usize,
    k: usize,
    flags: u8,
    consts: &[u32],
    publics: &[u8],
    pub_at: &[usize],
) {
    let mut acc = vec![F::ZERO; k + 1];
    let mut ti = 0usize;
    while ti < t.len() {
        let term = &t[ti];
        if gate_open_of(publics, pub_at, term.gate, term.gate_pub) {
            let x = regs[term.src as usize];
            accum_dot_term(&mut acc, x, k, consts, publics, pub_at, term.br);
        }
        ti += 1;
    }
    let m = if flags == 1 { k + 1 } else { k };
    write_regs_clear_src(regs, src, d, &acc, m);
}

fn copy_f_24(regs: &[F], start: usize) -> [F; 24] {
    let mut out = [F::ZERO; 24];
    let mut i = 0usize;
    while i < 24 {
        out[i] = regs[start + i];
        i += 1;
    }
    out
}

fn copy_f_16(regs: &[F], start: usize) -> [F; 16] {
    let mut out = [F::ZERO; 16];
    let mut i = 0usize;
    while i < 16 {
        out[i] = regs[start + i];
        i += 1;
    }
    out
}

fn copy_f_3(regs: &[F], start: usize) -> [F; 3] {
    [regs[start], regs[start + 1], regs[start + 2]]
}

fn exec_pos2(
    regs: &mut [F],
    src: &mut [usize],
    air_bytes: &[u8],
    poseidon_at: usize,
    d: usize,
    z: usize,
    s: usize,
    x: usize,
    u: usize,
    blk: usize,
    loc: usize,
    rate: usize,
) {
    let inp = Pos2In {
        z: copy_f_24(regs, z),
        s: copy_f_24(regs, s),
        x: copy_f_24(regs, x),
        u: copy_f_3(regs, u),
        blk: regs[blk],
        loc: copy_f_16(regs, loc),
    };
    let pp = PoseidonParams { b: air_bytes, at: poseidon_at };
    let r = pos2(&inp, rate, &pp);
    write_regs_clear_src(regs, src, d, &r, 7);
}

fn copy_reg_vec(regs: &[F], start: usize, len: usize) -> Vec<F> {
    let mut out = Vec::with_capacity(len);
    let mut i = 0usize;
    while i < len {
        out.push(regs[start + i]);
        i += 1;
    }
    out
}

fn build_lch_const(regs: &[F], lch: &[(u16, u16, u16)], hval: F) -> Vec<[F; 3]> {
    let mut out = Vec::with_capacity(lch.len());
    let mut j = 0usize;
    while j < lch.len() {
        let (l, c, _) = lch[j];
        out.push([regs[l as usize], regs[c as usize], hval]);
        j += 1;
    }
    out
}

fn build_lch_regs(regs: &[F], lch: &[(u16, u16, u16)]) -> Vec<[F; 3]> {
    let mut out = Vec::with_capacity(lch.len());
    let mut j = 0usize;
    while j < lch.len() {
        let (l, c, h) = lch[j];
        out.push([regs[l as usize], regs[c as usize], regs[h as usize]]);
        j += 1;
    }
    out
}

fn solve_logup_helpers(
    regs: &mut [F],
    src: &[usize],
    lch: &[(u16, u16, u16)],
    o0: &[F],
    o1: &[F],
    a: F,
    fail_on_pole: bool,
    hvals: &mut HelperValues,
) -> Result<(), crate::ProveError> {
    let mut pole = false;
    let mut j = 0usize;
    while j < lch.len() && !pole {
        let slope = o1[j].sub(o0[j]);
        let h = match slope.try_inv() {
            Some(inv) => F::ZERO.sub(o0[j]).mul(inv),
            None => {
                if fail_on_pole && a != F::ZERO {
                    pole = true;
                }
                F::ZERO
            }
        };
        if !pole {
            let hr = lch[j].2 as usize;
            regs[hr] = h;
            let col = src[hr];
            if col != NO_SRC {
                hvals.push((col, h));
            }
        }
        j += 1;
    }
    if pole {
        Err(crate::ProveError::Rejected)
    } else {
        Ok(())
    }
}

fn exec_logup(
    regs: &mut [F],
    src: &mut [usize],
    air_bytes: &[u8],
    table_at: &[usize; MAX_TABLES as usize],
    publics: &[u8],
    n: usize,
    d: usize,
    tbl: usize,
    z: usize,
    hi: usize,
    lo: usize,
    act: usize,
    lch: &[(u16, u16, u16)],
    collect_helpers: bool,
    hvals: &mut HelperValues,
    fail_on_pole: bool,
) -> Result<(), crate::ProveError> {
    let t = table_view(air_bytes, table_at[tbl]).expect("validated table");
    let nl = t.nl as usize;
    let zv = copy_reg_vec(regs, z, t.n_lanes as usize);
    let hv = copy_reg_vec(regs, hi, 1usize << (n - nl));
    let lv = copy_reg_vec(regs, lo, 1usize << nl);
    let a = regs[act];
    let k = lch.len();
    if collect_helpers {
        let l0 = build_lch_const(regs, lch, F::ZERO);
        let l1 = build_lch_const(regs, lch, F::ONE);
        let mut o0 = vec![F::ZERO; k];
        let mut o1 = vec![F::ZERO; k];
        logup(air_bytes, &t, &zv, &hv, &lv, a, &l0, publics, &mut o0);
        logup(air_bytes, &t, &zv, &hv, &lv, a, &l1, publics, &mut o1);
        solve_logup_helpers(regs, src, lch, &o0, &o1, a, fail_on_pole, hvals)?;
    }
    let l3 = build_lch_regs(regs, lch);
    let mut o = vec![F::ZERO; k];
    logup(air_bytes, &t, &zv, &hv, &lv, a, &l3, publics, &mut o);
    write_regs_clear_src(regs, src, d, &o, k);
    Ok(())
}

fn exec_instr_step(
    ins: &Instr,
    pub_types: &[u8],
    consts: &[u32],
    rowsets: &[RowSet],
    air_bytes: &[u8],
    poseidon_at: usize,
    table_at: &[usize; MAX_TABLES as usize],
    publics: &[u8],
    pub_at: &[usize],
    n: usize,
    ncols: usize,
    claims: &[F],
    point: &[F],
    ch: &[F],
    regs: &mut [F],
    src: &mut [usize],
    out: &mut Outputs,
    collect_helpers: bool,
    hvals: &mut HelperValues,
    fail_on_pole: bool,
) -> Result<(), crate::ProveError> {
    match ins {
        Instr::Add { d, a, b } => {
            regs[*d as usize] = regs[*a as usize].add(regs[*b as usize]);
            src[*d as usize] = NO_SRC;
        }
        Instr::Sub { d, a, b } => {
            regs[*d as usize] = regs[*a as usize].sub(regs[*b as usize]);
            src[*d as usize] = NO_SRC;
        }
        Instr::Mul { d, a, b } => {
            regs[*d as usize] = regs[*a as usize].mul(regs[*b as usize]);
            src[*d as usize] = NO_SRC;
        }
        Instr::Sqr { d, a } => {
            regs[*d as usize] = regs[*a as usize].square();
            src[*d as usize] = NO_SRC;
        }
        Instr::MulC { d, a, k } => {
            regs[*d as usize] = regs[*a as usize].mul(lift(*k));
            src[*d as usize] = NO_SRC;
        }
        Instr::AddC { d, a, k } => {
            regs[*d as usize] = regs[*a as usize].add(lift(*k));
            src[*d as usize] = NO_SRC;
        }
        Instr::Fma { d, a, b, c } => {
            regs[*d as usize] = regs[*a as usize].mul(regs[*b as usize]).add(regs[*c as usize]);
            src[*d as usize] = NO_SRC;
        }
        Instr::SqSub { d, a } => {
            let x = regs[*a as usize];
            regs[*d as usize] = x.square().sub(x);
            src[*d as usize] = NO_SRC;
        }
        Instr::Pack4 { d, v } => {
            let vv = [
                regs[v[0] as usize],
                regs[v[1] as usize],
                regs[v[2] as usize],
                regs[v[3] as usize],
            ];
            regs[*d as usize] = pack_base4(&vv);
            src[*d as usize] = NO_SRC;
        }
        Instr::Pma { d, acc, s, v } => {
            let vv = [
                regs[v[0] as usize],
                regs[v[1] as usize],
                regs[v[2] as usize],
                regs[v[3] as usize],
            ];
            regs[*d as usize] = regs[*acc as usize].add(regs[*s as usize].mul(pack_base4(&vv)));
            src[*d as usize] = NO_SRC;
        }
        Instr::Sum { d, r } => {
            regs[*d as usize] = exec_sum(regs, r);
            src[*d as usize] = NO_SRC;
        }
        Instr::Lanes { d, t } => {
            regs[*d as usize] = exec_lanes(regs, t, publics, pub_at);
            src[*d as usize] = NO_SRC;
        }
        Instr::Linc { d, t } => {
            regs[*d as usize] = exec_linc(regs, t, publics, pub_at);
            src[*d as usize] = NO_SRC;
        }
        Instr::LdCol { d, col, open } => {
            regs[*d as usize] = claims[*open as usize * ncols + *col as usize];
            src[*d as usize] = if *open == 0 { *col as usize } else { NO_SRC };
        }
        Instr::LdCols { d, col, m, open } => {
            exec_ldcols(regs, src, claims, *d as usize, *col as usize, *m as usize, *open as usize, ncols);
        }
        Instr::LdPub { d, p } => {
            regs[*d as usize] = pub_f_of(pub_types, publics, pub_at, *p as usize);
            src[*d as usize] = NO_SRC;
        }
        Instr::LdCh { d, i } => {
            regs[*d as usize] = ch[*i as usize];
            src[*d as usize] = NO_SRC;
        }
        Instr::LdChs { d, i, m } => {
            exec_ldchs(regs, src, ch, *d as usize, *i as usize, *m as usize);
        }
        Instr::LdK { d, k } => {
            regs[*d as usize] = lift(*k);
            src[*d as usize] = NO_SRC;
        }
        Instr::MulP { d, a, p } => {
            regs[*d as usize] = regs[*a as usize].mul(lift(pub_raw_of(publics, pub_at, *p as usize)));
            src[*d as usize] = NO_SRC;
        }
        Instr::Sel { d, p, a, b } => {
            regs[*d as usize] = if pub_raw_of(publics, pub_at, *p as usize) == 1 {
                regs[*a as usize]
            } else {
                regs[*b as usize]
            };
            src[*d as usize] = NO_SRC;
        }
        Instr::Emit { a } => out.constraints.push(regs[*a as usize]),
        Instr::EmitSum { a } => out.sums.push(regs[*a as usize]),
        Instr::SelProd { d, first, len } => {
            exec_selprod(regs, src, point, *d as usize, *first as usize, *len as usize);
        }
        Instr::RowSel { d, row } => {
            regs[*d as usize] = exec_rowsel(point, n, *row);
            src[*d as usize] = NO_SRC;
        }
        Instr::SelSum { d, set, hi, lo } => {
            regs[*d as usize] = exec_selsum(regs, &rowsets[*set as usize], *hi as usize, *lo as usize);
            src[*d as usize] = NO_SRC;
        }
        Instr::Dots { d, k, flags, t } => {
            exec_dots(regs, src, t, *d as usize, *k as usize, *flags, consts, publics, pub_at);
        }
        Instr::Pos2 { d, z, s, x, u, blk, loc, rate } => {
            exec_pos2(
                regs,
                src,
                air_bytes,
                poseidon_at,
                *d as usize,
                *z as usize,
                *s as usize,
                *x as usize,
                *u as usize,
                *blk as usize,
                *loc as usize,
                *rate as usize,
            );
        }
        Instr::LogUp { d, tbl, z, hi, lo, act, lch } => {
            exec_logup(
                regs,
                src,
                air_bytes,
                table_at,
                publics,
                n,
                *d as usize,
                *tbl as usize,
                *z as usize,
                *hi as usize,
                *lo as usize,
                *act as usize,
                lch,
                collect_helpers,
                hvals,
                fail_on_pole,
            )?;
        }
    }
    Ok(())
}

fn run_program_raw(
    program: &[Instr],
    pub_types: &[u8],
    consts: &[u32],
    rowsets: &[RowSet],
    air_bytes: &[u8],
    poseidon_at: usize,
    table_at: &[usize; MAX_TABLES as usize],
    publics: &[u8],
    pub_at: &[usize],
    n: usize,
    ncols: usize,
    n_regs: usize,
    claims: &[F],
    point: &[F],
    ch: &[F],
    collect_helpers: bool,
    hvals: &mut HelperValues,
    fail_on_pole: bool,
) -> Result<Outputs, crate::ProveError> {
    let mut regs = vec![F::ZERO; n_regs];
    regs[1] = F::ONE;
    let mut src: Vec<usize> = vec![NO_SRC; n_regs];
    let mut out = Outputs { constraints: Vec::new(), sums: Vec::new() };
    let mut err: Option<crate::ProveError> = None;
    let mut pc = 0usize;
    while pc < program.len() && err.is_none() {
        if let Err(e) = exec_instr_step(
            &program[pc],
            pub_types,
            consts,
            rowsets,
            air_bytes,
            poseidon_at,
            table_at,
            publics,
            pub_at,
            n,
            ncols,
            claims,
            point,
            ch,
            &mut regs,
            &mut src,
            &mut out,
            collect_helpers,
            hvals,
            fail_on_pole,
        ) {
            err = Some(e);
        }
        pc += 1;
    }
    match err {
        Some(e) => Err(e),
        None => Ok(out),
    }
}

/// Program execution on one Boolean row.
pub struct RowMachine<'a> {
    pub desc: &'a Desc,
    pub air: Air<'a>,
    pub publics: &'a [u8],
    /// Offsets of the public inputs in the buffer.
    pub_at: Vec<usize>,
}

/// Helper-column values found on one row: `(column, value)`.
pub type HelperValues = Vec<(usize, F)>;

impl<'a> RowMachine<'a> {
    pub fn new(desc: &'a Desc, air: Air<'a>, publics: &'a [u8]) -> RowMachine<'a> {
        let pub_at = build_pub_offsets(&desc.pub_types);
        RowMachine { desc, air, publics, pub_at }
    }

    /// Runs the program. With `helpers`, each `LOGUP` is solved for its `h_j` (the value
    /// that makes its output vanish), the solution is written into the `h_j` register and
    /// reported for the column the register was loaded from.
    pub fn run(&self, claims: &[F], point: &[F], ch: &[F], helpers: Option<&mut HelperValues>) -> Outputs {
        self.run_inner(claims, point, ch, helpers, false).expect("unchecked run cannot fail")
    }

    /// Like [`RowMachine::run`], returning `Err(ProveError::Rejected)` if an active `LOGUP`
    /// row hits a pole (`act != 0` and vanishing helper slope `pd * cd == 0`).
    pub fn run_checked(
        &self,
        claims: &[F],
        point: &[F],
        ch: &[F],
        helpers: Option<&mut HelperValues>,
    ) -> Result<Outputs, crate::ProveError> {
        self.run_inner(claims, point, ch, helpers, true)
    }

    fn run_inner(
        &self,
        claims: &[F],
        point: &[F],
        ch: &[F],
        helpers: Option<&mut HelperValues>,
        fail_on_pole: bool,
    ) -> Result<Outputs, crate::ProveError> {
        let desc = self.desc;
        let n = desc.log_rows as usize;
        let ncols = (desc.n_base + desc.n_c2 + desc.n_c1) as usize;
        let table_at = self.air.table_at;
        match helpers {
            Some(hvals) => run_program_raw(
                &desc.program,
                &desc.pub_types,
                &desc.consts,
                &desc.rowsets,
                self.air.bytes,
                self.air.poseidon_at,
                &table_at,
                self.publics,
                &self.pub_at,
                n,
                ncols,
                desc.n_regs as usize,
                claims,
                point,
                ch,
                true,
                hvals,
                fail_on_pole,
            ),
            None => {
                let mut dummy = HelperValues::new();
                run_program_raw(
                    &desc.program,
                    &desc.pub_types,
                    &desc.consts,
                    &desc.rowsets,
                    self.air.bytes,
                    self.air.poseidon_at,
                    &table_at,
                    self.publics,
                    &self.pub_at,
                    n,
                    ncols,
                    desc.n_regs as usize,
                    claims,
                    point,
                    ch,
                    false,
                    &mut dummy,
                    fail_on_pole,
                )
            }
        }
    }
}

fn vec_contains_usize(v: &[usize], x: usize) -> bool {
    let mut found = false;
    let mut i = 0usize;
    while i < v.len() && !found {
        if v[i] == x {
            found = true;
        }
        i += 1;
    }
    found
}

fn record_ldcols_src(src: &mut [usize], d: usize, col: usize, m: usize, open: u8) {
    let mut i = 0usize;
    while i < m {
        src[d + i] = if open == 0 { col + i } else { NO_SRC };
        i += 1;
    }
}

fn record_logup_helpers(src: &[usize], lch: &[(u16, u16, u16)], out: &mut Vec<usize>) {
    let mut j = 0usize;
    while j < lch.len() {
        let c = src[lch[j].2 as usize];
        if c != NO_SRC && !vec_contains_usize(out, c) {
            out.push(c);
        }
        j += 1;
    }
}

/// Columns of the `h_j` registers of every `LOGUP` (the helper columns), in program order.
pub fn helper_columns(desc: &Desc) -> Vec<usize> {
    let mut src: Vec<usize> = vec![NO_SRC; desc.n_regs as usize];
    let mut out = Vec::new();
    let mut pc = 0usize;
    while pc < desc.program.len() {
        match &desc.program[pc] {
            Instr::LdCol { d, col, open } => {
                src[*d as usize] = if *open == 0 { *col as usize } else { NO_SRC };
            }
            Instr::LdCols { d, col, m, open } => {
                record_ldcols_src(&mut src, *d as usize, *col as usize, *m as usize, *open);
            }
            Instr::LogUp { lch, .. } => {
                record_logup_helpers(&src, lch, &mut out);
            }
            _ => {}
        }
        pc += 1;
    }
    out
}

fn fill_bool_range(dst: &mut [bool], a: usize, b: usize, val: bool) {
    let mut r = a;
    while r < b {
        dst[r] = val;
        r += 1;
    }
}

fn build_active_mask(ivs: &[(u32, u32)], rows: usize) -> Vec<bool> {
    let mut active = vec![false; rows];
    let mut i = 0usize;
    while i < ivs.len() {
        let (a, b) = ivs[i];
        fill_bool_range(&mut active, a as usize, b as usize, true);
        i += 1;
    }
    active
}

fn assemble_helper_cols(base: &[Vec<F>], n_c2: usize, c1_ext: &[Vec<F>], rows: usize) -> Vec<Vec<F>> {
    let mut cols = Vec::with_capacity(base.len() + n_c2 + c1_ext.len());
    let mut i = 0usize;
    while i < base.len() {
        cols.push(base[i].clone());
        i += 1;
    }
    let mut j = 0usize;
    while j < n_c2 {
        cols.push(vec![F::ZERO; rows]);
        j += 1;
    }
    let mut k = 0usize;
    while k < c1_ext.len() {
        cols.push(c1_ext[k].clone());
        k += 1;
    }
    cols
}

fn alloc_zero_cols(n_c2: usize, rows: usize) -> Vec<Vec<F>> {
    let mut out = Vec::with_capacity(n_c2);
    let mut i = 0usize;
    while i < n_c2 {
        out.push(vec![F::ZERO; rows]);
        i += 1;
    }
    out
}

struct HelperChunk {
    rows: Vec<HelperValues>,
    failed: bool,
}

struct TryHelperCtx<'a> {
    desc: &'a Desc,
    air_bytes: &'a [u8],
    poseidon_at: usize,
    table_at: [usize; MAX_TABLES as usize],
    publics: &'a [u8],
    pub_at: &'a [usize],
    n: usize,
    ncols: usize,
    active: &'a [bool],
    cols: &'a [Vec<F>],
    ch: &'a [F],
}

fn try_build_helpers_range_loop(
    desc: &Desc,
    air_bytes: &[u8],
    poseidon_at: usize,
    table_at: &[usize; MAX_TABLES as usize],
    publics: &[u8],
    pub_at: &[usize],
    n: usize,
    ncols: usize,
    active: &[bool],
    cols: &[Vec<F>],
    ch: &[F],
    lo: usize,
    hi: usize,
) -> HelperChunk {
    let cap = if hi > lo { hi - lo } else { 0 };
    let mut out = Vec::with_capacity(cap);
    let mut failed = false;
    let mut r = lo;
    while r < hi && !failed {
        if !active[r] {
            out.push(HelperValues::new());
        } else {
            let claims = row_claims(desc, cols, r);
            let pt = bits_point(r, n);
            let mut hv = HelperValues::new();
            match run_program_raw(
                &desc.program,
                &desc.pub_types,
                &desc.consts,
                &desc.rowsets,
                air_bytes,
                poseidon_at,
                table_at,
                publics,
                pub_at,
                n,
                ncols,
                desc.n_regs as usize,
                &claims,
                &pt,
                ch,
                true,
                &mut hv,
                true,
            ) {
                Ok(_) => out.push(hv),
                Err(_) => failed = true,
            }
        }
        r += 1;
    }
    HelperChunk { rows: out, failed }
}

fn try_build_helpers_range(ctx: &TryHelperCtx<'_>, lo: usize, hi: usize) -> HelperChunk {
    try_build_helpers_range_loop(
        ctx.desc,
        ctx.air_bytes,
        ctx.poseidon_at,
        &ctx.table_at,
        ctx.publics,
        ctx.pub_at,
        ctx.n,
        ctx.ncols,
        ctx.active,
        ctx.cols,
        ctx.ch,
        lo,
        hi,
    )
}

fn scatter_row_helpers(c2: &mut [Vec<F>], nb: usize, n_c2: usize, r: usize, hv: &HelperValues) {
    let mut i = 0usize;
    while i < hv.len() {
        let (col, v) = hv[i];
        if col >= nb && col < nb + n_c2 {
            c2[col - nb][r] = v;
        }
        i += 1;
    }
}

fn scatter_chunk_rows(
    c2: &mut [Vec<F>],
    nb: usize,
    n_c2: usize,
    r: &mut usize,
    chunk_rows: &[HelperValues],
) {
    let mut i = 0usize;
    while i < chunk_rows.len() {
        scatter_row_helpers(c2, nb, n_c2, *r, &chunk_rows[i]);
        *r += 1;
        i += 1;
    }
}

fn scatter_try_chunks(
    chunks: &[HelperChunk],
    nb: usize,
    n_c2: usize,
    rows: usize,
) -> Result<Vec<Vec<F>>, crate::ProveError> {
    let mut c2 = alloc_zero_cols(n_c2, rows);
    let mut r = 0usize;
    let mut failed = false;
    let mut ci = 0usize;
    while ci < chunks.len() && !failed {
        if chunks[ci].failed {
            failed = true;
        } else {
            scatter_chunk_rows(&mut c2, nb, n_c2, &mut r, &chunks[ci].rows);
        }
        ci += 1;
    }
    if failed {
        Err(crate::ProveError::Rejected)
    } else {
        Ok(c2)
    }
}

/// Builds the C2 columns (claim columns `base .. base + c2`), returning
/// `Err(ProveError::Rejected)` if any active row hits a LogUp pole.
pub fn try_build_helpers(
    desc: &Desc,
    air: Air<'_>,
    publics: &[u8],
    base: &[Vec<F>],
    c1_ext: &[Vec<F>],
    n_c2: usize,
    ch: &[F],
) -> Result<Vec<Vec<F>>, crate::ProveError> {
    let n = desc.log_rows as usize;
    let rows = 1usize << n;
    let ivs = air.intervals();
    let active = build_active_mask(&ivs, rows);
    let cols = assemble_helper_cols(base, n_c2, c1_ext, rows);
    let nb = base.len();
    let pub_at = build_pub_offsets(&desc.pub_types);
    let ncols = (desc.n_base + desc.n_c2 + desc.n_c1) as usize;
    let ctx = TryHelperCtx {
        desc,
        air_bytes: air.bytes,
        poseidon_at: air.poseidon_at,
        table_at: air.table_at,
        publics,
        pub_at: &pub_at,
        n,
        ncols,
        active: &active,
        cols: &cols,
        ch,
    };
    let chunks = crate::poly::par_ranges(rows, |lo, hi| try_build_helpers_range(&ctx, lo, hi));
    scatter_try_chunks(&chunks, nb, n_c2, rows)
}

struct UncheckedHelperCtx<'a> {
    desc: &'a Desc,
    air_bytes: &'a [u8],
    poseidon_at: usize,
    table_at: [usize; MAX_TABLES as usize],
    publics: &'a [u8],
    pub_at: &'a [usize],
    n: usize,
    ncols: usize,
    cols: &'a [Vec<F>],
    ch: &'a [F],
}

fn build_helpers_range_loop(
    desc: &Desc,
    air_bytes: &[u8],
    poseidon_at: usize,
    table_at: &[usize; MAX_TABLES as usize],
    publics: &[u8],
    pub_at: &[usize],
    n: usize,
    ncols: usize,
    cols: &[Vec<F>],
    ch: &[F],
    lo: usize,
    hi: usize,
) -> Vec<HelperValues> {
    let cap = if hi > lo { hi - lo } else { 0 };
    let mut out = Vec::with_capacity(cap);
    let mut r = lo;
    while r < hi {
        let claims = row_claims(desc, cols, r);
        let pt = bits_point(r, n);
        let mut hv = HelperValues::new();
        let _ = run_program_raw(
            &desc.program,
            &desc.pub_types,
            &desc.consts,
            &desc.rowsets,
            air_bytes,
            poseidon_at,
            table_at,
            publics,
            pub_at,
            n,
            ncols,
            desc.n_regs as usize,
            &claims,
            &pt,
            ch,
            true,
            &mut hv,
            false,
        )
        .expect("unchecked run cannot fail");
        out.push(hv);
        r += 1;
    }
    out
}

fn build_helpers_range(ctx: &UncheckedHelperCtx<'_>, lo: usize, hi: usize) -> Vec<HelperValues> {
    build_helpers_range_loop(
        ctx.desc,
        ctx.air_bytes,
        ctx.poseidon_at,
        &ctx.table_at,
        ctx.publics,
        ctx.pub_at,
        ctx.n,
        ctx.ncols,
        ctx.cols,
        ctx.ch,
        lo,
        hi,
    )
}

fn scatter_unchecked_chunks(
    chunks: &[Vec<HelperValues>],
    nb: usize,
    n_c2: usize,
    rows: usize,
) -> Vec<Vec<F>> {
    let mut c2 = alloc_zero_cols(n_c2, rows);
    let mut r = 0usize;
    let mut ci = 0usize;
    while ci < chunks.len() {
        scatter_chunk_rows(&mut c2, nb, n_c2, &mut r, &chunks[ci]);
        ci += 1;
    }
    c2
}

/// Builds the C2 columns (claim columns `base .. base + c2`): helper columns from the
/// `LOGUP` solutions, every other C2 column zero. `known` holds the base columns and the C1
/// extension columns as rows over F in claim order with the C2 columns absent; `ch` holds
/// the challenges drawn so far followed by zeros.
pub fn build_helpers(
    desc: &Desc,
    air: Air<'_>,
    publics: &[u8],
    base: &[Vec<F>],
    c1_ext: &[Vec<F>],
    n_c2: usize,
    ch: &[F],
) -> Vec<Vec<F>> {
    let n = desc.log_rows as usize;
    let rows = 1usize << n;
    let cols = assemble_helper_cols(base, n_c2, c1_ext, rows);
    let nb = base.len();
    let pub_at = build_pub_offsets(&desc.pub_types);
    let ncols = (desc.n_base + desc.n_c2 + desc.n_c1) as usize;
    let ctx = UncheckedHelperCtx {
        desc,
        air_bytes: air.bytes,
        poseidon_at: air.poseidon_at,
        table_at: air.table_at,
        publics,
        pub_at: &pub_at,
        n,
        ncols,
        cols: &cols,
        ch,
    };
    let chunks = crate::poly::par_ranges(rows, |lo, hi| build_helpers_range(&ctx, lo, hi));
    scatter_unchecked_chunks(&chunks, nb, n_c2, rows)
}

fn find_nonzero_f(vals: &[F]) -> Option<usize> {
    let mut found: Option<usize> = None;
    let mut i = 0usize;
    while i < vals.len() && found.is_none() {
        if vals[i] != F::ZERO {
            found = Some(i);
        }
        i += 1;
    }
    found
}

fn sum_f_list(vals: &[F]) -> F {
    let mut acc = F::ZERO;
    let mut i = 0usize;
    while i < vals.len() {
        acc = acc.add(vals[i]);
        i += 1;
    }
    acc
}

fn check_interval_rows(
    desc: &Desc,
    air_bytes: &[u8],
    poseidon_at: usize,
    table_at: &[usize; MAX_TABLES as usize],
    publics: &[u8],
    pub_at: &[usize],
    n: usize,
    ncols: usize,
    cols: &[Vec<F>],
    ch: &[F],
    a: usize,
    b: usize,
    sums: &mut F,
) -> Result<(), (usize, usize)> {
    let mut err: Option<(usize, usize)> = None;
    let mut dummy = HelperValues::new();
    let mut r = a;
    while r < b && err.is_none() {
        let claims = row_claims(desc, cols, r);
        let pt = bits_point(r, n);
        let out = run_program_raw(
            &desc.program,
            &desc.pub_types,
            &desc.consts,
            &desc.rowsets,
            air_bytes,
            poseidon_at,
            table_at,
            publics,
            pub_at,
            n,
            ncols,
            desc.n_regs as usize,
            &claims,
            &pt,
            ch,
            false,
            &mut dummy,
            false,
        )
        .expect("unchecked run cannot fail");
        if let Some(i) = find_nonzero_f(&out.constraints) {
            err = Some((r, i));
        } else {
            *sums = sums.add(sum_f_list(&out.sums));
        }
        r += 1;
    }
    match err {
        Some(e) => Err(e),
        None => Ok(()),
    }
}

/// First failing `(row, constraint index)` of a complete trace, or `None` if every
/// constraint vanishes on every row and the sum terms add up to zero.
pub fn check_rows(
    desc: &Desc,
    air: Air<'_>,
    publics: &[u8],
    cols: &[Vec<F>],
    ch: &[F],
) -> Result<(), (usize, usize)> {
    let n = desc.log_rows as usize;
    let ncols = (desc.n_base + desc.n_c2 + desc.n_c1) as usize;
    let pub_at = build_pub_offsets(&desc.pub_types);
    let ivs = air.intervals();
    let table_at = air.table_at;
    let mut sums = F::ZERO;
    let mut err: Option<(usize, usize)> = None;
    let mut ii = 0usize;
    while ii < ivs.len() && err.is_none() {
        let (a, b) = ivs[ii];
        if let Err(e) = check_interval_rows(
            desc,
            air.bytes,
            air.poseidon_at,
            &table_at,
            publics,
            &pub_at,
            n,
            ncols,
            cols,
            ch,
            a as usize,
            b as usize,
            &mut sums,
        ) {
            err = Some(e);
        }
        ii += 1;
    }
    if let Some(e) = err {
        return Err(e);
    }
    if sums != F::ZERO {
        return Err((usize::MAX, usize::MAX));
    }
    Ok(())
}

/// The verifier `Config` of a registered description (`interface::config_params`), bound to
/// the SHA-256 of the description.
pub fn config_from_air<'a>(air: &Air<'a>, air_hash: [u8; 32]) -> Config<'a> {
    solmath_stark_air::stark_config(air, solmath_stark::AirBinding::Hash(air_hash))
}

/// Errors of [`prove_air`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum AirProveError {
    /// The description fails `solmath_stark_air::validate` or `builder::decode`.
    Description(solmath_stark_air::Error),
    Prove(crate::ProveError),
}

/// Maximum number of independent fresh-seed attempts made by [`prove_air_fresh`] and
/// [`try_prove_air_fresh`] when a masked attempt stops with [`crate::ProveError::Guard`].
pub const MAX_FRESH_ATTEMPTS: usize = 8;

/// Result of [`prove_air_fresh`] and [`try_prove_air_fresh`].
#[derive(Clone, Debug)]
pub struct FreshProof {
    /// Proof bytes in the wire layout of `crates/solmath-stark/INTERFACE.md`.
    pub proof: Vec<u8>,
    /// Number of independent seed attempts made (`1..=MAX_FRESH_ATTEMPTS`).
    /// Local diagnostic only; do not publish alongside the proof.
    pub attempts: usize,
    /// Local phase timings of the successful attempt.
    /// Not part of the proof; do not publish alongside it.
    pub timings: crate::prove::Timings,
}

/// Errors of [`try_prove_air_fresh`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum FreshProveError<E> {
    /// Drawing a fresh seed from the caller's source failed.
    Seed(E),
    /// Proving failed, or exhausted [`MAX_FRESH_ATTEMPTS`] on [`crate::ProveError::Guard`].
    Prove(AirProveError),
}

/// Prover randomness of [`prove_air`].
pub enum AirRandomness<'a> {
    /// Fresh secret randomness per attempt. All modes derive leaf salts and
    /// fill the optional mask column, which `c1_ext` excludes. Only the
    /// version 2 prefix flag enables padding and a nonzero sumcheck mask.
    /// See `MASKING.md` for the fixed-tape claim.
    Seed([u8; 32]),
    /// The circuit's own mask and salts for unflagged AIRs such as the payment.
    /// `c1_ext` includes the mask column if there is one.
    Explicit { zk: Option<&'a (dyn crate::ProverZk + Sync)>, salts: crate::SaltSeeds },
}

/// Source of independent fresh 32-byte seeds for [`try_prove_air_fresh_typed`].
pub trait SeedSource<E> {
    fn next_seed(&mut self) -> Result<[u8; 32], E>;
}

fn seen_contains_seed32(seen: &[[u8; 32]], seed: &[u8; 32]) -> bool {
    let mut found = false;
    let mut i = 0usize;
    while i < seen.len() && !found {
        if seen[i] == *seed {
            found = true;
        }
        i += 1;
    }
    found
}

fn collapse_prefix_error(err: AirProveError) -> AirProveError {
    match err {
        AirProveError::Prove(crate::ProveError::Rejected)
        | AirProveError::Prove(crate::ProveError::Transcript)
        | AirProveError::Prove(crate::ProveError::Slot) => {
            AirProveError::Prove(crate::ProveError::Guard)
        }
        other => other,
    }
}

fn config_zk_mask_col(cfg: &Config) -> Option<usize> {
    let zk = cfg.zk;
    match zk {
        Some(z) => Some(z.mask_col),
        None => None,
    }
}

fn lift_base_u32_col(col: &[u32]) -> Vec<F> {
    let mut out = Vec::with_capacity(col.len());
    let mut i = 0usize;
    while i < col.len() {
        out.push(lift(col[i]));
        i += 1;
    }
    out
}

fn lift_base_u32_cols(base: &[Vec<u32>]) -> Vec<Vec<F>> {
    let mut out = Vec::with_capacity(base.len());
    let mut i = 0usize;
    while i < base.len() {
        out.push(lift_base_u32_col(&base[i]));
        i += 1;
    }
    out
}

fn insert_f_col_at(c1_ext: &[Vec<F>], at: usize, col: Vec<F>) -> Vec<Vec<F>> {
    let mut out = Vec::with_capacity(c1_ext.len() + 1);
    let mut i = 0usize;
    while i < at {
        out.push(c1_ext[i].clone());
        i += 1;
    }
    out.push(col);
    let mut j = at;
    while j < c1_ext.len() {
        out.push(c1_ext[j].clone());
        j += 1;
    }
    out
}

struct AirC2Builder<'a> {
    desc: &'a Desc,
    air: Air<'a>,
    pubs: &'a [u8],
    base_f: &'a [Vec<F>],
    c1_ref: &'a [Vec<F>],
    n_c2: usize,
    nch: usize,
    has_c2_mask: bool,
    c2_mask_idx: usize,
    c2_mask_col: &'a [F],
}

impl crate::prove::BuildC2 for AirC2Builder<'_> {
    fn build_c2(&self, pre: &[F]) -> Result<Vec<Vec<F>>, crate::ProveError> {
        let mut ch = pre.to_vec();
        ch.resize(self.nch, F::ZERO);
        let mut c2 = try_build_helpers(
            self.desc,
            self.air,
            self.pubs,
            self.base_f,
            self.c1_ref,
            self.n_c2,
            &ch,
        )?;
        if self.has_c2_mask {
            c2[self.c2_mask_idx] = self.c2_mask_col.to_vec();
        }
        Ok(c2)
    }
}

/// Static-generic seeded AIR prover without `dyn`, `&[&[u8]]`, `Instant`, or `f64`.
#[allow(clippy::too_many_arguments)]
pub fn prove_air_config_seeded<H: solmath_stark::Digest32 + Sync>(
    air: Air<'_>,
    desc: &Desc,
    cfg: &Config,
    publics: &[u8],
    base: &[Vec<u32>],
    c1_ext: &[Vec<F>],
    seed: &[u8; 32],
    unchecked: bool,
    beyond_limits: bool,
    hash: H,
) -> Result<Vec<u8>, AirProveError> {
    if air.declared() || desc.declared.is_some() {
        return Err(AirProveError::Prove(crate::ProveError::Config));
    }
    if air.masked || desc.masked {
        if unchecked || beyond_limits {
            return Err(AirProveError::Prove(crate::ProveError::Config));
        }
        return match crate::prefix::prove_seeded(air, desc, cfg, publics, base, c1_ext, seed, hash)
        {
            Ok(p) => Ok(p),
            Err(e) => Err(collapse_prefix_error(e)),
        };
    }
    let eval = AirEvaluator { air };
    let base_f = lift_base_u32_cols(base);
    let n_c2 = cfg.c2_ext_cols;
    let nch = cfg.num_challenges();
    let nb = cfg.base_cols;
    let zero = crate::mask::ZeroMask(cfg.log_rows as usize);
    let (salts, mask_col_vec) = crate::mask::from_seed(hash, seed, cfg.log_rows);
    let zk_col = config_zk_mask_col(cfg);
    match zk_col {
        None => {
            let empty: [F; 0] = [];
            let builder = AirC2Builder {
                desc,
                air,
                pubs: publics,
                base_f: &base_f,
                c1_ref: c1_ext,
                n_c2,
                nch,
                has_c2_mask: false,
                c2_mask_idx: 0,
                c2_mask_col: &empty,
            };
            let inp = crate::prove::TypedProveInput {
                cfg,
                public: publics,
                eval: &eval,
                base,
                c1_ext,
                c2: &builder,
                zk: None::<&crate::mask::ZeroMask>,
                salts,
                unchecked,
            };
            let res = if beyond_limits {
                crate::prove::prove_inner_typed(&inp, hash)
            } else {
                crate::prove::prove_typed(&inp, hash)
            };
            match res {
                Ok(p) => Ok(p),
                Err(e) => Err(AirProveError::Prove(e)),
            }
        }
        Some(mc) => {
            if mc >= nb + n_c2 {
                let at = mc - nb - n_c2;
                if at > c1_ext.len() {
                    return Err(AirProveError::Prove(crate::ProveError::Shape));
                }
                let c1_full = insert_f_col_at(c1_ext, at, mask_col_vec);
                let empty: [F; 0] = [];
                let builder = AirC2Builder {
                    desc,
                    air,
                    pubs: publics,
                    base_f: &base_f,
                    c1_ref: &c1_full,
                    n_c2,
                    nch,
                    has_c2_mask: false,
                    c2_mask_idx: 0,
                    c2_mask_col: &empty,
                };
                let inp = crate::prove::TypedProveInput {
                    cfg,
                    public: publics,
                    eval: &eval,
                    base,
                    c1_ext: &c1_full,
                    c2: &builder,
                    zk: Some(&zero),
                    salts,
                    unchecked,
                };
                let res = if beyond_limits {
                    crate::prove::prove_inner_typed(&inp, hash)
                } else {
                    crate::prove::prove_typed(&inp, hash)
                };
                match res {
                    Ok(p) => Ok(p),
                    Err(e) => Err(AirProveError::Prove(e)),
                }
            } else {
                let builder = AirC2Builder {
                    desc,
                    air,
                    pubs: publics,
                    base_f: &base_f,
                    c1_ref: c1_ext,
                    n_c2,
                    nch,
                    has_c2_mask: true,
                    c2_mask_idx: mc - nb,
                    c2_mask_col: &mask_col_vec,
                };
                let inp = crate::prove::TypedProveInput {
                    cfg,
                    public: publics,
                    eval: &eval,
                    base,
                    c1_ext,
                    c2: &builder,
                    zk: Some(&zero),
                    salts,
                    unchecked,
                };
                let res = if beyond_limits {
                    crate::prove::prove_inner_typed(&inp, hash)
                } else {
                    crate::prove::prove_typed(&inp, hash)
                };
                match res {
                    Ok(p) => Ok(p),
                    Err(e) => Err(AirProveError::Prove(e)),
                }
            }
        }
    }
}

/// Static-generic seeded AIR prover entry point taking flat public bytes and a 32-byte seed.
pub fn prove_air_seeded<H: solmath_stark::Digest32 + Sync>(
    desc_bytes: &[u8],
    publics: &[u8],
    base: &[Vec<u32>],
    c1_ext: &[Vec<F>],
    seed: &[u8; 32],
    unchecked: bool,
    hash: H,
) -> Result<Vec<u8>, AirProveError> {
    if let Err(e) = solmath_stark_air::validate(desc_bytes) {
        return Err(AirProveError::Description(e));
    }
    let air = match solmath_stark_air::view(desc_bytes) {
        Ok(a) => a,
        Err(e) => return Err(AirProveError::Description(e)),
    };
    let desc = match solmath_stark_air::builder::decode(desc_bytes) {
        Ok(d) => d,
        Err(e) => return Err(AirProveError::Description(e)),
    };
    let air_hash = hash.digest(&[desc_bytes]);
    let cfg = config_from_air(&air, air_hash);
    prove_air_config_seeded(air, &desc, &cfg, publics, base, c1_ext, seed, unchecked, false, hash)
}

/// Static-generic fresh-seed retry wrapper without `impl FnMut`, `&[&[u8]]`, or `Timings`.
pub fn try_prove_air_fresh_typed<H: solmath_stark::Digest32 + Sync, E, S: SeedSource<E>>(
    desc_bytes: &[u8],
    publics: &[u8],
    base: &[Vec<u32>],
    c1_ext: &[Vec<F>],
    unchecked: bool,
    hash: H,
    source: &mut S,
) -> Result<(Vec<u8>, usize), FreshProveError<E>> {
    let mut seen: Vec<[u8; 32]> = Vec::with_capacity(MAX_FRESH_ATTEMPTS);
    let mut attempt = 1usize;
    let mut done = false;
    let mut out: Result<(Vec<u8>, usize), FreshProveError<E>> =
        Err(FreshProveError::Prove(AirProveError::Prove(crate::ProveError::Guard)));
    while attempt <= MAX_FRESH_ATTEMPTS && !done {
        match source.next_seed() {
            Err(e) => {
                out = Err(FreshProveError::Seed(e));
                done = true;
            }
            Ok(seed) => {
                if seen_contains_seed32(&seen, &seed) {
                    out = Err(FreshProveError::Prove(AirProveError::Prove(
                        crate::ProveError::Config,
                    )));
                    done = true;
                } else {
                    seen.push(seed);
                    match prove_air_seeded(desc_bytes, publics, base, c1_ext, &seed, unchecked, hash)
                    {
                        Ok(proof) => {
                            out = Ok((proof, attempt));
                            done = true;
                        }
                        Err(AirProveError::Prove(crate::ProveError::Guard)) => {
                            if attempt == MAX_FRESH_ATTEMPTS {
                                out = Err(FreshProveError::Prove(AirProveError::Prove(
                                    crate::ProveError::Guard,
                                )));
                                done = true;
                            }
                        }
                        Err(err) => {
                            out = Err(FreshProveError::Prove(err));
                            done = true;
                        }
                    }
                }
            }
        }
        attempt += 1;
    }
    out
}

/// Proves a trace against an AIR description using independent fresh 32-byte seeds from
/// a fallible source `next_seed`.
///
/// Each attempt calls the one-attempt [`prove_air`] path with a new seed drawn directly
/// from `next_seed` (never derived from an earlier seed and never reusing a previously
/// drawn seed). Only [`AirProveError::Prove`] wrapping [`crate::ProveError::Guard`]
/// triggers another attempt, up to [`MAX_FRESH_ATTEMPTS`] (8) attempts; any other error
/// or a duplicate seed returns immediately.
pub fn try_prove_air_fresh<H: solmath_stark::Digest32 + Sync, E>(
    desc_bytes: &[u8],
    public: &[&[u8]],
    base: &[Vec<u32>],
    c1_ext: &[Vec<F>],
    unchecked: bool,
    hash: H,
    mut next_seed: impl FnMut() -> Result<[u8; 32], E>,
) -> Result<FreshProof, FreshProveError<E>> {
    let mut seen: Vec<[u8; 32]> = Vec::with_capacity(MAX_FRESH_ATTEMPTS);
    for attempt in 1..=MAX_FRESH_ATTEMPTS {
        let seed = next_seed().map_err(FreshProveError::Seed)?;
        if seen.contains(&seed) {
            return Err(FreshProveError::Prove(AirProveError::Prove(crate::ProveError::Config)));
        }
        seen.push(seed);
        match prove_air(desc_bytes, public, base, c1_ext, &AirRandomness::Seed(seed), unchecked, hash) {
            Ok((proof, timings)) => return Ok(FreshProof { proof, attempts: attempt, timings }),
            Err(AirProveError::Prove(crate::ProveError::Guard)) if attempt < MAX_FRESH_ATTEMPTS => continue,
            Err(err) => return Err(FreshProveError::Prove(err)),
        }
    }
    unreachable!("MAX_FRESH_ATTEMPTS is non-zero")
}

/// Proves a trace against an AIR description using independent fresh 32-byte seeds from
/// `next_seed`.
///
/// Calls the one-attempt [`prove_air`] path and retries on [`crate::ProveError::Guard`]
/// only, drawing a new independent seed on each attempt up to [`MAX_FRESH_ATTEMPTS`] (8).
/// Any other error or a repeated seed returns immediately.
pub fn prove_air_fresh<H: solmath_stark::Digest32 + Sync>(
    desc_bytes: &[u8],
    public: &[&[u8]],
    base: &[Vec<u32>],
    c1_ext: &[Vec<F>],
    unchecked: bool,
    hash: H,
    mut next_seed: impl FnMut() -> [u8; 32],
) -> Result<FreshProof, AirProveError> {
    try_prove_air_fresh(desc_bytes, public, base, c1_ext, unchecked, hash, || {
        Ok::<[u8; 32], core::convert::Infallible>(next_seed())
    })
    .map_err(|err| match err {
        FreshProveError::Prove(e) => e,
        FreshProveError::Seed(never) => match never {},
    })
}

/// Proves a trace against an AIR description (checked by `solmath_stark_air::validate`).
/// `base` and `c1_ext` are the base and C1 extension columns in row order; the C2 columns
/// are built by [`build_helpers`], the mask column as `rnd` says.
pub fn prove_air<H: solmath_stark::Digest32 + Sync>(
    desc_bytes: &[u8],
    public: &[&[u8]],
    base: &[Vec<u32>],
    c1_ext: &[Vec<F>],
    rnd: &AirRandomness<'_>,
    unchecked: bool,
    hash: H,
) -> Result<(Vec<u8>, crate::prove::Timings), AirProveError> {
    solmath_stark_air::validate(desc_bytes).map_err(AirProveError::Description)?;
    let air = solmath_stark_air::view(desc_bytes).map_err(AirProveError::Description)?;
    let desc = solmath_stark_air::builder::decode(desc_bytes).map_err(AirProveError::Description)?;
    let air_hash = hash.digest(&[desc_bytes]);
    let cfg = config_from_air(&air, air_hash);
    prove_air_config(air, &desc, &cfg, public, base, c1_ext, rnd, unchecked, false, hash)
}

/// [`prove_air`] with an explicit verifier configuration (the one `config_from_air` gives,
/// possibly with changed commitment parameters). With `beyond_limits` the configuration is
/// not validated (measurements at sizes the core does not admit).
#[allow(clippy::too_many_arguments)]
pub fn prove_air_config<H: solmath_stark::Digest32 + Sync>(
    air: Air<'_>,
    desc: &Desc,
    cfg: &Config,
    public: &[&[u8]],
    base: &[Vec<u32>],
    c1_ext: &[Vec<F>],
    rnd: &AirRandomness<'_>,
    unchecked: bool,
    beyond_limits: bool,
    hash: H,
) -> Result<(Vec<u8>, crate::prove::Timings), AirProveError> {
    // A declared layout needs author-supplied padding and a rank guard.
    // The seeded default here would use the zero functional.
    if air.declared() || desc.declared.is_some() {
        return Err(AirProveError::Prove(crate::ProveError::Config));
    }
    if air.masked || desc.masked {
        if unchecked || beyond_limits {
            return Err(AirProveError::Prove(crate::ProveError::Config));
        }
        // Prefix publication gets one attempt. Collapse rank, sampler, pole,
        // and post-guard multiproof capacity failures to the single Guard signal.
        return crate::prefix::prove(air, desc, cfg, public, base, c1_ext, rnd, hash)
            .map_err(|err| match err {
                AirProveError::Prove(
                    crate::ProveError::Rejected
                    | crate::ProveError::Transcript
                    | crate::ProveError::Slot,
                ) => AirProveError::Prove(crate::ProveError::Guard),
                other => other,
            });
    }
    let eval = AirEvaluator { air };
    let pubs = concat(public);
    let base_f: Vec<Vec<F>> = base.iter().map(|c| c.iter().map(|&v| lift(v)).collect()).collect();
    let n_c2 = cfg.c2_ext_cols;
    let nch = cfg.num_challenges();
    let nb = cfg.base_cols;
    let zero = crate::mask::ZeroMask(cfg.log_rows as usize);
    // Mask column placement (seed mode): a C1 column is inserted into `c1_ext`, a C2 column
    // is written by the helper builder.
    let (zk, salts, c1_full, c2_mask): (Option<&(dyn crate::ProverZk + Sync)>, _, std::borrow::Cow<[Vec<F>]>, Option<(usize, Vec<F>)>) = match rnd {
        AirRandomness::Explicit { zk, salts } => (*zk, *salts, std::borrow::Cow::Borrowed(c1_ext), None),
        AirRandomness::Seed(seed) => {
            let (salts, col) = crate::mask::from_seed(hash, seed, cfg.log_rows);
            match cfg.zk {
                None => (None, salts, std::borrow::Cow::Borrowed(c1_ext), None),
                Some(z) if z.mask_col >= nb + n_c2 => {
                    let at = z.mask_col - nb - n_c2;
                    if at > c1_ext.len() {
                        return Err(AirProveError::Prove(crate::ProveError::Shape));
                    }
                    let mut v = c1_ext.to_vec();
                    v.insert(at, col);
                    (Some(&zero), salts, std::borrow::Cow::Owned(v), None)
                }
                Some(z) => (Some(&zero), salts, std::borrow::Cow::Borrowed(c1_ext), Some((z.mask_col - nb, col))),
            }
        }
    };
    let c1_ref: &[Vec<F>] = &c1_full;
    let builder = |pre: &[F]| -> Result<Vec<Vec<F>>, crate::ProveError> {
        let mut ch = pre.to_vec();
        ch.resize(nch, F::ZERO);
        let mut c2 = try_build_helpers(desc, air, &pubs, &base_f, c1_ref, n_c2, &ch)?;
        if let Some((i, col)) = &c2_mask {
            c2[*i] = col.clone();
        }
        Ok(c2)
    };
    let inp = crate::ProveInput { cfg, public, eval: &eval, base, c1_ext: c1_ref, c2: &builder, zk, salts, unchecked };
    if beyond_limits {
        crate::prove::prove_timed_beyond_limits(&inp, hash).map_err(AirProveError::Prove)
    } else {
        crate::prove::prove_timed(&inp, hash).map_err(AirProveError::Prove)
    }
}
