//! Instruction selection over virtual registers, and register allocation.
//!
//! Selection turns DAG nodes into format-version-1 instructions that write
//! virtual registers; every virtual register belongs to a block (a run of
//! registers that an instruction reads or writes contiguously). The
//! allocator then maps blocks to physical registers by a linear scan with
//! first-fit placement and reuse after the last access. Instruction choice
//! is local to `Gen::node` and `Gen::linear`, so new instruction forms
//! (for example a fused gated weighted sum) replace the patterns there.

use crate::dag::{addm, mulm, subm, Dag, Sel, D};
use crate::expr::P;
use solmath_stark_air::builder::{Instr, LaneTerm};
use solmath_stark_air::cu;
use std::collections::HashMap;

/// Virtual register numbers: 0 and 1 are the fixed registers holding 0 and
/// 1; numbers from 2 are virtual.
pub type V = u16;
pub const ZERO: V = 0;
pub const ONE: V = 1;

pub struct Gen<'a> {
    pub dag: &'a Dag,
    pub uses: Vec<u32>,
    val: HashMap<u32, V>,
    pub ins: Vec<Instr>,
    blocks: Vec<u16>,
    vblock: Vec<(u32, u16)>,
    /// Loaded cells: (description column, opening) -> register.
    pub cells: HashMap<(u16, u8), V>,
    /// Description column of each circuit column.
    pub colmap: Vec<u16>,
    selprod: HashMap<u8, V>,
    selprod_bit_map: HashMap<u8, V>,
    /// `SELPROD` blocks of the high and low row bits, when a copy table uses them.
    pub hilo: Option<(V, V, u8)>,
    pub opening_next: u8,
    /// Which public inputs are declared bit-typed (`pub_types[p] == 1`).
    pub pub_bits: Vec<bool>,
}

#[derive(Debug)]
pub struct GenError(pub String);

impl<'a> Gen<'a> {
    pub fn new(dag: &'a Dag, roots: &[u32], colmap: Vec<u16>, opening_next: u8, pub_bits: Vec<bool>) -> Gen<'a> {
        let mut uses = vec![0u32; dag.nodes.len()];
        let mut seen = vec![false; dag.nodes.len()];
        let mut stack: Vec<u32> = roots.to_vec();
        for &r in roots {
            uses[r as usize] += 1;
        }
        while let Some(i) = stack.pop() {
            if seen[i as usize] {
                continue;
            }
            seen[i as usize] = true;
            match dag.nodes[i as usize] {
                D::Add(a, b) | D::Sub(a, b) | D::Mul(a, b) => {
                    uses[a as usize] += 1;
                    uses[b as usize] += 1;
                    stack.push(a);
                    stack.push(b);
                }
                _ => {}
            }
        }
        Gen {
            dag,
            uses,
            val: HashMap::new(),
            ins: Vec::new(),
            blocks: Vec::new(),
            vblock: Vec::new(),
            cells: HashMap::new(),
            colmap,
            selprod: HashMap::new(),
            selprod_bit_map: HashMap::new(),
            hilo: None,
            opening_next,
            pub_bits,
        }
    }

    /// A new block of `len` virtual registers; returns the first.
    pub fn block(&mut self, len: u16) -> V {
        let b = self.blocks.len() as u32;
        self.blocks.push(len);
        let first = self.vblock.len() + 2;
        assert!(first + len as usize <= u16::MAX as usize, "program too large");
        for o in 0..len {
            self.vblock.push((b, o));
        }
        first as V
    }

    pub fn one(&mut self) -> V {
        self.block(1)
    }

    pub fn push(&mut self, i: Instr) {
        self.ins.push(i);
    }

    // ---- loads and selectors used by the macro-instructions ----

    pub fn ldcols(&mut self, col: u16, m: u16, open: u8) -> V {
        let d = self.block(m);
        if m == 1 {
            self.push(Instr::LdCol { d, col, open });
        } else {
            self.push(Instr::LdCols { d, col, m, open });
        }
        d
    }

    /// `SELPROD` over a single row coordinate `bit` (`[1 - x[bit], x[bit]]`, memoised).
    pub fn selprod_bit(&mut self, bit: u8) -> V {
        if let Some(&v) = self.selprod_bit_map.get(&bit) {
            return v;
        }
        let d = self.block(2);
        self.push(Instr::SelProd { d, first: bit, len: 1 });
        self.selprod_bit_map.insert(bit, d);
        d
    }

    /// `SELPROD` over the low `k` row bits (memoised).
    pub fn selprod_low(&mut self, k: u8) -> V {
        if let Some(&v) = self.selprod.get(&k) {
            return v;
        }
        let n = self.dag.log_rows;
        let d = self.block(1u16 << k);
        self.push(Instr::SelProd { d, first: n - k, len: k });
        self.selprod.insert(k, d);
        d
    }

    /// Load every cell in `cells` (description column, opening) with one
    /// `LDCOLS` per run of consecutive columns.
    pub fn preload(&mut self, mut cells: Vec<(u16, u8)>) {
        cells.sort_by_key(|&(c, o)| (o, c));
        cells.dedup();
        let mut i = 0;
        while i < cells.len() {
            let (c0, o) = cells[i];
            let mut j = i + 1;
            while j < cells.len() && cells[j].1 == o && cells[j].0 == c0 + (j - i) as u16 {
                j += 1;
            }
            let m = (j - i) as u16;
            let d = self.ldcols(c0, m, o);
            for t in 0..m {
                self.cells.insert((c0 + t, o), d + t);
            }
            i = j;
        }
    }

    // ---- selection ----

    fn d(&self, i: u32) -> D {
        self.dag.nodes[i as usize]
    }

    fn materialized(&self, i: u32) -> bool {
        self.val.contains_key(&i)
    }

    /// The register holding node `i`, emitting instructions on first use.
    pub fn node(&mut self, i: u32) -> V {
        if let Some(&v) = self.val.get(&i) {
            return v;
        }
        let v = match self.d(i) {
            D::Const(0) => ZERO,
            D::Const(1) => ONE,
            D::Const(k) => {
                let d = self.one();
                self.push(Instr::LdK { d, k });
                d
            }
            D::Cell(c, o) => {
                let col = self.colmap[c as usize];
                let open = if o == 0 { 0 } else { self.opening_next };
                match self.cells.get(&(col, open)) {
                    Some(&v) => v,
                    None => {
                        let d = self.ldcols(col, 1, open);
                        self.cells.insert((col, open), d);
                        d
                    }
                }
            }
            D::Public(p) => {
                let d = self.one();
                self.push(Instr::LdPub { d, p: p as u16 });
                d
            }
            D::Sel(Sel::Row(r)) => {
                let d = self.one();
                match self.hilo {
                    Some((hi, lo, nl)) => self.push(Instr::Mul { d, a: hi + (r >> nl) as u16, b: lo + (r & ((1 << nl) - 1)) as u16 }),
                    None => self.push(Instr::RowSel { d, row: r }),
                }
                d
            }
            D::Sel(Sel::Periodic { k, residue }) => self.selprod_low(k) + residue,
            D::Sel(Sel::BitZero(bit)) => self.selprod_bit(bit),
            D::Mul(a, b) if self.dag.konst(a).is_none() && self.dag.konst(b).is_none() => self.product(a, b),
            _ => self.linear(i),
        };
        self.val.insert(i, v);
        v
    }

    /// Is node `s` the expression `x - 1`, used only here?
    fn is_minus_one_of(&self, s: u32, x: u32) -> bool {
        matches!(self.d(s), D::Sub(a, b) if a == x && self.dag.konst(b) == Some(1)) && self.uses[s as usize] == 1 && !self.materialized(s)
    }

    /// If `n` is a bit-typed public input, return its public index.
    fn as_pub_bit(&self, n: u32) -> Option<u16> {
        match self.d(n) {
            D::Public(p) if self.pub_bits.get(p as usize).copied().unwrap_or(false) => Some(p as u16),
            _ => None,
        }
    }

    /// If `n` is `1 - p` for a bit-typed public input `p` (not yet materialized), return `p`.
    fn as_one_minus_pub_bit(&self, n: u32) -> Option<u16> {
        if self.materialized(n) {
            return None;
        }
        match self.d(n) {
            D::Sub(a, b) if self.dag.konst(a) == Some(1) => self.as_pub_bit(b),
            _ => None,
        }
    }

    fn product(&mut self, a: u32, b: u32) -> V {
        let d = self.one();
        if a == b {
            let x = self.node(a);
            self.push(Instr::Sqr { d, a: x });
        } else if self.is_minus_one_of(b, a) {
            let x = self.node(a);
            self.push(Instr::SqSub { d, a: x });
        } else if self.is_minus_one_of(a, b) {
            let x = self.node(b);
            self.push(Instr::SqSub { d, a: x });
        } else if let Some(p) = self.as_pub_bit(a) {
            let x = self.node(b);
            self.push(Instr::Sel { d, p, a: x, b: ZERO });
        } else if let Some(p) = self.as_pub_bit(b) {
            let x = self.node(a);
            self.push(Instr::Sel { d, p, a: x, b: ZERO });
        } else if let Some(p) = self.as_one_minus_pub_bit(a) {
            let x = self.node(b);
            self.push(Instr::Sel { d, p, a: ZERO, b: x });
        } else if let Some(p) = self.as_one_minus_pub_bit(b) {
            let x = self.node(a);
            self.push(Instr::Sel { d, p, a: ZERO, b: x });
        } else if let (D::Public(p), false) = (self.d(a), self.materialized(a)) {
            let x = self.node(b);
            self.push(Instr::MulP { d, a: x, p: p as u16 });
        } else if let (D::Public(p), false) = (self.d(b), self.materialized(b)) {
            let x = self.node(a);
            self.push(Instr::MulP { d, a: x, p: p as u16 });
        } else {
            let (x, y) = (self.node(a), self.node(b));
            self.push(Instr::Mul { d, a: x, b: y });
        }
        d
    }

    /// Linear form of node `i` scaled by `coef`: terms (node, coefficient)
    /// and a constant. Shared or already computed subexpressions are terms.
    fn lin(&self, i: u32, coef: u32, top: bool, terms: &mut Vec<(u32, u32)>, k: &mut u32) {
        if coef == 0 {
            return;
        }
        if !top && (self.uses[i as usize] > 1 || self.materialized(i)) {
            if let Some(c) = self.dag.konst(i) {
                *k = addm(*k, mulm(c, coef));
            } else {
                terms.push((i, coef));
            }
            return;
        }
        match self.d(i) {
            D::Const(c) => *k = addm(*k, mulm(c, coef)),
            D::Add(a, b) => {
                self.lin(a, coef, false, terms, k);
                self.lin(b, coef, false, terms, k);
            }
            D::Sub(a, b) => {
                self.lin(a, coef, false, terms, k);
                self.lin(b, subm(0, coef), false, terms, k);
            }
            D::Mul(a, b) if self.dag.konst(a).is_some() => self.lin(b, mulm(coef, self.dag.konst(a).unwrap()), false, terms, k),
            D::Mul(a, b) if self.dag.konst(b).is_some() => self.lin(a, mulm(coef, self.dag.konst(b).unwrap()), false, terms, k),
            _ => terms.push((i, coef)),
        }
    }

    fn linear(&mut self, i: u32) -> V {
        let mut terms = Vec::new();
        let mut k = 0u32;
        self.lin(i, 1, true, &mut terms, &mut k);
        terms.sort_unstable();
        let mut merged: Vec<(u32, u32)> = Vec::new();
        for (n, c) in terms {
            match merged.last_mut() {
                Some(l) if l.0 == n => l.1 = addm(l.1, c),
                _ => merged.push((n, c)),
            }
        }
        merged.retain(|t| t.1 != 0);

        // Lower bit-public selection patterns inside a linear combination to `SEL`:
        //   c * b + c * p * (a - b)  -> c * SEL(p, a, b)
        //   c * b - c * p * (b - a)  -> c * SEL(p, a, b)
        //   c * p * a + c * (1 - p) * b -> c * SEL(p, a, b)
        let mut extra_regs: Vec<(V, u32)> = Vec::new();
        loop {
            let mut found: Option<(usize, usize, u16, u32, u32, u32)> = None;
            'outer: for (mi, &(mn, mc)) in merged.iter().enumerate() {
                if self.materialized(mn) {
                    continue;
                }
                let D::Mul(ma, mb) = self.d(mn) else { continue };
                let Some((p, other)) = self
                    .as_pub_bit(ma)
                    .map(|p| (p, mb))
                    .or_else(|| self.as_pub_bit(mb).map(|p| (p, ma)))
                else {
                    continue;
                };
                if let D::Sub(sa, sb) = self.d(other) {
                    // c * sb + c * p * (sa - sb) == c * (p ? sa : sb)
                    if let Some(bi) = merged.iter().position(|&(bn, bc)| bn == sb && bc == mc) {
                        if bi != mi {
                            found = Some((mi, bi, p, sa, sb, mc));
                            break 'outer;
                        }
                    }
                    // c * sa - c * p * (sa - sb) == c * (p ? sb : sa)
                    let neg_mc = subm(0, mc);
                    if let Some(bi) = merged.iter().position(|&(bn, bc)| bn == sa && bc == neg_mc) {
                        if bi != mi {
                            found = Some((mi, bi, p, sb, sa, neg_mc));
                            break 'outer;
                        }
                    }
                }
                // c * p * a + c * (1 - p) * b == c * (p ? a : b)
                for (mi2, &(mn2, mc2)) in merged.iter().enumerate() {
                    if mi2 == mi || mc2 != mc || self.materialized(mn2) {
                        continue;
                    }
                    let D::Mul(m2a, m2b) = self.d(mn2) else { continue };
                    let other2 = if self.as_one_minus_pub_bit(m2a) == Some(p) {
                        Some(m2b)
                    } else if self.as_one_minus_pub_bit(m2b) == Some(p) {
                        Some(m2a)
                    } else {
                        None
                    };
                    if let Some(b_node) = other2 {
                        found = Some((mi, mi2, p, other, b_node, mc));
                        break 'outer;
                    }
                }
            }
            if let Some((i1, i2, p, a_node, b_node, coef)) = found {
                let (hi, lo) = if i1 > i2 { (i1, i2) } else { (i2, i1) };
                merged.remove(hi);
                merged.remove(lo);
                let ar = self.node(a_node);
                let br = self.node(b_node);
                let d = self.one();
                self.push(Instr::Sel { d, p, a: ar, b: br });
                extra_regs.push((d, coef));
            } else {
                break;
            }
        }

        // Multiply-add: one unit-coefficient product that nothing else uses.
        let fuse = merged.iter().position(|&(n, c)| {
            c == 1
                && !self.materialized(n)
                && self.uses[n as usize] == 1
                && matches!(self.d(n), D::Mul(a, b) if a != b && self.dag.konst(a).is_none() && self.dag.konst(b).is_none()
                    && !self.is_minus_one_of(a, b) && !self.is_minus_one_of(b, a)
                    && self.as_pub_bit(a).is_none() && self.as_pub_bit(b).is_none()
                    && self.as_one_minus_pub_bit(a).is_none() && self.as_one_minus_pub_bit(b).is_none()
                    && !(matches!(self.d(a), D::Public(_)) && !self.materialized(a))
                    && !(matches!(self.d(b), D::Public(_)) && !self.materialized(b)))
        });
        if let (Some(f), true) = (fuse, merged.len() + extra_regs.len() > 1 || k != 0) {
            let (n, _) = merged.remove(f);
            let (a, b) = match self.d(n) {
                D::Mul(a, b) => (a, b),
                _ => unreachable!(),
            };
            let rest = self.terms_with_extra(&merged, &extra_regs, k);
            let (x, y) = (self.node(a), self.node(b));
            let d = self.one();
            self.push(Instr::Fma { d, a: x, b: y, c: rest });
            return d;
        }
        self.terms_with_extra(&merged, &extra_regs, k)
    }

    fn sum_of(&mut self, regs: &[V]) -> V {
        match regs.len() {
            0 => ZERO,
            1 => regs[0],
            2 => {
                let d = self.one();
                self.push(Instr::Add { d, a: regs[0], b: regs[1] });
                d
            }
            _ => {
                let mut parts = Vec::new();
                for ch in regs.chunks(255) {
                    if ch.len() == 1 {
                        parts.push(ch[0]);
                    } else {
                        let d = self.one();
                        self.push(Instr::Sum { d, r: ch.to_vec() });
                        parts.push(d);
                    }
                }
                if parts.len() == 1 {
                    parts[0]
                } else {
                    self.sum_of(&parts)
                }
            }
        }
    }

    /// Partition weighted terms into `LANES` chunks respecting the 64-bit accumulator
    /// bound `sum (P - 1) * sr <= u64::MAX` and `len <= 255`.
    fn pack_lanes(t: &[(V, u32)]) -> Vec<Vec<(V, u32)>> {
        let mut sorted = t.to_vec();
        sorted.sort_by(|a, b| b.1.cmp(&a.1));
        let mut chunks: Vec<(u128, Vec<(V, u32)>)> = Vec::new();
        for &(r, sr) in &sorted {
            let w = (P as u128 - 1) * sr as u128;
            if let Some(ch) = chunks.iter_mut().find(|(acc, v)| v.len() < 255 && *acc + w <= u64::MAX as u128) {
                ch.0 += w;
                ch.1.push((r, sr));
            } else {
                chunks.push((w, vec![(r, sr)]));
            }
        }
        chunks.into_iter().map(|(_, v)| v).collect()
    }

    fn lanes_cost(chunks: &[Vec<(V, u32)>]) -> u64 {
        let body: u64 = chunks
            .iter()
            .map(|ch| match ch.len() {
                0 => 0,
                1 => cu::MULC,
                m => cu::LANES_BASE + cu::LANES_TERM * m as u64,
            })
            .sum();
        body + Self::sum_cost(chunks.len())
    }

    fn linc_cost(m: usize) -> u64 {
        match m {
            0 => 0,
            1 => cu::MULC,
            _ => {
                let nchunks = m.div_ceil(255);
                cu::LINC_BASE * nchunks as u64 + cu::LINC_TERM * m as u64 + Self::sum_cost(nchunks)
            }
        }
    }

    fn weighted_cost(t: &[(V, u32)]) -> u64 {
        if t.len() <= 1 {
            return Self::linc_cost(t.len());
        }
        let lc = Self::linc_cost(t.len());
        let chunks = Self::pack_lanes(t);
        lc.min(Self::lanes_cost(&chunks))
    }

    fn linc(&mut self, t: &[(V, u32)]) -> V {
        if t.len() == 1 {
            let d = self.one();
            self.push(Instr::MulC { d, a: t[0].0, k: t[0].1 });
            return d;
        }
        let chunks = Self::pack_lanes(t);
        if Self::lanes_cost(&chunks) < Self::linc_cost(t.len()) {
            let mut parts = Vec::with_capacity(chunks.len());
            for ch in chunks {
                let d = self.one();
                if ch.len() == 1 {
                    self.push(Instr::MulC { d, a: ch[0].0, k: ch[0].1 });
                } else {
                    let terms = ch
                        .into_iter()
                        .map(|(r, sr)| LaneTerm { r, sr, gate: 0, gate_pub: 0 })
                        .collect();
                    self.push(Instr::Lanes { d, t: terms });
                }
                parts.push(d);
            }
            return self.sum_of(&parts);
        }
        let mut parts = Vec::new();
        for ch in t.chunks(255) {
            let d = self.one();
            self.push(Instr::Linc { d, t: ch.to_vec() });
            parts.push(d);
        }
        self.sum_of(&parts)
    }

    fn sum_cost(m: usize) -> u64 {
        match m {
            0 | 1 => 0,
            2 => cu::ADD,
            _ => cu::SUM_BASE + cu::SUM_TERM * m as u64,
        }
    }

    fn sum_or_weighted_cost(t: &[(V, u32)]) -> u64 {
        if t.is_empty() {
            0
        } else if t.iter().all(|&(_, c)| c == 1) {
            Self::sum_cost(t.len())
        } else {
            Self::weighted_cost(t)
        }
    }

    fn emit_sum_or_weighted(&mut self, t: &[(V, u32)]) -> V {
        if t.is_empty() {
            ZERO
        } else if t.iter().all(|&(_, c)| c == 1) {
            let rs: Vec<V> = t.iter().map(|&(r, _)| r).collect();
            self.sum_of(&rs)
        } else {
            self.linc(t)
        }
    }

    /// Emit `sum_t coef_t * node_t + sum_e coef_e * extra_e + k` by the cheapest of three forms:
    /// (A) one weighted sum (`LANES`/`LINC`) over all terms;
    /// (B) sums of unit and minus-unit terms plus a weighted sum for the rest;
    /// (C) signed split into small positive scalars (`c <= P/2`) minus small
    ///     negated scalars (`P - c`), so negated small powers of two stay within
    ///     the 64-bit `LANES` accumulator bound.
    fn terms_with_extra(&mut self, t: &[(u32, u32)], extra: &[(V, u32)], k: u32) -> V {
        let mut regs: Vec<(V, u32)> = t.iter().map(|&(n, c)| (self.node(n), c)).collect();
        regs.extend_from_slice(extra);
        let core = if regs.is_empty() {
            return self.node_const(k);
        } else if regs.len() == 1 && regs[0].1 == 1 {
            regs[0].0
        } else {
            let pos: Vec<V> = regs.iter().filter(|r| r.1 == 1).map(|r| r.0).collect();
            let neg: Vec<V> = regs.iter().filter(|r| r.1 == P - 1).map(|r| r.0).collect();
            let oth: Vec<(V, u32)> = regs.iter().filter(|r| r.1 != 1 && r.1 != P - 1).copied().collect();
            let cost_a = Self::weighted_cost(&regs);
            let oth_cost = Self::weighted_cost(&oth);
            let np = pos.len() + (!oth.is_empty()) as usize;
            let cost_b = oth_cost + Self::sum_cost(np) + Self::sum_cost(neg.len()) + if neg.is_empty() { 0 } else { cu::SUB };

            let p_terms: Vec<(V, u32)> = regs.iter().filter(|r| r.1 <= P / 2).copied().collect();
            let n_terms: Vec<(V, u32)> = regs.iter().filter(|r| r.1 > P / 2).map(|&(r, c)| (r, P - c)).collect();
            let cost_c = Self::sum_or_weighted_cost(&p_terms)
                + Self::sum_or_weighted_cost(&n_terms)
                + if n_terms.is_empty() { 0 } else { cu::SUB };

            if pos.is_empty() && oth.is_empty() && k == 1 {
                // 1 - (sum of the negated terms).
                let nr = self.sum_of(&neg);
                let d = self.one();
                self.push(Instr::Sub { d, a: ONE, b: nr });
                return d;
            }
            if cost_c < cost_a && cost_c < cost_b {
                let pr = self.emit_sum_or_weighted(&p_terms);
                if n_terms.is_empty() {
                    pr
                } else {
                    let nr = self.emit_sum_or_weighted(&n_terms);
                    let d = self.one();
                    self.push(Instr::Sub { d, a: pr, b: nr });
                    d
                }
            } else if cost_a <= cost_b {
                self.linc(&regs)
            } else {
                let mut p = pos;
                if !oth.is_empty() {
                    let o = self.linc(&oth);
                    p.push(o);
                }
                let pr = self.sum_of(&p);
                if neg.is_empty() {
                    pr
                } else {
                    let nr = self.sum_of(&neg);
                    let d = self.one();
                    self.push(Instr::Sub { d, a: pr, b: nr });
                    d
                }
            }
        };
        if k == 0 {
            core
        } else {
            let d = self.one();
            self.push(Instr::AddC { d, a: core, k });
            d
        }
    }

    fn node_const(&mut self, k: u32) -> V {
        match k {
            0 => ZERO,
            1 => ONE,
            _ => {
                let d = self.one();
                self.push(Instr::LdK { d, k });
                d
            }
        }
    }

    // ---- register allocation ----

    /// Map virtual registers to physical ones; returns the register count.
    pub fn allocate(&mut self, limit: usize) -> Result<u16, GenError> {
        let nb = self.blocks.len();
        let mut last = vec![usize::MAX; nb];
        let mut acc: Vec<(Vec<(V, u16)>, Vec<(V, u16)>)> = Vec::with_capacity(self.ins.len());
        for (idx, ins) in self.ins.iter_mut().enumerate() {
            let mut outs = Vec::new();
            let mut inps = Vec::new();
            visit(ins, &mut |r, out, len| {
                if out {
                    outs.push((*r, len))
                } else {
                    inps.push((*r, len))
                }
            });
            for &(r, _) in outs.iter().chain(inps.iter()) {
                if r >= 2 {
                    let b = self.vblock[r as usize - 2].0 as usize;
                    last[b] = idx;
                }
            }
            acc.push((outs, inps));
        }
        let mut phys = vec![u16::MAX; nb];
        let mut free = vec![true; limit];
        free[0] = false;
        free[1] = false;
        let mut high = 2usize;
        for (idx, (outs, inps)) in acc.iter().enumerate() {
            let multi = outs.len() > 1 || outs.iter().any(|o| o.1 > 1);
            let mut dying: Vec<usize> = Vec::new();
            for &(r, _) in inps.iter() {
                if r >= 2 {
                    let b = self.vblock[r as usize - 2].0 as usize;
                    if last[b] == idx && !dying.contains(&b) && !outs.iter().any(|o| o.0 >= 2 && self.vblock[o.0 as usize - 2].0 as usize == b) {
                        dying.push(b);
                    }
                }
            }
            let release = |free: &mut Vec<bool>, phys: &Vec<u16>, blocks: &Vec<u16>, b: usize| {
                for t in 0..blocks[b] as usize {
                    free[phys[b] as usize + t] = true;
                }
            };
            if !multi {
                for &b in &dying {
                    release(&mut free, &phys, &self.blocks, b);
                }
            }
            for &(r, _) in outs.iter() {
                let b = self.vblock[r as usize - 2].0 as usize;
                if phys[b] == u16::MAX {
                    let len = self.blocks[b] as usize;
                    let mut at = None;
                    let mut s = 2usize;
                    while s + len <= limit {
                        if let Some(bad) = (s..s + len).rfind(|&j| !free[j]) {
                            s = bad + 1;
                        } else {
                            at = Some(s);
                            break;
                        }
                    }
                    let s = at.ok_or_else(|| GenError(format!("the program needs more than {limit} registers at instruction {idx}")))?;
                    for j in s..s + len {
                        free[j] = false;
                    }
                    high = high.max(s + len);
                    phys[b] = s as u16;
                }
            }
            if multi {
                for &b in &dying {
                    release(&mut free, &phys, &self.blocks, b);
                }
            }
            // Written but never read afterwards.
            for &(r, _) in outs.iter() {
                let b = self.vblock[r as usize - 2].0 as usize;
                if last[b] == idx && !dying.contains(&b) {
                    release(&mut free, &phys, &self.blocks, b);
                }
            }
        }
        let vb = &self.vblock;
        for ins in self.ins.iter_mut() {
            visit(ins, &mut |r, _, _| {
                if *r >= 2 {
                    let (b, o) = vb[*r as usize - 2];
                    *r = phys[b as usize] + o;
                }
            });
        }
        Ok(high as u16)
    }
}

/// Visit every register operand: `(register, is_output, block length)`.
pub fn visit(ins: &mut Instr, f: &mut dyn FnMut(&mut u16, bool, u16)) {
    match ins {
        Instr::Add { d, a, b } | Instr::Sub { d, a, b } | Instr::Mul { d, a, b } => {
            f(a, false, 1);
            f(b, false, 1);
            f(d, true, 1);
        }
        Instr::Sqr { d, a } | Instr::SqSub { d, a } | Instr::MulC { d, a, .. } | Instr::AddC { d, a, .. } | Instr::MulP { d, a, .. } => {
            f(a, false, 1);
            f(d, true, 1);
        }
        Instr::Fma { d, a, b, c } => {
            f(a, false, 1);
            f(b, false, 1);
            f(c, false, 1);
            f(d, true, 1);
        }
        Instr::Pack4 { d, v } => {
            for x in v.iter_mut() {
                f(x, false, 1);
            }
            f(d, true, 1);
        }
        Instr::Pma { d, acc, s, v } => {
            f(acc, false, 1);
            f(s, false, 1);
            for x in v.iter_mut() {
                f(x, false, 1);
            }
            f(d, true, 1);
        }
        Instr::Sum { d, r } => {
            for x in r.iter_mut() {
                f(x, false, 1);
            }
            f(d, true, 1);
        }
        Instr::Linc { d, t } => {
            for x in t.iter_mut() {
                f(&mut x.0, false, 1);
            }
            f(d, true, 1);
        }
        Instr::Lanes { d, t } => {
            for x in t.iter_mut() {
                f(&mut x.r, false, 1);
            }
            f(d, true, 1);
        }
        Instr::LdCol { d, .. } | Instr::LdPub { d, .. } | Instr::LdCh { d, .. } | Instr::LdK { d, .. } | Instr::RowSel { d, .. } => f(d, true, 1),
        Instr::LdCols { d, m, .. } | Instr::LdChs { d, m, .. } => {
            let m = *m;
            f(d, true, m)
        }
        Instr::Sel { d, a, b, .. } => {
            f(a, false, 1);
            f(b, false, 1);
            f(d, true, 1);
        }
        Instr::Emit { a } | Instr::EmitSum { a } => f(a, false, 1),
        Instr::SelProd { d, len, .. } => {
            let m = 1u16 << *len;
            f(d, true, m)
        }
        Instr::SelSum { d, hi, lo, .. } => {
            f(hi, false, 1);
            f(lo, false, 1);
            f(d, true, 1);
        }
        Instr::Dots { d, k, flags, t } => {
            for x in t.iter_mut() {
                f(&mut x.src, false, 1);
            }
            let m = *k as u16 + *flags as u16;
            f(d, true, m);
        }
        Instr::Pos2 { d, z, s, x, u, blk, loc, .. } => {
            f(z, false, 24);
            f(s, false, 24);
            f(x, false, 24);
            f(u, false, 3);
            f(blk, false, 1);
            f(loc, false, 16);
            f(d, true, 7);
        }
        Instr::LogUp { d, z, hi, lo, act, lch, .. } => {
            f(z, false, 1);
            f(hi, false, 1);
            f(lo, false, 1);
            f(act, false, 1);
            for (l, c, h) in lch.iter_mut() {
                f(l, false, 1);
                f(c, false, 1);
                f(h, false, 1);
            }
            let k = lch.len() as u16;
            f(d, true, k);
        }
    }
}
