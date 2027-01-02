//! Native constraint checker, run before proving.

use crate::circuit::Circuit;
use crate::witness::Trace;
use std::fmt;

/// One failing constraint at one row, with the values involved.
#[derive(Clone, Debug)]
pub struct Failure {
    /// Constraint name (the printed equation unless renamed).
    pub name: String,
    /// `file:line` of the call that added it.
    pub location: String,
    pub row: usize,
    /// `lhs` and `rhs` evaluated at the row, as canonical M31 values.
    pub left: u32,
    pub right: u32,
    /// Every cell and public input the constraint reads, `name = value`
    /// (`a.next` means row `row + 1`, wrapping to 0).
    pub values: Vec<(String, u32)>,
}

/// The checker's report. Empty means the trace satisfies every constraint,
/// copy link and Poseidon2 block.
#[derive(Clone, Debug, Default)]
pub struct Report {
    pub failures: Vec<Failure>,
    /// Failures beyond the first ones recorded are counted here.
    pub more: usize,
}

impl Report {
    pub fn ok(&self) -> bool {
        self.failures.is_empty()
    }
}

impl fmt::Display for Failure {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "constraint `{}` ({}) fails at row {}: left = {}, right = {}", self.name, self.location, self.row, self.left, self.right)?;
        for (k, v) in &self.values {
            write!(f, "\n    {k} = {v}")?;
        }
        Ok(())
    }
}

impl fmt::Display for Report {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        if self.ok() {
            return write!(f, "all constraints hold");
        }
        for x in &self.failures {
            writeln!(f, "{x}")?;
        }
        if self.more > 0 {
            writeln!(f, "... and {} more failures", self.more)?;
        }
        Ok(())
    }
}

/// Failures recorded in full; further failures are counted in `Report::more`.
pub const MAX_RECORDED: usize = 20;

impl Circuit {
    /// Check `trace` against every constraint on every row, as the compiled
    /// description defines them (selectors exact, `next` wrapping at the
    /// last row), every copy link and every Poseidon2 block.
    pub fn check(&self, trace: &Trace) -> Report {
        let rows = self.rows.count();
        let mut rep = Report::default();
        let push = |rep: &mut Report, f: Failure| {
            if rep.failures.len() < MAX_RECORDED {
                rep.failures.push(f);
            } else {
                rep.more += 1;
            }
        };
        // Unassigned cells make every check meaningless: report them first.
        for (i, c) in trace.cols.iter().enumerate() {
            if let Some(r) = c.iter().take(rows).position(|v| v.is_none()) {
                push(&mut rep, Failure { name: format!("column `{}` is not assigned", self.columns[i]), location: String::new(), row: r, left: 0, right: 0, values: vec![] });
            }
        }
        for (i, p) in trace.publics.iter().enumerate() {
            match p {
                None => push(&mut rep, Failure { name: format!("public input `{}` is not assigned", self.publics[i]), location: String::new(), row: 0, left: 0, right: 0, values: vec![] }),
                Some(v) if self.pub_types[i] == 1 && *v > 1 => push(
                    &mut rep,
                    Failure {
                        name: format!("public bit `{}` must be 0 or 1", self.publics[i]),
                        location: String::new(),
                        row: 0,
                        left: *v,
                        right: 1,
                        values: vec![(self.publics[i].clone(), *v)],
                    },
                ),
                _ => {}
            }
        }
        if !rep.ok() {
            return rep;
        }
        let low = self.lowered();
        let rv = self.row_verdicts(&low, trace);
        for (row, fails) in rv.into_iter().enumerate() {
            for k in fails {
                let c = &self.constraints[k];
                let lc = &low.cons[k];
                let (l, r) = self.eval_pair(&low, trace, row, lc.lhs, lc.rhs);
                let mut roots = vec![lc.lhs, lc.rhs];
                roots.extend(lc.sel);
                let values = self.leaf_values(&low, trace, row, &roots);
                push(&mut rep, Failure { name: c.name.clone(), location: c.origin.clone().unwrap_or_else(|| loc(c.location)), row, left: l, right: r, values });
            }
        }
        // Poseidon2 blocks.
        for (k, u) in self.poseidon.iter().enumerate() {
            for row in 0..rows {
                if let Some(msg) = self.pos2_row(&low, trace, k, row) {
                    push(&mut rep, Failure { name: format!("{}: {msg}", u.name), location: loc(u.location), row, left: 0, right: 0, values: vec![] });
                }
            }
        }
        // DOTS block contractions (`bind_blocks`).
        for (k, db) in self.dot_blocks.iter().enumerate() {
            let mut gate_bad = false;
            for t in &db.terms {
                if let Some((gp, _)) = t.gate {
                    let pv = trace.publics[gp.index()].unwrap_or(0);
                    if pv > 1 {
                        push(
                            &mut rep,
                            Failure {
                                name: format!("{}: gate public input `{}` must be 0 or 1", db.name, self.publics[gp.index()]),
                                location: loc(db.location),
                                row: 0,
                                left: pv,
                                right: 1,
                                values: vec![(self.publics[gp.index()].clone(), pv)],
                            },
                        );
                        gate_bad = true;
                    }
                }
            }
            if gate_bad {
                continue;
            }
            for row in 0..rows {
                if let Some((j, lhs, rhs, tag)) = self.dot_block_row(&low, trace, k, row) {
                    let fname = match tag {
                        Some(t) => format!("{}[{j}] ({t})", db.name),
                        None => format!("{}[{j}]", db.name),
                    };
                    push(
                        &mut rep,
                        Failure {
                            name: fname,
                            location: loc(db.location),
                            row,
                            left: lhs,
                            right: rhs,
                            values: vec![],
                        },
                    );
                }
            }
        }
        // Copy links.
        for l in &self.copies {
            let a = trace.get(l.from.col, l.from.row).unwrap_or(0);
            let b = trace.get(l.to.col, l.to.row).unwrap_or(0);
            if a != b {
                push(
                    &mut rep,
                    Failure {
                        name: l.name.clone(),
                        location: loc(l.location),
                        row: l.to.row,
                        left: a,
                        right: b,
                        values: vec![
                            (format!("{}[{}]", self.columns[l.from.col.index()], l.from.row), a),
                            (format!("{}[{}]", self.columns[l.to.col.index()], l.to.row), b),
                        ],
                    },
                );
            }
        }
        // Tuple copy links.
        for l in &self.copy_tuples {
            if let Some((gate_pub, polarity)) = l.gate {
                let pv = trace.publics[gate_pub.index()].unwrap_or(0);
                if pv > 1 {
                    push(
                        &mut rep,
                        Failure {
                            name: format!("{}: gate public input `{}` must be 0 or 1", l.name, self.publics[gate_pub.index()]),
                            location: loc(l.location),
                            row: l.to_row,
                            left: pv,
                            right: 1,
                            values: vec![(self.publics[gate_pub.index()].clone(), pv)],
                        },
                    );
                    continue;
                }
                if (pv == 1) != polarity {
                    continue;
                }
            }
            for (&fc, &tc) in l.from_cols.iter().zip(l.to_cols.iter()) {
                let a = trace.get(fc, l.from_row).unwrap_or(0);
                let b = trace.get(tc, l.to_row).unwrap_or(0);
                if a != b {
                    push(
                        &mut rep,
                        Failure {
                            name: l.name.clone(),
                            location: loc(l.location),
                            row: l.to_row,
                            left: a,
                            right: b,
                            values: vec![
                                (format!("{}[{}]", self.columns[fc.index()], l.from_row), a),
                                (format!("{}[{}]", self.columns[tc.index()], l.to_row), b),
                            ],
                        },
                    );
                }
            }
        }
        rep
    }

    /// Per row: does every constraint and every Poseidon2 block hold there?
    /// (Copy links are properties of the whole trace; see `check`.)
    pub fn check_rows(&self, trace: &Trace) -> Vec<bool> {
        let low = self.lowered();
        let mut ok: Vec<bool> = self.row_verdicts(&low, trace).iter().map(|f| f.is_empty()).collect();
        for k in 0..self.poseidon.len() {
            for (row, o) in ok.iter_mut().enumerate() {
                if *o && self.pos2_row(&low, trace, k, row).is_some() {
                    *o = false;
                }
            }
        }
        for k in 0..self.dot_blocks.len() {
            for (row, o) in ok.iter_mut().enumerate() {
                if *o && self.dot_block_row(&low, trace, k, row).is_some() {
                    *o = false;
                }
            }
        }
        ok
    }

    /// For every row, the indices of the constraints that fail there
    /// (selector nonzero and the two sides different).
    pub(crate) fn row_verdicts(&self, low: &crate::native::Lowered, trace: &Trace) -> Vec<Vec<usize>> {
        let rows = self.rows.count();
        let cols = &trace.cols;
        let pubs = &trace.publics;
        let mut out = vec![Vec::new(); rows];
        let mut memo = vec![None; low.dag.nodes.len()];
        for row in 0..rows {
            memo.iter_mut().for_each(|m| *m = None);
            let cell = |c: u32, nx: bool| {
                if !nx {
                    cols[c as usize][row].unwrap_or(0)
                } else if self.masked && row + 1 == rows {
                    cols[c as usize].get(row + 1).and_then(|v| *v).unwrap_or(0)
                } else {
                    cols[c as usize][(row + 1) % rows].unwrap_or(0)
                }
            };
            let public = |p: u32| pubs[p as usize].unwrap_or(0);
            for (k, c) in low.cons.iter().enumerate() {
                if let Some(s) = c.sel {
                    if low.dag.eval(s, row, &cell, &public, &mut memo) == 0 {
                        continue;
                    }
                }
                let l = low.dag.eval(c.lhs, row, &cell, &public, &mut memo);
                let r = low.dag.eval(c.rhs, row, &cell, &public, &mut memo);
                if l != r {
                    out[row].push(k);
                }
            }
        }
        out
    }

    fn eval_pair(&self, low: &crate::native::Lowered, trace: &Trace, row: usize, a: u32, b: u32) -> (u32, u32) {
        let rows = self.rows.count();
        let mut memo = vec![None; low.dag.nodes.len()];
        let cell = |c: u32, nx: bool| trace.cols[c as usize][if nx { (row + 1) % rows } else { row }].unwrap_or(0);
        let public = |p: u32| trace.publics[p as usize].unwrap_or(0);
        (low.dag.eval(a, row, &cell, &public, &mut memo), low.dag.eval(b, row, &cell, &public, &mut memo))
    }

    fn leaf_values(&self, low: &crate::native::Lowered, trace: &Trace, row: usize, roots: &[u32]) -> Vec<(String, u32)> {
        use crate::dag::D;
        let rows = self.rows.count();
        low.leaves(roots)
            .into_iter()
            .map(|d| match d {
                D::Cell(c, 0) => (self.columns[c as usize].clone(), trace.cols[c as usize][row].unwrap_or(0)),
                D::Cell(c, _) => (format!("{}.next", self.columns[c as usize]), trace.cols[c as usize][(row + 1) % rows].unwrap_or(0)),
                D::Public(p) => (self.publics[p as usize].clone(), trace.publics[p as usize].unwrap_or(0)),
                _ => unreachable!(),
            })
            .collect()
    }

    /// The `POS2` verdict of use `k` at `row`: `None` when its lanes vanish.
    pub(crate) fn pos2_row(&self, low: &crate::native::Lowered, trace: &Trace, k: usize, row: usize) -> Option<String> {
        let rows = self.rows.count();
        let u = &self.poseidon[k];
        let l = row % 16;
        let get = |c: crate::expr::Column, r: usize| trace.cols[c.index()][r % rows].unwrap_or(0);
        let mut memo = vec![None; low.dag.nodes.len()];
        let cell = |c: u32, nx: bool| trace.cols[c as usize][if nx { (row + 1) % rows } else { row }].unwrap_or(0);
        let public = |p: u32| trace.publics[p as usize].unwrap_or(0);
        if let Some(b) = low.pos[k].0 {
            if low.dag.eval(b, row, &cell, &public, &mut memo) == 0 {
                return None;
            }
        }
        let z: [u32; 24] = std::array::from_fn(|i| get(u.cols.state[i], row));
        let x: Vec<u32> = low.pos[k].1.iter().map(|&e| low.dag.eval(e, row, &cell, &public, &mut memo)).collect();
        let uu: [u32; 3] = std::array::from_fn(|j| get(u.cols.aux[j], row));
        let (want, res) = crate::native::pos2_step(l, &z, &x, &uu)?;
        for i in 0..24 {
            let got = get(u.cols.state[i], row + 1);
            if got != want[i] {
                return Some(format!("local row {l}: next-row state lane {i} is {got}, the permutation step gives {}", want[i]));
            }
        }
        for j in 0..3 {
            if res[j] != 0 {
                return Some(format!("local row {l}: partial-round witness {j} is off by {}", res[j]));
            }
        }
        None
    }

    /// First failing lane `(j, lhs, rhs, active_public_name)` of `bind_blocks` use `k` at `row`, if any.
    pub(crate) fn dot_block_row(&self, low: &crate::native::Lowered, trace: &Trace, k: usize, row: usize) -> Option<(usize, u32, u32, Option<String>)> {
        use crate::circuit::ScalarBlockDyn;
        use crate::dag::{addm, mulm};
        let rows = self.rows.count();
        let db = &self.dot_blocks[k];
        let ld = &low.dots[k];
        let mut memo = vec![None; low.dag.nodes.len()];
        let cell = |c: u32, nx: bool| trace.cols[c as usize][if nx { (row + 1) % rows } else { row }].unwrap_or(0);
        let public = |p: u32| trace.publics[p as usize].unwrap_or(0);
        if low.dag.eval(ld.local_sel, row, &cell, &public, &mut memo) == 0 {
            return None;
        }
        let width = db.cols.len();
        let mut s_open = 0u32;
        let mut acc = vec![0u32; width];
        let mut active_terms: Vec<usize> = Vec::new();
        for (ti, (t, &sel_node)) in db.terms.iter().zip(ld.sels.iter()).enumerate() {
            if let Some((gp, pol)) = t.gate {
                let pv = public(gp.index() as u32);
                if (pv == 1) != pol {
                    continue;
                }
            }
            let sv = low.dag.eval(sel_node, row, &cell, &public, &mut memo);
            if sv == 0 {
                continue;
            }
            active_terms.push(ti);
            s_open = addm(s_open, sv);
            match &t.block {
                ScalarBlockDyn::Publics(ps) => {
                    for j in 0..width {
                        acc[j] = addm(acc[j], mulm(sv, public(ps[j].index() as u32)));
                    }
                }
                ScalarBlockDyn::Constants(cs) => {
                    for j in 0..width {
                        acc[j] = addm(acc[j], mulm(sv, cs[j]));
                    }
                }
            }
        }
        for j in 0..width {
            let cv = low.dag.eval(ld.cols[j], row, &cell, &public, &mut memo);
            let lhs = mulm(s_open, cv);
            let rhs = acc[j];
            if lhs != rhs {
                let tag = if active_terms.len() == 1 {
                    match &db.terms[active_terms[0]].block {
                        ScalarBlockDyn::Publics(ps) => Some(self.publics[ps[j].index()].clone()),
                        ScalarBlockDyn::Constants(_) => None,
                    }
                } else {
                    None
                };
                return Some((j, lhs, rhs, tag));
            }
        }
        None
    }
}

/// `file:line`, with the file relative to its crate when the compiler
/// recorded an absolute path (a dependency outside the caller's workspace).
fn loc(l: &std::panic::Location<'_>) -> String {
    let f = l.file();
    let f = match f.rfind("/src/").or_else(|| f.rfind("/tests/")).or_else(|| f.rfind("/examples/")) {
        Some(i) if f.starts_with('/') => &f[i + 1..],
        _ => f,
    };
    format!("{f}:{}", l.line())
}
