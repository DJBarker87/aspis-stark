//! Witness generation from the circuit: the trace is produced by the same
//! definition as the constraints.
//!
//! Values come from three sources, applied row by row in this order:
//!
//! 1. `Circuit::assign` closures, in the order they were added;
//! 2. boundary constraints of the form `column = expression` on the first
//!    row (or on a fixed row) whose right side is already known;
//! 3. transition constraints of the form `column.next = expression` whose
//!    right side reads only the current row, which fill the next row.
//!
//! A public input that appears as `public = expression` or `column = public`
//! in a last-row or fixed-row constraint, and that the caller did not supply,
//! is computed from the trace. Cells that no source reaches are an error
//! naming the column and row.

use crate::circuit::Circuit;
use crate::expr::Column;
use std::collections::BTreeMap;

pub(crate) enum WitnessRule {
    Assign { col: Column, f: Box<dyn Fn(&RowCtx) -> u32> },
    Input { name: String },
    Poseidon2 { cols: crate::circuit::Poseidon2Columns, input: Box<dyn Fn(&RowCtx) -> [u32; 24]> },
}

/// What an `assign` closure sees.
pub struct RowCtx<'a> {
    pub(crate) row: usize,
    pub(crate) trace: &'a Trace,
    pub(crate) inputs: &'a Inputs,
}

impl RowCtx<'_> {
    /// The row being filled.
    pub fn row(&self) -> usize {
        self.row
    }
    /// A value already assigned at `row` (panics if not yet assigned).
    pub fn get(&self, col: Column, row: usize) -> u32 {
        self.trace.get(col, row).unwrap_or_else(|| panic!("column {} row {row} read before it was assigned", col.index()))
    }
    /// `col` at the current row.
    pub fn cur(&self, col: Column) -> u32 {
        self.get(col, self.row)
    }
    /// `col` at the previous row (panics at row 0).
    pub fn prev(&self, col: Column) -> u32 {
        self.get(col, self.row - 1)
    }
    /// A named input (public or private).
    pub fn input(&self, name: &str) -> u32 {
        *self.inputs.0.get(name).unwrap_or_else(|| panic!("input `{name}` not supplied"))
    }
    /// A named vector input (for example a Merkle path).
    pub fn input_vec(&self, name: &str) -> &[u32] {
        self.inputs.1.get(name).unwrap_or_else(|| panic!("input `{name}` not supplied"))
    }
}

/// Named inputs to witness generation: public inputs by name, private scalar
/// and vector inputs by name.
#[derive(Clone, Debug, Default)]
pub struct Inputs(pub BTreeMap<String, u32>, pub BTreeMap<String, Vec<u32>>);

impl Inputs {
    pub fn new() -> Inputs {
        Inputs::default()
    }
    pub fn set(mut self, name: &str, v: u32) -> Inputs {
        self.0.insert(name.to_string(), v % crate::expr::P);
        self
    }
    pub fn set_vec(mut self, name: &str, v: Vec<u32>) -> Inputs {
        self.1.insert(name.to_string(), v.into_iter().map(|x| x % crate::expr::P).collect());
        self
    }
}

/// A filled (or partly filled) trace: one column of M31 values per circuit
/// column, and the public-input values.
#[derive(Clone, Debug)]
pub struct Trace {
    pub(crate) cols: Vec<Vec<Option<u32>>>,
    pub(crate) publics: Vec<Option<u32>>,
}

impl Trace {
    /// An empty trace for `c`.
    pub fn empty(c: &Circuit) -> Trace {
        Trace { cols: vec![vec![None; c.rows().count()]; c.column_names().len()], publics: vec![None; c.public_names().len()] }
    }
    pub fn rows(&self) -> usize {
        self.cols.first().map_or(0, |c| c.len())
    }
    pub fn get(&self, col: Column, row: usize) -> Option<u32> {
        self.cols[col.index()][row]
    }
    pub fn set(&mut self, col: Column, row: usize, v: u32) {
        self.cols[col.index()][row] = Some(v % crate::expr::P);
    }
    pub fn public(&self, p: crate::expr::PublicInput) -> Option<u32> {
        self.publics[p.index()]
    }
    pub fn set_public(&mut self, p: crate::expr::PublicInput, v: u32) {
        self.publics[p.index()] = Some(v % crate::expr::P);
    }
    /// The columns as canonical `u32` (column-major), if every cell is set.
    pub fn columns(&self) -> Option<Vec<Vec<u32>>> {
        self.cols.iter().map(|c| c.iter().copied().collect::<Option<Vec<u32>>>()).collect()
    }
    /// The public inputs in declaration order, if every one is set.
    pub fn public_values(&self) -> Option<Vec<u32>> {
        self.publics.iter().copied().collect()
    }
}

/// Why witness generation stopped.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum WitnessError {
    /// No rule reaches this cell.
    Unassigned { column: String, row: usize },
    /// A public input was neither supplied nor derivable.
    MissingPublic(String),
    /// An input that a rule reads was not supplied.
    MissingInput(String),
}

/// The sixteen state rows and the partial-round witness rows of one
/// Poseidon2 block whose local row 0 holds `state` and whose input lanes
/// receive `absorb` (AIR-FORMAT.md section 4.7): local rows 1 to 11 are the
/// states after each row's rounds, rows 12 to 15 repeat the output (row 11),
/// and the witness columns carry the partial-round values on rows 2 to 5.
pub fn poseidon2_block_rows(state: &[u32; 24], absorb: &[u32]) -> ([[u32; 24]; 16], [[u32; 3]; 16]) {
    crate::native::pos2_block(state, absorb)
}

/// The Poseidon2-24 permutation (Plonky3's width-24 Mersenne-31 constants).
pub fn poseidon2_permute(state: &[u32; 24]) -> [u32; 24] {
    crate::native::pos2_block(state, &[]).0[11]
}

struct Rule {
    /// Target column, current (false) or next (true) row.
    col: Column,
    next: bool,
    /// Node giving the value, and the rows where the rule applies.
    val: u32,
    rows: RuleRows,
}

#[derive(Clone)]
enum RuleRows {
    Row(usize),
    Transition,
}

impl Circuit {
    /// Generate the trace and public inputs from `inputs` by the rules in
    /// the module documentation.
    pub fn witness(&self, inputs: &Inputs) -> Result<Trace, WitnessError> {
        use crate::dag::{Sel, D};
        let low = self.lowered();
        let dag = &low.dag;
        let nrows = self.rows.count();
        let mut tr = Trace::empty(self);
        for (i, name) in self.publics.iter().enumerate() {
            if let Some(v) = inputs.0.get(name) {
                tr.publics[i] = Some(*v);
            }
        }
        for r in &self.witness {
            if let WitnessRule::Input { name } = r {
                if !inputs.0.contains_key(name) && !inputs.1.contains_key(name) {
                    return Err(WitnessError::MissingInput(name.clone()));
                }
            }
        }
        let assigned: Vec<usize> = self
            .witness
            .iter()
            .flat_map(|r| match r {
                WitnessRule::Assign { col, .. } => vec![col.index()],
                WitnessRule::Poseidon2 { cols, .. } => cols.state.iter().chain(cols.aux.iter()).map(|c| c.index()).collect(),
                _ => vec![],
            })
            .collect();
        // Derivation rules from constraints of the form `cell = expression`.
        let last = nrows - 1;
        let mut rules: Vec<Rule> = Vec::new();
        let mut pub_rules: Vec<(u32, u32, usize)> = Vec::new();
        let reads_next = |root: u32| low.leaves(&[root]).iter().any(|d| matches!(d, D::Cell(_, 1)));
        for c in &low.cons {
            let rows = match c.sel.map(|s| dag.nodes[s as usize]) {
                Some(D::Sel(Sel::Row(r))) => Some(RuleRows::Row(r as usize)),
                Some(D::Sub(a, b)) if dag.konst(a) == Some(1) && dag.nodes[b as usize] == D::Sel(Sel::Row(last as u32)) => Some(RuleRows::Transition),
                _ => None,
            };
            let Some(rows) = rows else { continue };
            for (t, v) in [(c.lhs, c.rhs), (c.rhs, c.lhs)] {
                match (dag.nodes[t as usize], &rows) {
                    (D::Cell(col, nx), _) if !assigned.contains(&(col as usize)) => {
                        let ok = match &rows {
                            RuleRows::Row(_) => nx == 0 && !reads_next(v),
                            RuleRows::Transition => nx == 1 && !reads_next(v),
                        };
                        if ok {
                            rules.push(Rule { col: Column { id: col }, next: nx == 1, val: v, rows: rows.clone() });
                        }
                    }
                    (D::Public(p), RuleRows::Row(r)) if tr.publics[p as usize].is_none() && !reads_next(v) => {
                        pub_rules.push((p, v, *r));
                    }
                    _ => {}
                }
            }
        }
        let eval = |tr: &Trace, node: u32, row: usize| -> Option<u32> {
            for d in low.leaves(&[node]) {
                match d {
                    D::Cell(c, nx) => {
                        let rr = if nx == 1 { (row + 1) % nrows } else { row };
                        tr.cols[c as usize][rr]?;
                    }
                    D::Public(p) => {
                        tr.publics[p as usize]?;
                    }
                    _ => {}
                }
            }
            let mut memo = vec![None; dag.nodes.len()];
            Some(dag.eval(
                node,
                row,
                &|c, nx| tr.cols[c as usize][if nx { (row + 1) % nrows } else { row }].unwrap(),
                &|p| tr.publics[p as usize].unwrap(),
                &mut memo,
            ))
        };
        let boundary = |tr: &mut Trace, row: usize| loop {
            let mut progress = false;
            for r in &rules {
                if let RuleRows::Row(rr) = r.rows {
                    if rr == row && tr.cols[r.col.index()][row].is_none() {
                        if let Some(v) = eval(tr, r.val, row) {
                            tr.cols[r.col.index()][row] = Some(v);
                            progress = true;
                        }
                    }
                }
            }
            if !progress {
                break;
            }
        };
        for row in 0..nrows {
            boundary(&mut tr, row);
            for w in &self.witness {
                match w {
                    WitnessRule::Assign { col, f } => {
                        if tr.cols[col.index()][row].is_none() {
                            let v = f(&RowCtx { row, trace: &tr, inputs });
                            tr.cols[col.index()][row] = Some(v % crate::expr::P);
                        }
                    }
                    WitnessRule::Poseidon2 { cols, input } if row % 16 == 0 && row + 16 <= nrows => {
                        let z = input(&RowCtx { row, trace: &tr, inputs });
                        let z: [u32; 24] = std::array::from_fn(|i| z[i] % crate::expr::P);
                        let absorb: Vec<u32> = match self.poseidon.iter().position(|u| u.cols.state[0].index() == cols.state[0].index()) {
                            Some(k) => {
                                let mut t2 = tr.clone();
                                for i in 0..24 {
                                    t2.cols[cols.state[i].index()][row] = Some(z[i]);
                                }
                                let mut v = Vec::new();
                                for &e in &low.pos[k].1 {
                                    match eval(&t2, e, row) {
                                        Some(x) => v.push(x),
                                        None => {
                                            return Err(WitnessError::Unassigned { column: "Poseidon2 absorbed value".into(), row });
                                        }
                                    }
                                }
                                v
                            }
                            None => vec![],
                        };
                        let (st, aux) = poseidon2_block_rows(&z, &absorb);
                        for l in 0..16 {
                            for i in 0..24 {
                                tr.cols[cols.state[i].index()][row + l] = Some(st[l][i]);
                            }
                            for j in 0..3 {
                                tr.cols[cols.aux[j].index()][row + l] = Some(aux[l][j]);
                            }
                        }
                    }
                    _ => {}
                }
            }
            boundary(&mut tr, row);
            if row + 1 < nrows {
                for r in &rules {
                    if let RuleRows::Transition = r.rows {
                        if r.next && tr.cols[r.col.index()][row + 1].is_none() {
                            if let Some(v) = eval(&tr, r.val, row) {
                                tr.cols[r.col.index()][row + 1] = Some(v);
                            }
                        }
                    }
                }
            }
        }
        for &(p, v, r) in &pub_rules {
            if tr.publics[p as usize].is_none() {
                if let Some(x) = eval(&tr, v, r) {
                    tr.publics[p as usize] = Some(x);
                }
            }
        }
        for (i, c) in tr.cols.iter().enumerate() {
            if let Some(row) = c.iter().position(|v| v.is_none()) {
                return Err(WitnessError::Unassigned { column: self.columns[i].clone(), row });
            }
        }
        if let Some(p) = tr.publics.iter().position(|v| v.is_none()) {
            return Err(WitnessError::MissingPublic(self.publics[p].clone()));
        }
        Ok(tr)
    }

    /// Fill a Poseidon2 block region: at local row 0 of every sixteen-row
    /// block, `input` gives the block's input state; the sixteen rows of
    /// state and witness columns follow from the permutation (with the
    /// absorbed values of the matching `Circuit::poseidon2` use).
    pub fn assign_poseidon2(&mut self, cols: crate::circuit::Poseidon2Columns, input: impl Fn(&RowCtx) -> [u32; 24] + 'static) {
        self.witness.push(WitnessRule::Poseidon2 { cols, input: Box::new(input) });
    }
}

impl std::fmt::Display for WitnessError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            WitnessError::Unassigned { column, row } => write!(f, "no witness rule gives column `{column}` at row {row}"),
            WitnessError::MissingPublic(p) => write!(f, "public input `{p}` was not supplied and no constraint determines it"),
            WitnessError::MissingInput(p) => write!(f, "input `{p}` was not supplied"),
        }
    }
}
