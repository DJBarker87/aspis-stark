//! Hash-consed expression DAG: common subexpressions share one node, and
//! constants are folded when the DAG is built.

use crate::expr::{Expr, Node, Selector, P};
use std::collections::HashMap;

/// A row selector after normalisation: a single row, a residue class of
/// the low `k` bits of the row index, or `1 - x[bit]` (prefix bit zero).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub enum Sel {
    Row(u32),
    Periodic { k: u8, residue: u16 },
    BitZero(u8),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum D {
    Const(u32),
    /// Column, and 0 for the current row or 1 for the next row.
    Cell(u32, u8),
    Public(u32),
    Sel(Sel),
    Add(u32, u32),
    Sub(u32, u32),
    Mul(u32, u32),
}

pub fn addm(a: u32, b: u32) -> u32 {
    ((a as u64 + b as u64) % P as u64) as u32
}
pub fn subm(a: u32, b: u32) -> u32 {
    ((a as u64 + P as u64 - b as u64) % P as u64) as u32
}
pub fn mulm(a: u32, b: u32) -> u32 {
    ((a as u64 * b as u64) % P as u64) as u32
}

#[derive(Default)]
pub struct Dag {
    pub nodes: Vec<D>,
    map: HashMap<D, u32>,
    memo: HashMap<usize, u32>,
    /// Compiled trace `log_rows` (used for `SELPROD` bit indices and next-row degree).
    pub log_rows: u8,
    /// Active circuit `log_rows` (used for `Selector::Last` and `Selector::Transition`).
    pub active_log: u8,
    pub logical_rows: u32,
}

impl Dag {
    pub fn new(log_rows: u8) -> Dag {
        Dag { log_rows, active_log: log_rows, logical_rows: 1 << log_rows, ..Default::default() }
    }

    pub fn new_with_active(active_log: u8, log_rows: u8) -> Dag {
        Dag { log_rows, active_log, logical_rows: 1 << active_log, ..Default::default() }
    }

    pub fn bit_zero(&mut self, bit: u8) -> u32 {
        self.intern(D::Sel(Sel::BitZero(bit)))
    }

    fn intern(&mut self, d: D) -> u32 {
        if let Some(&i) = self.map.get(&d) {
            return i;
        }
        let i = self.nodes.len() as u32;
        self.nodes.push(d);
        self.map.insert(d, i);
        i
    }

    pub fn konst(&self, i: u32) -> Option<u32> {
        match self.nodes[i as usize] {
            D::Const(k) => Some(k),
            _ => None,
        }
    }

    pub fn c(&mut self, k: u32) -> u32 {
        self.intern(D::Const(k % P))
    }

    pub fn add(&mut self, a: u32, b: u32) -> u32 {
        match (self.konst(a), self.konst(b)) {
            (Some(x), Some(y)) => self.c(addm(x, y)),
            (Some(0), _) => b,
            (_, Some(0)) => a,
            _ => {
                let (a, b) = if a <= b { (a, b) } else { (b, a) };
                self.intern(D::Add(a, b))
            }
        }
    }

    pub fn sub(&mut self, a: u32, b: u32) -> u32 {
        if a == b {
            return self.c(0);
        }
        match (self.konst(a), self.konst(b)) {
            (Some(x), Some(y)) => self.c(subm(x, y)),
            (_, Some(0)) => a,
            _ => self.intern(D::Sub(a, b)),
        }
    }

    pub fn mul(&mut self, a: u32, b: u32) -> u32 {
        match (self.konst(a), self.konst(b)) {
            (Some(x), Some(y)) => self.c(mulm(x, y)),
            (Some(0), _) | (_, Some(0)) => self.c(0),
            (Some(1), _) => b,
            (_, Some(1)) => a,
            _ => {
                let (a, b) = if a <= b { (a, b) } else { (b, a) };
                self.intern(D::Mul(a, b))
            }
        }
    }

    pub fn cell(&mut self, col: u32, next: bool) -> u32 {
        self.intern(D::Cell(col, next as u8))
    }

    pub fn public(&mut self, p: u32) -> u32 {
        self.intern(D::Public(p))
    }

    pub fn sel(&mut self, s: Selector) -> u32 {
        let n = self.active_log;
        let last = self.logical_rows - 1;
        match s {
            Selector::First => self.intern(D::Sel(Sel::Row(0))),
            Selector::Last => self.intern(D::Sel(Sel::Row(last))),
            Selector::Row(r) => self.intern(D::Sel(Sel::Row(r))),
            Selector::Transition => {
                let l = self.intern(D::Sel(Sel::Row(last)));
                let one = self.c(1);
                self.sub(one, l)
            }
            Selector::Periodic { log_period, residue } => {
                if residue as u32 >= self.logical_rows {
                    self.c(0)
                } else if log_period >= n {
                    self.intern(D::Sel(Sel::Row(residue as u32)))
                } else {
                    self.intern(D::Sel(Sel::Periodic { k: log_period, residue }))
                }
            }
        }
    }

    /// Lower an expression tree (shared subtrees are lowered once).
    pub fn lower(&mut self, e: &Expr) -> u32 {
        let key = std::sync::Arc::as_ptr(&e.0) as usize;
        if let Some(&i) = self.memo.get(&key) {
            return i;
        }
        let i = match &*e.0 {
            Node::Const(k) => self.c(*k),
            Node::Cell { col, next } => self.cell(*col, *next),
            Node::Public(p) => self.public(*p),
            Node::Sel(s) => self.sel(*s),
            Node::Add(a, b) => {
                let (x, y) = (self.lower(a), self.lower(b));
                self.add(x, y)
            }
            Node::Sub(a, b) => {
                let (x, y) = (self.lower(a), self.lower(b));
                self.sub(x, y)
            }
            Node::Mul(a, b) => {
                let (x, y) = (self.lower(a), self.lower(b));
                self.mul(x, y)
            }
            Node::Neg(a) => {
                let x = self.lower(a);
                let z = self.c(0);
                self.sub(z, x)
            }
        };
        // Keep the Arc alive for the memo key's lifetime: the caller holds
        // the expression for the whole compilation.
        self.memo.insert(key, i);
        i
    }

    /// Scalar degree bound used in error messages: a current-row cell has
    /// degree 1, a next-row cell degree `n` (the successor opening's degree
    /// in the last coordinate), a selector degree 1.
    pub fn degree(&self, i: u32, memo: &mut HashMap<u32, u32>) -> u32 {
        if let Some(&d) = memo.get(&i) {
            return d;
        }
        let d = match self.nodes[i as usize] {
            D::Const(_) | D::Public(_) => 0,
            D::Cell(_, 0) => 1,
            D::Cell(_, _) => self.log_rows as u32,
            D::Sel(_) => 1,
            D::Add(a, b) | D::Sub(a, b) => self.degree(a, memo).max(self.degree(b, memo)),
            D::Mul(a, b) => self.degree(a, memo) + self.degree(b, memo),
        };
        memo.insert(i, d);
        d
    }

    /// Evaluate node `i` at one row. `cell(col, next)` and `public(p)` give
    /// the leaves; selectors are evaluated exactly (1 on their rows).
    pub fn eval(&self, i: u32, row: usize, cell: &dyn Fn(u32, bool) -> u32, public: &dyn Fn(u32) -> u32, memo: &mut Vec<Option<u32>>) -> u32 {
        if let Some(v) = memo[i as usize] {
            return v;
        }
        let v = match self.nodes[i as usize] {
            D::Const(k) => k,
            D::Cell(c, nx) => cell(c, nx == 1),
            D::Public(p) => public(p),
            D::Sel(Sel::Row(r)) => (row == r as usize) as u32,
            D::Sel(Sel::Periodic { k, residue }) => (row & ((1usize << k) - 1) == residue as usize) as u32,
            D::Sel(Sel::BitZero(bit)) => (((row >> (self.log_rows as usize - 1 - bit as usize)) & 1) == 0) as u32,
            D::Add(a, b) => addm(self.eval(a, row, cell, public, memo), self.eval(b, row, cell, public, memo)),
            D::Sub(a, b) => subm(self.eval(a, row, cell, public, memo), self.eval(b, row, cell, public, memo)),
            D::Mul(a, b) => mulm(self.eval(a, row, cell, public, memo), self.eval(b, row, cell, public, memo)),
        };
        memo[i as usize] = Some(v);
        v
    }
}
