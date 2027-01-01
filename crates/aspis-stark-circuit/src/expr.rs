//! Expressions over trace cells, public inputs, constants and row selectors.
//!
//! An [`Expr`] is an immutable tree shared by reference counting; cloning is
//! cheap. Arithmetic is exact in the Mersenne-31 field `M = Z/(2^31 - 1)`.
//! Constants are written as `u32` (reduced modulo `2^31 - 1`) and can appear
//! on either side of `+`, `-` and `*`.

use std::ops::{Add, Mul, Neg, Sub};
use std::sync::Arc;

/// The Mersenne-31 prime `2^31 - 1`.
pub const P: u32 = 0x7fff_ffff;

/// A named trace column of base-field (M31) values. `Copy`, so one column can
/// appear in many expressions. Created by [`crate::Circuit::column`].
#[derive(Clone, Copy, Debug)]
pub struct Column {
    pub(crate) id: u32,
}

impl Column {
    /// The column's index in the circuit (allocation order).
    pub fn index(self) -> usize {
        self.id as usize
    }
    /// The value of this column in the current row.
    pub fn cur(self) -> Expr {
        Expr::node(Node::Cell { col: self.id, next: false })
    }
    /// The value of this column in the next row. At the last row the next row
    /// is row 0 (the trace wraps); constraints that should not see the wrap
    /// belong under [`crate::Circuit::on_transition`].
    pub fn next(self) -> Expr {
        Expr::node(Node::Cell { col: self.id, next: true })
    }
    /// The constraint `self = rhs`.
    pub fn eq(self, rhs: impl Into<Expr>) -> Equation {
        self.cur().eq(rhs)
    }
    /// The cell of this column at a fixed row, for copy links.
    pub fn at(self, row: usize) -> Cell {
        Cell { col: self, row }
    }
}

// `PartialEq` is deliberately not implemented for `Column`, `PublicInput`
// or `Expr`, so that `a.eq(b)` always means the constraint `a = b`.

/// One cell of the trace: a column at a fixed row.
#[derive(Clone, Copy, Debug)]
pub struct Cell {
    pub col: Column,
    pub row: usize,
}

/// A public input: an M31 value handed to the verifier with the proof.
/// Created by [`crate::Circuit::public_input`] and friends.
#[derive(Clone, Copy, Debug)]
pub struct PublicInput {
    pub(crate) id: u32,
}

impl PublicInput {
    pub fn index(self) -> usize {
        self.id as usize
    }
    pub fn expr(self) -> Expr {
        Expr::node(Node::Public(self.id))
    }
}

/// Row selectors: each is 1 on the rows it names and 0 on every other row.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Selector {
    /// Row 0.
    First,
    /// Row `rows - 1`.
    Last,
    /// Every row except the last.
    Transition,
    /// One fixed row.
    Row(u32),
    /// Rows `r` with `r mod 2^k = residue` (`k <= 10`): periodic selectors.
    Periodic { log_period: u8, residue: u16 },
}

#[derive(Debug)]
pub(crate) enum Node {
    Const(u32),
    Cell { col: u32, next: bool },
    Public(u32),
    Sel(Selector),
    Add(Expr, Expr),
    Sub(Expr, Expr),
    Mul(Expr, Expr),
    Neg(Expr),
}

/// An expression. Build it from [`Column`]s, [`PublicInput`]s, `u32`
/// constants and selectors with `+`, `-`, `*` and unary `-`.
#[derive(Clone, Debug)]
pub struct Expr(pub(crate) Arc<Node>);

impl Expr {
    pub(crate) fn node(n: Node) -> Expr {
        Expr(Arc::new(n))
    }
    /// The constant `k mod (2^31 - 1)`.
    pub fn constant(k: u32) -> Expr {
        Expr::node(Node::Const(k % P))
    }
    pub fn zero() -> Expr {
        Expr::constant(0)
    }
    pub fn one() -> Expr {
        Expr::constant(1)
    }
    /// A row selector as an expression (1 on its rows, 0 elsewhere).
    pub fn selector(s: Selector) -> Expr {
        Expr::node(Node::Sel(s))
    }
    /// The constraint `self = rhs`.
    pub fn eq(self, rhs: impl Into<Expr>) -> Equation {
        Equation { lhs: self, rhs: rhs.into() }
    }
    /// `self^e` by repeated multiplication (the compiler squares).
    pub fn pow(self, e: u32) -> Expr {
        assert!(e >= 1, "pow: exponent must be at least 1");
        let mut acc = self.clone();
        for _ in 1..e {
            acc = acc * self.clone();
        }
        acc
    }
    /// The constraint `self * (self - 1) = 0`: `self` is 0 or 1.
    pub fn is_bool(self) -> Equation {
        (self.clone() * (self - 1u32)).eq(0u32)
    }
}

/// A constraint `lhs = rhs`, not yet attached to rows. Attach it with one of
/// the `Circuit::on_*` methods or [`crate::Circuit::when`].
#[derive(Clone, Debug)]
pub struct Equation {
    pub lhs: Expr,
    pub rhs: Expr,
}

impl From<Column> for Expr {
    fn from(c: Column) -> Expr {
        c.cur()
    }
}
impl From<&Column> for Expr {
    fn from(c: &Column) -> Expr {
        c.cur()
    }
}
impl From<PublicInput> for Expr {
    fn from(p: PublicInput) -> Expr {
        p.expr()
    }
}
impl From<u32> for Expr {
    fn from(k: u32) -> Expr {
        Expr::constant(k)
    }
}
impl From<&Expr> for Expr {
    fn from(e: &Expr) -> Expr {
        e.clone()
    }
}
impl From<Selector> for Expr {
    fn from(s: Selector) -> Expr {
        Expr::selector(s)
    }
}

macro_rules! binops {
    ($($t:ty),*) => {$(
        impl<R: Into<Expr>> Add<R> for $t {
            type Output = Expr;
            fn add(self, r: R) -> Expr { Expr::node(Node::Add(Expr::from(self), r.into())) }
        }
        impl<R: Into<Expr>> Sub<R> for $t {
            type Output = Expr;
            fn sub(self, r: R) -> Expr { Expr::node(Node::Sub(Expr::from(self), r.into())) }
        }
        impl<R: Into<Expr>> Mul<R> for $t {
            type Output = Expr;
            fn mul(self, r: R) -> Expr { Expr::node(Node::Mul(Expr::from(self), r.into())) }
        }
        impl Neg for $t {
            type Output = Expr;
            fn neg(self) -> Expr { Expr::node(Node::Neg(Expr::from(self))) }
        }
    )*};
}
binops!(Expr, &Expr, Column, PublicInput);

macro_rules! const_left {
    ($($t:ty),*) => {$(
        impl Add<$t> for u32 {
            type Output = Expr;
            fn add(self, r: $t) -> Expr { Expr::constant(self) + r }
        }
        impl Sub<$t> for u32 {
            type Output = Expr;
            fn sub(self, r: $t) -> Expr { Expr::constant(self) - r }
        }
        impl Mul<$t> for u32 {
            type Output = Expr;
            fn mul(self, r: $t) -> Expr { Expr::constant(self) * r }
        }
    )*};
}
const_left!(Expr, &Expr, Column, PublicInput);
