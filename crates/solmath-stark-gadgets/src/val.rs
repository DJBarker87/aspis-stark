//! Values that carry both a constraint expression and a native evaluation.
//!
//! A gadget that adds an auxiliary column (an inverse, the digits of a range
//! check) must compute that column's witness from the gadget's inputs. The
//! circuit API's witness closures read cells and named inputs, but cannot
//! evaluate an [`Expr`]; a [`Val`] therefore pairs the expression with a
//! function that computes its value at a given row. Arithmetic on `Val`s
//! builds both at once.

use solmath_stark_circuit::{Column, Expr, PublicInput, RowCtx};
use solmath_fields::M31;
use std::ops::{Add, Mul, Neg, Sub};
use std::sync::Arc;

/// Native evaluation of a value at a row.
pub type EvalFn = Arc<dyn Fn(&RowCtx, usize) -> u32 + Send + Sync>;

/// An expression together with its native value at every row.
#[derive(Clone)]
pub struct Val {
    expr: Expr,
    eval: EvalFn,
}

pub(crate) fn fadd(a: u32, b: u32) -> u32 {
    M31::reduce(a as u64 + b as u64).get()
}
pub(crate) fn fsub(a: u32, b: u32) -> u32 {
    M31::reduce(a as u64 + (solmath_stark_circuit::P - b % solmath_stark_circuit::P) as u64).get()
}
pub(crate) fn fmul(a: u32, b: u32) -> u32 {
    M31::reduce(a as u64 * b as u64).get()
}
pub(crate) fn finv(a: u32) -> u32 {
    M31::reduce(a as u64).try_inv().map_or(0, |x| x.get())
}

impl Val {
    /// A value from an expression and its evaluation function.
    pub fn new(expr: Expr, eval: impl Fn(&RowCtx, usize) -> u32 + Send + Sync + 'static) -> Val {
        Val { expr, eval: Arc::new(eval) }
    }
    /// The current-row value of a column. The column must be assigned before
    /// the gadget's own witness rules run (columns assigned by earlier
    /// `Circuit::assign` calls, or filled by transition constraints).
    pub fn col(c: Column) -> Val {
        Val::new(c.cur(), move |ctx, row| ctx.get(c, row))
    }
    /// The constant `k mod (2^31 - 1)`.
    pub fn constant(k: u32) -> Val {
        let k = k % solmath_stark_circuit::P;
        Val::new(Expr::constant(k), move |_, _| k)
    }
    /// A public input, evaluated from the named input supplied to witness
    /// generation (`Inputs::set(name, ..)`).
    pub fn public(p: PublicInput, name: &str) -> Val {
        let name = name.to_string();
        Val::new(p.expr(), move |ctx, _| ctx.input(&name))
    }
    /// The constraint expression.
    pub fn expr(&self) -> Expr {
        self.expr.clone()
    }
    /// The native value at `row`.
    pub fn value(&self, ctx: &RowCtx, row: usize) -> u32 {
        (self.eval)(ctx, row)
    }
    /// The evaluation function.
    pub fn eval_fn(&self) -> EvalFn {
        self.eval.clone()
    }
}

impl From<Column> for Val {
    fn from(c: Column) -> Val {
        Val::col(c)
    }
}
impl From<u32> for Val {
    fn from(k: u32) -> Val {
        Val::constant(k)
    }
}
impl From<&Val> for Val {
    fn from(v: &Val) -> Val {
        v.clone()
    }
}

macro_rules! val_ops {
    ($t:ty) => {
        impl<R: Into<Val>> Add<R> for $t {
            type Output = Val;
            fn add(self, r: R) -> Val {
                let (a, b): (Val, Val) = (self.into(), r.into());
                let (fa, fb) = (a.eval.clone(), b.eval.clone());
                Val::new(a.expr + b.expr, move |c, r| fadd(fa(c, r), fb(c, r)))
            }
        }
        impl<R: Into<Val>> Sub<R> for $t {
            type Output = Val;
            fn sub(self, r: R) -> Val {
                let (a, b): (Val, Val) = (self.into(), r.into());
                let (fa, fb) = (a.eval.clone(), b.eval.clone());
                Val::new(a.expr - b.expr, move |c, r| fsub(fa(c, r), fb(c, r)))
            }
        }
        impl<R: Into<Val>> Mul<R> for $t {
            type Output = Val;
            fn mul(self, r: R) -> Val {
                let (a, b): (Val, Val) = (self.into(), r.into());
                let (fa, fb) = (a.eval.clone(), b.eval.clone());
                Val::new(a.expr * b.expr, move |c, r| fmul(fa(c, r), fb(c, r)))
            }
        }
        impl Neg for $t {
            type Output = Val;
            fn neg(self) -> Val {
                let a: Val = self.into();
                let fa = a.eval.clone();
                Val::new(-a.expr, move |c, r| fsub(0, fa(c, r)))
            }
        }
    };
}
val_ops!(Val);
val_ops!(&Val);

impl Add<Val> for u32 {
    type Output = Val;
    fn add(self, r: Val) -> Val {
        Val::constant(self) + r
    }
}
impl Sub<Val> for u32 {
    type Output = Val;
    fn sub(self, r: Val) -> Val {
        Val::constant(self) - r
    }
}
impl Mul<Val> for u32 {
    type Output = Val;
    fn mul(self, r: Val) -> Val {
        Val::constant(self) * r
    }
}
