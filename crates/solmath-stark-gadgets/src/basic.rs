//! Row-wise gadgets: booleans, selection, zero and equality tests,
//! conditional equality, range checks and comparison.
//!
//! Each gadget applies its constraints on the rows named by an [`On`]
//! argument, evaluated row by row. Degrees below are the degree of the
//! constraint polynomial in the trace cells; an `On::Row` or `On::When`
//! selector multiplies it by one more factor (degree 1 for a row selector, the
//! selector expression's degree otherwise). Every auxiliary column is assigned
//! on every row from the native value of the inputs, so the gadget's witness
//! is complete even on rows where its constraints do not apply.

use crate::val::{finv, Val};
use solmath_stark_circuit::{Circuit, ConstraintMut, Equation, Expr};

/// The rows on which a gadget's constraints hold.
#[derive(Clone, Debug)]
pub enum On {
    /// Every row (no selector factor).
    EveryRow,
    /// One fixed row (a row selector, degree 1).
    Row(usize),
    /// The rows where the expression is nonzero; the compiled constraint is
    /// `sel * (lhs - rhs)`.
    When(Expr),
}

impl On {
    /// Attach `eq` to the rows named by `self`.
    #[track_caller]
    pub fn add<'a>(&self, c: &'a mut Circuit, eq: Equation) -> ConstraintMut<'a> {
        match self {
            On::EveryRow => c.on_every_row(eq),
            On::Row(r) => c.on_row(*r, eq),
            On::When(s) => c.when(s.clone(), eq),
        }
    }
    /// Whether a selector factor is present (adds one to the degree).
    pub fn extra_degree(&self) -> u32 {
        match self {
            On::EveryRow => 0,
            _ => 1,
        }
    }
}

/// `x` is 0 or 1.
///
/// Constraint: `x * (x - 1) = 0` (named `"{name}: boolean"`). Columns: 0.
/// Degree: 2 times the degree of `x`. Rows: the rows of `on`.
///
/// Soundness: over a field, `x (x - 1) = 0` has exactly the roots 0 and 1.
#[track_caller]
pub fn boolean(c: &mut Circuit, name: &str, on: &On, x: &Val) {
    on.add(c, x.expr().is_bool()).named(format!("{name}: boolean"));
}

/// `bit ? a : b`, with `bit` constrained to be boolean.
///
/// Constraint: `bit * (bit - 1) = 0` (`"{name}: bit boolean"`). Output: the
/// expression `b + bit * (a - b)` (no column). Columns: 0. Degree: 2 for the
/// booleanity constraint; the output expression has degree
/// `deg(bit) + max(deg a, deg b)` wherever it is used.
///
/// Soundness: with `bit` in {0, 1}, the output expression equals `b` when
/// `bit = 0` and `a` when `bit = 1`; it is an expression in the inputs, so
/// there is no witness to choose.
///
/// The verifier's cost is dominated by committed columns (each costs about
/// as much as eight thousand compute units at 21 queries) while a higher
/// constraint degree costs little, so selection returns an expression rather
/// than allocating an output column.
#[track_caller]
pub fn select(c: &mut Circuit, name: &str, on: &On, bit: &Val, a: &Val, b: &Val) -> Val {
    boolean(c, &format!("{name}: bit"), on, bit);
    b + bit * (a - b)
}

/// `[x = 0]`: 1 when `x = 0`, 0 otherwise.
///
/// Column: `{name}.inv`, witness `x^{-1}` (0 when `x = 0`). Constraint:
/// `x * (1 - x * inv) = 0` (`"{name}: x * out = 0"`). Output: the expression
/// `1 - x * inv`. Columns: 1. Degree: 3 (in `x` of degree 1). Rows: the
/// rows of `on`; the output is meaningful on those rows.
///
/// Soundness: if `x != 0`, the constraint forces `1 - x * inv = 0`, so the
/// output is 0 whatever `inv` the prover chose (and `inv = x^{-1}`). If
/// `x = 0`, the output is `1 - 0 = 1` whatever `inv` is. So the output is
/// forced to `[x = 0]` on every constrained row.
#[track_caller]
pub fn is_zero(c: &mut Circuit, name: &str, on: &On, x: &Val) -> Val {
    let inv = c.scope(name, |c| c.column("inv"));
    let xv = x.eval_fn();
    c.assign(inv, move |ctx| finv(xv(ctx, ctx.row())));
    let out = Val::constant(1) - x * Val::col(inv);
    on.add(c, (x.expr() * out.expr()).eq(0u32)).named(format!("{name}: x * out = 0"));
    out
}

/// `[a = b]`, as [`is_zero`] of `a - b`. Columns: 1. Degree: 3.
#[track_caller]
pub fn is_equal(c: &mut Circuit, name: &str, on: &On, a: &Val, b: &Val) -> Val {
    is_zero(c, name, on, &(a - b))
}

/// If `cond` is nonzero then `a = b`.
///
/// Constraint: `cond * (a - b) = 0` (`"{name}: cond -> a = b"`). Columns: 0.
/// Degree: `deg(cond) + max(deg a, deg b)`.
///
/// Soundness: a field has no zero divisors, so `cond != 0` forces `a = b`.
/// When `cond = 0` nothing is required.
#[track_caller]
pub fn conditional_equal(c: &mut Circuit, name: &str, on: &On, cond: &Val, a: &Val, b: &Val) {
    on.add(c, (cond.expr() * (a.expr() - b.expr())).eq(0u32)).named(format!("{name}: cond -> a = b"));
}

/// Digit width used by [`range_check`]: four bits, so each digit constraint
/// has degree 16.
pub const DIGIT_BITS: u32 = 4;

/// The product `prod_{v < 2^w} (d - v)`, which vanishes exactly on `0..2^w`.
pub(crate) fn digit_poly(d: Expr, w: u32) -> Expr {
    let mut acc = d.clone();
    for v in 1..(1u32 << w) {
        acc = acc * (d.clone() - v);
    }
    acc
}

/// `0 <= x < 2^bits` as an integer (`1 <= bits <= 30`), by decomposition
/// into digits of [`DIGIT_BITS`] bits.
///
/// See [`range_check_with`]; with four-bit digits the gadget uses
/// `ceil(bits / 4)` columns and constraints of degree 16 (the top digit's
/// degree is `2^(bits - 4 (k - 1))`).
#[track_caller]
pub fn range_check(c: &mut Circuit, name: &str, on: &On, x: &Val, bits: u32) -> Vec<Val> {
    range_check_with(c, name, on, x, bits, DIGIT_BITS)
}

/// `0 <= x < 2^bits` as an integer, by decomposition into `k = ceil(bits / w)`
/// digits of `w` bits (`1 <= bits <= 30`, `1 <= w <= 7`). Returns the digits.
///
/// Columns: `{name}.digit[i]` for `i < k`, witness the base-`2^w` digits of
/// `x` (of `x mod 2^bits` on rows where `x` is out of range). Constraints:
/// `"{name}: digit i in 0..2^w_i"`, the product `prod_{v < 2^w_i} (d_i - v) = 0`,
/// of degree `2^w_i`, with `w_i = w` except for the top digit, which has
/// `w_{k-1} = bits - w (k - 1)`; and `"{name}: recomposition"`,
/// `x = sum_i 2^(w i) d_i`, of degree `deg x`. Columns: `k`. Rows: the rows of `on`.
///
/// Soundness: the digit constraints force each `d_i` to be one of the
/// integers `0 .. 2^w_i - 1`. Then `sum_i 2^(w i) d_i` is an integer in
/// `[0, 2^bits)`, and since `2^bits <= 2^30 < p` it is a canonical field
/// element. The recomposition constraint says `x` equals it in the field, and
/// a field element has one canonical representative, so `x` (read as its
/// canonical representative) lies in `[0, 2^bits)`. Conversely every such
/// `x` has exactly one digit vector, so the witness is also unique. At 31
/// bits the argument fails (`2^31 - 1 = p` is 0), which is why `bits <= 30`.
///
/// A lookup argument into a table of the `2^16` values `0 .. 2^16 - 1` would
/// check a 16-bit limb with one looked-up cell instead of four digit columns;
/// the version-1 format's LogUp slot carries copy links between fixed cells
/// only, so the digits are committed columns. The numbers are in the crate
/// README.
#[track_caller]
pub fn range_check_with(c: &mut Circuit, name: &str, on: &On, x: &Val, bits: u32, w: u32) -> Vec<Val> {
    assert!((1..=30).contains(&bits), "range_check: 1 <= bits <= 30");
    assert!((1..=7).contains(&w), "range_check: 1 <= digit bits <= 7");
    let k = bits.div_ceil(w);
    let cols: Vec<_> = c.scope(name, |c| (0..k).map(|i| c.column(&format!("digit[{i}]"))).collect());
    let mut digits = Vec::new();
    let mut recomposed = Expr::zero();
    for (i, &col) in cols.iter().enumerate() {
        let i = i as u32;
        let wi = if i + 1 == k { bits - w * (k - 1) } else { w };
        let xv = x.eval_fn();
        let mask = (1u32 << bits) - 1;
        c.assign(col, move |ctx| ((xv(ctx, ctx.row()) & mask) >> (w * i)) & ((1u32 << wi) - 1));
        on.add(c, digit_poly(col.cur(), wi).eq(0u32)).named(format!("{name}: digit {i} in 0..{}", 1u32 << wi));
        recomposed = recomposed + Expr::constant(1u32 << (w * i)) * col.cur();
        digits.push(Val::col(col));
    }
    on.add(c, x.expr().eq(recomposed)).named(format!("{name}: recomposition"));
    digits
}

/// `[a < b]` for integers `a, b` in `[0, 2^bits)` (`1 <= bits <= 29`), with
/// both range checks included.
///
/// Columns: those of two range checks of `bits` bits (`{name}.a`, `{name}.b`)
/// and of [`less_than_unchecked`]. Use the unchecked form when `a` and `b`
/// are range-checked elsewhere.
#[track_caller]
pub fn less_than(c: &mut Circuit, name: &str, on: &On, a: &Val, b: &Val, bits: u32) -> Val {
    range_check(c, &format!("{name}.a"), on, a, bits);
    range_check(c, &format!("{name}.b"), on, b, bits);
    less_than_unchecked(c, name, on, a, b, bits)
}

/// `[a < b]`, assuming the caller has constrained `a, b` to `[0, 2^bits)`
/// (`1 <= bits <= 29`).
///
/// Let `t = a - b + 2^bits`. Columns: the digits of a `bits`-bit range check
/// of `low = t - 2^bits * top` (`{name}.low.digit[i]`) and one column
/// `{name}.top`. Constraints: `"{name}.low: ..."` (digits of `low` and
/// recomposition `a - b + 2^bits - 2^bits * top = sum_i 2^(4 i) d_i`) and
/// `"{name}: top: boolean"`. Output: the expression `1 - top`.
/// Columns: `ceil(bits / 4) + 1`. Degree: 16 (digits), 2 (boolean), 1 (recomposition).
///
/// Soundness: for integers `a, b` in `[0, 2^bits)`, `t` is an integer in
/// `[1, 2^(bits+1))`, and `a < b` exactly when `t < 2^bits`. The constraints
/// force `low` in `[0, 2^bits)` and `top` in {0, 1}, so `low + 2^bits top` is
/// an integer in `[0, 2^(bits+1))`; since `2^(bits+1) <= 2^30 < p`, both it
/// and `t` are canonical field elements, and the split constraint makes them
/// equal as integers. The split of an integer in `[0, 2^(bits+1))` into
/// `(low, top)` is unique, so `top = [t >= 2^bits] = [a >= b]` and the output
/// `1 - top` is forced to `[a < b]`.
#[track_caller]
pub fn less_than_unchecked(c: &mut Circuit, name: &str, on: &On, a: &Val, b: &Val, bits: u32) -> Val {
    assert!((1..=29).contains(&bits), "less_than: 1 <= bits <= 29");
    let top = c.scope(name, |c| c.column("top"));
    let (av, bv) = (a.eval_fn(), b.eval_fn());
    let two_k = 1u32 << bits;
    c.assign(top, move |ctx| {
        let (x, y) = (av(ctx, ctx.row()), bv(ctx, ctx.row()));
        u32::from(x >= y)
    });
    let t = a - b + two_k;
    let topv = Val::col(top);
    let low = &t - Val::constant(two_k) * &topv;
    // The low part's digits are assigned from its native value, which reads `top`.
    range_check(c, &format!("{name}.low"), on, &low, bits);
    boolean(c, &format!("{name}: top"), on, &topv);
    Val::constant(1) - topv
}
