//! 64-bit amounts in 16-bit limbs, addition without overflow and value
//! conservation.
//!
//! # Limb convention
//!
//! M31 holds integers below `2^31 - 1`, so a 64-bit amount `A` is four limbs
//! `A = a_0 + 2^16 a_1 + 2^32 a_2 + 2^48 a_3` with every `a_j` an integer in
//! `[0, 2^16)`, limb 0 the least significant. Each limb is range-checked when
//! the amount is made ([`amount64`], [`amount_rows`]). Sixteen-bit limbs
//! leave room for sums of up to `2^14` limbs plus carries below `p / 2`, which
//! the arguments below need.
//!
//! Two layouts are offered. *Horizontal*: an [`Amount64`] is four values on
//! the same row (four expressions, typically four columns). *Vertical*: an
//! amount is one column whose rows `r, r + 1, r + 2, r + 3` hold the limbs;
//! it needs a quarter of the columns.

use crate::basic::{range_check, On};
use crate::val::Val;
use solmath_stark_circuit::{Circuit, Column, Expr};

/// Limbs per amount.
pub const LIMBS: usize = 4;
/// Bits per limb.
pub const LIMB_BITS: u32 = 16;

/// A 64-bit amount as four 16-bit limbs on one row (least significant first).
#[derive(Clone)]
pub struct Amount64 {
    pub limbs: [Val; LIMBS],
}

/// Split a `u64` into its four limbs.
pub fn limbs_of(v: u64) -> [u32; LIMBS] {
    std::array::from_fn(|j| ((v >> (16 * j)) & 0xffff) as u32)
}

/// An amount from four limb values, each range-checked to 16 bits.
///
/// Columns: four 16-bit range checks of four-bit digits, 16 columns
/// (`{name}.limb[j].digit[i]`). Degree 16. Rows: those of `on`.
///
/// Soundness: [`range_check`] forces each limb into `[0, 2^16)`, so the limbs
/// determine one integer `sum_j 2^(16 j) a_j` in `[0, 2^64)`.
#[track_caller]
pub fn amount64(c: &mut Circuit, name: &str, on: &On, limbs: [Val; LIMBS]) -> Amount64 {
    for (j, l) in limbs.iter().enumerate() {
        range_check(c, &format!("{name}.limb[{j}]"), on, l, LIMB_BITS);
    }
    Amount64 { limbs }
}

/// `prod_{v = -m}^{m} (k - v)`: vanishes exactly on the integers `-m ..= m`.
fn signed_small(k: Expr, m: u32) -> Expr {
    let mut acc = k.clone();
    for v in 1..=m {
        acc = acc * (k.clone() - v) * (k.clone() + v);
    }
    acc
}

/// Signed integer to field element.
fn fsigned(x: i64) -> u32 {
    let p = solmath_stark_circuit::P as i64;
    (((x % p) + p) % p) as u32
}

/// Field element in `(-p/2, p/2)` to signed integer.
fn signed(x: u32) -> i64 {
    let p = solmath_stark_circuit::P as i64;
    let x = x as i64;
    if x > p / 2 {
        x - p
    } else {
        x
    }
}

/// `sum(ins) = sum(outs)` as integers, for horizontal amounts.
///
/// Let `M = max(len(ins), len(outs))` (`1 <= M < 2^14`) and
/// `d_j = sum_i in_i,j - sum_i out_i,j`. Columns: three signed carries
/// `{name}.carry[j]`, `j < 3`. Constraints: `"{name}: carry j in -M..=M"`
/// (degree `2 M + 1`), `"{name}: limb 0"`: `d_0 = 2^16 k_0`; `"{name}: limb j"`:
/// `d_j + k_{j-1} = 2^16 k_j` for `j = 1, 2`; `"{name}: limb 3"`: `d_3 + k_2 = 0`.
/// Columns: 3. Rows: those of `on`.
///
/// Soundness (the limbs are range-checked, so `0 <= in_i,j, out_i,j < 2^16`):
/// each `d_j` is an integer with `|d_j| <= M (2^16 - 1)` and each carry an
/// integer with `|k_j| <= M`, so both sides of every limb equation are
/// integers of absolute value below `M (2^16 - 1) + M + 2^16 M < 2^31 - 1 = p`
/// (using `M < 2^14`); their difference is then an integer of absolute
/// value below `p` that is divisible by `p`, hence zero, and each limb
/// equation holds over the integers. Multiply limb equation `j` by `2^(16 j)`
/// and add: the carry terms telescope
/// (`sum_{j=1}^{3} 2^(16 j) k_{j-1} = sum_{j=0}^{2} 2^(16 (j+1)) k_j`), leaving
/// `sum_j 2^(16 j) d_j = 0`, which is `sum(ins) = sum(outs)`. Conversely, if
/// the sums are equal, `k_j = (sum_{i <= j} 2^(16 i) d_i) / 2^(16 (j+1))` is an
/// integer of absolute value at most `M` and satisfies the equations, so an
/// honest witness exists.
#[track_caller]
pub fn conserve(c: &mut Circuit, name: &str, on: &On, ins: &[Amount64], outs: &[Amount64]) {
    let m = ins.len().max(outs.len()) as u32;
    assert!((1..(1 << 14)).contains(&m), "conserve: 1 <= max(inputs, outputs) < 2^14");
    let d: Vec<Val> = (0..LIMBS)
        .map(|j| {
            let mut acc = Val::constant(0);
            for a in ins {
                acc = acc + &a.limbs[j];
            }
            for a in outs {
                acc = acc - &a.limbs[j];
            }
            acc
        })
        .collect();
    let carries: Vec<_> = c.scope(name, |c| (0..LIMBS - 1).map(|j| c.column(&format!("carry[{j}]"))).collect());
    for (j, &k) in carries.iter().enumerate() {
        let ds: Vec<_> = d.iter().take(j + 1).map(|v| v.eval_fn()).collect();
        c.assign(k, move |ctx| {
            let mut total: i64 = 0;
            for (i, f) in ds.iter().enumerate() {
                total += signed(f(ctx, ctx.row())) << (16 * i);
            }
            fsigned(total >> (16 * (j + 1)))
        });
        on.add(c, signed_small(k.cur(), m).eq(0u32)).named(format!("{name}: carry {j} in -{m}..={m}"));
    }
    let two16 = Expr::constant(1 << 16);
    on.add(c, d[0].expr().eq(two16.clone() * carries[0].cur())).named(format!("{name}: limb 0"));
    for j in 1..LIMBS - 1 {
        on.add(c, (d[j].expr() + carries[j - 1].cur()).eq(two16.clone() * carries[j].cur())).named(format!("{name}: limb {j}"));
    }
    on.add(c, (d[3].expr() + carries[2].cur()).eq(0u32)).named(format!("{name}: limb 3"));
}

/// `a + b` for horizontal amounts, with the constraint that the sum is below
/// `2^64` (no overflow).
///
/// Columns: three boolean carries `{name}.carry[j]` and the 16 digit columns
/// of the sum limbs' range checks (`{name}.sum[j]`). The sum limbs are the
/// expressions `s_j = a_j + b_j + k_{j-1} - 2^16 k_j` (`k_{-1} = k_3 = 0`).
/// Constraints: `"{name}: carry j boolean"` and the range checks of the
/// `s_j`. Columns: 19. Degree 16.
///
/// Soundness: with `a_j, b_j` in `[0, 2^16)` and `k_j` boolean, each `s_j` is
/// an integer in `(-2^16, 2^17)`; the range check forces its canonical
/// value into `[0, 2^16)`, and because `|s_j| < p / 2` this is the integer
/// itself, so `a_j + b_j + k_{j-1} = s_j + 2^16 k_j` over the integers. The
/// weighted sum telescopes to `A + B = S + 2^64 k_3 = S`, and `S < 2^64` because
/// its limbs are 16-bit. An overflow `A + B >= 2^64` has no witness: it would
/// need `s_3 = a_3 + b_3 + k_2 >= 2^16`.
#[track_caller]
pub fn add_no_overflow(c: &mut Circuit, name: &str, on: &On, a: &Amount64, b: &Amount64) -> Amount64 {
    let carries: Vec<_> = c.scope(name, |c| (0..LIMBS - 1).map(|j| c.column(&format!("carry[{j}]"))).collect());
    for (j, &k) in carries.iter().enumerate() {
        let av: Vec<_> = a.limbs.iter().take(j + 1).map(|v| v.eval_fn()).collect();
        let bv: Vec<_> = b.limbs.iter().take(j + 1).map(|v| v.eval_fn()).collect();
        c.assign(k, move |ctx| {
            let mut carry = 0u64;
            for i in 0..=j {
                carry = (av[i](ctx, ctx.row()) as u64 + bv[i](ctx, ctx.row()) as u64 + carry) >> 16;
            }
            carry as u32
        });
        on.add(c, k.cur().is_bool()).named(format!("{name}: carry {j} boolean"));
    }
    let limbs: [Val; LIMBS] = std::array::from_fn(|j| {
        let mut s = &a.limbs[j] + &b.limbs[j];
        if j > 0 {
            s = s + Val::col(carries[j - 1]);
        }
        if j < LIMBS - 1 {
            s = s - Val::constant(1 << 16) * Val::col(carries[j]);
        }
        s
    });
    for (j, l) in limbs.iter().enumerate() {
        range_check(c, &format!("{name}.sum[{j}]"), on, l, LIMB_BITS);
    }
    Amount64 { limbs }
}

/// A vertical amount: `v` holds limb `j` on row `first + j`. Range-checks the
/// four limbs with one 16-bit range check applied on those rows.
///
/// Columns: 4 digit columns (`{name}.digit[i]`), shared by the four rows.
/// Degree 16 (17 with the row-set selector). Rows: `first .. first + 4`.
/// Soundness: as [`range_check`], on each of the four rows.
#[track_caller]
pub fn amount_rows(c: &mut Circuit, name: &str, v: &Val, first: usize) {
    let sel = (first..first + LIMBS).map(|r| c.row(r)).reduce(|a, b| a + b).unwrap();
    range_check(c, name, &On::When(sel), v, LIMB_BITS);
}

/// `sum(ins) = sum(outs)` for vertical amounts whose limb `j` is on row
/// `first + j` of each input and output value (usually columns).
///
/// Column: one signed carry `{name}.carry`, holding `k_j` on row
/// `first + j` (`k_3 = 0`). Constraints, with `d` the row-wise difference
/// `sum(ins) - sum(outs)`:
///
/// * `"{name}: carry in -M..=M"` on rows `first .. first + 4`;
/// * `"{name}: limb 0"`: `d = 2^16 k` on row `first`;
/// * `"{name}: limb step"`: `d.next + k = 2^16 k.next` on rows
///   `first .. first + 3` (limb `j + 1` with the carry from limb `j`);
/// * `"{name}: no final carry"`: `k = 0` on row `first + 3`.
///
/// Columns: 1. Degree `2 M + 2` with the selector. Soundness: the same
/// limb equations as [`conserve`], read down four rows, so the same argument
/// applies.
#[track_caller]
pub fn conserve_rows(c: &mut Circuit, name: &str, ins: &[Column], outs: &[Column], first: usize) {
    let m = ins.len().max(outs.len()) as u32;
    assert!((1..(1 << 14)).contains(&m));
    let mut d = Val::constant(0);
    for &v in ins {
        d = d + Val::col(v);
    }
    for &v in outs {
        d = d - Val::col(v);
    }
    let dnext: Expr = {
        // The same difference on the next row.
        let mut e = Expr::zero();
        for v in ins {
            e = e + v.next();
        }
        for v in outs {
            e = e - v.next();
        }
        e
    };
    let k = c.scope(name, |c| c.column("carry"));
    let df = d.eval_fn();
    c.assign(k, move |ctx| {
        let r = ctx.row();
        if r < first || r >= first + LIMBS {
            return 0;
        }
        let mut total: i128 = 0;
        for i in 0..=(r - first) {
            total += (signed(df(ctx, first + i)) as i128) << (16 * i);
        }
        fsigned((total >> (16 * (r - first + 1))) as i64)
    });
    let all = (first..first + LIMBS).map(|r| c.row(r)).reduce(|a, b| a + b).unwrap();
    c.when(all, signed_small(k.cur(), m).eq(0u32)).named(format!("{name}: carry in -{m}..={m}"));
    c.on_row(first, d.expr().eq(Expr::constant(1 << 16) * k.cur())).named(format!("{name}: limb 0"));
    let steps = (first..first + LIMBS - 1).map(|r| c.row(r)).reduce(|a, b| a + b).unwrap();
    c.when(steps, (dnext + k.cur()).eq(Expr::constant(1 << 16) * k.next())).named(format!("{name}: limb step"));
    c.on_row(first + LIMBS - 1, k.eq(0u32)).named(format!("{name}: no final carry"));
}
