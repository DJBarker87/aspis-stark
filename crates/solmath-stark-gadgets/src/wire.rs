//! Wires: single field values at fixed places, for gadgets that work on
//! cells (the Poseidon2 unit, Merkle paths, range columns) rather than on
//! whole columns.

use crate::val::Val;
use solmath_stark_circuit::{Cell, RowCtx};
use std::sync::atomic::{AtomicU64, Ordering};
use std::sync::Arc;

/// Native evaluation of a wire, independent of the row being filled.
pub type WireEval = Arc<dyn Fn(&RowCtx) -> u32 + Send + Sync>;

#[derive(Clone, Copy, Debug)]
pub(crate) enum WireKind {
    /// A constant; a consumer constrains its slot to the value.
    Const(u32),
    /// A value already held by a trace cell; a consumer links its slot to it.
    Cell(Cell),
    /// A private value with no cell yet; the first consumer stores it in its
    /// own slot without a constraint, and later consumers link to that slot.
    Free(u64),
}

/// A field value at a fixed place: a constant, a trace cell, or a private
/// witness value not yet stored anywhere. Every wire carries its native
/// value, computed from the named inputs of witness generation.
#[derive(Clone)]
pub struct Wire {
    pub(crate) kind: WireKind,
    pub(crate) eval: WireEval,
}

static NEXT_FREE: AtomicU64 = AtomicU64::new(1);

impl Wire {
    /// The constant `k mod (2^31 - 1)`.
    pub fn constant(k: u32) -> Wire {
        let k = k % solmath_stark_circuit::P;
        Wire { kind: WireKind::Const(k), eval: Arc::new(move |_| k) }
    }
    /// A private value computed by `eval` from the witness inputs. It is
    /// not constrained by itself: whatever the prover puts in its first slot
    /// is its value, and every later use is linked to that slot.
    pub fn free(eval: impl Fn(&RowCtx) -> u32 + Send + Sync + 'static) -> Wire {
        Wire { kind: WireKind::Free(NEXT_FREE.fetch_add(1, Ordering::Relaxed)), eval: Arc::new(eval) }
    }
    /// A private value read from the scalar input `name`.
    pub fn input(name: &str) -> Wire {
        let n = name.to_string();
        Wire::free(move |ctx| ctx.input(&n))
    }
    /// A private value read from element `i` of the vector input `name`.
    pub fn input_at(name: &str, i: usize) -> Wire {
        let n = name.to_string();
        Wire::free(move |ctx| ctx.input_vec(&n)[i])
    }
    /// `n` private values from the vector input `name`.
    pub fn inputs(name: &str, n: usize) -> Vec<Wire> {
        (0..n).map(|i| Wire::input_at(name, i)).collect()
    }
    /// The value held by `cell`, whose native value is `eval`.
    pub fn cell(cell: Cell, eval: impl Fn(&RowCtx) -> u32 + Send + Sync + 'static) -> Wire {
        Wire { kind: WireKind::Cell(cell), eval: Arc::new(eval) }
    }
    /// The cell holding this wire, if it has one.
    pub fn cell_ref(&self) -> Option<Cell> {
        match self.kind {
            WireKind::Cell(c) => Some(c),
            _ => None,
        }
    }
    /// The constant value, if this wire is a constant.
    pub fn const_value(&self) -> Option<u32> {
        match self.kind {
            WireKind::Const(k) => Some(k),
            _ => None,
        }
    }
    /// The native value.
    pub fn value(&self, ctx: &RowCtx) -> u32 {
        (self.eval)(ctx)
    }
    /// The wire as a row-wise value, meaningful at its own row only
    /// (use it with `On::Row(row)`). Panics for a wire without a cell.
    pub fn val(&self) -> Val {
        let cell = self.cell_ref().expect("Wire::val: the wire has no cell");
        let e = self.eval.clone();
        Val::new(cell.col.cur(), move |ctx, _| e(ctx))
    }
}

/// A Poseidon2 digest: ten field elements.
pub type Digest = [Wire; 10];
