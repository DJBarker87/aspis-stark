//! Circuit-writing API for the solmath-stark verifier.
//!
//! A circuit is a set of named base-field columns over `2^n` rows, public
//! inputs, and constraints `lhs = rhs` attached to rows by selectors. The
//! crate compiles it to an AIR description (`solmath_stark_air`), chooses the
//! protocol parameters, checks a trace natively, and proves and verifies with
//! the solmath-stark prover and verifier core. See `API.md`.
//!
//! ```ignore
//! use solmath_stark_circuit::*;
//! let mut c = Circuit::new(rows(256));
//! let (a, b) = (c.column("a"), c.column("b"));
//! let [p0, p1, out] = c.public_inputs();
//! c.on_first_row(a.eq(p0));
//! c.on_first_row(b.eq(p1));
//! c.on_transition(a.next().eq(b));
//! c.on_transition(b.next().eq(a + b));
//! c.on_last_row(b.eq(out));
//! ```

pub mod ceiling;
pub mod check;
pub mod codegen;
pub mod dag;
pub mod demos;
pub mod circuit;
pub mod compile;
pub mod display;
pub mod expr;
pub mod native;
pub mod params;
pub mod prove;
pub mod report;
pub mod witness;

pub use check::{Failure, Report};
pub use circuit::{
    active_rows, rows, Applies, Circuit, Constraint, ConstraintMut, CopyLink, CopyTupleLink,
    DotBlock, DotBlockMut, DotBlockTerm, MaskLayout, Poseidon2Columns, Rows, ScalarBlock,
};
pub use compile::{Chosen, CompileError, Compiled, Params};
pub use expr::{Cell, Column, Equation, Expr, PublicInput, Selector, P};
pub use prove::{Proof, ProveError};
pub use report::CostReport;
pub use witness::{Inputs, RowCtx, Trace, WitnessError};
