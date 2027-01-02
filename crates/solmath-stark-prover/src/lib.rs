//! Generic prover for the solmath-stark parametrised verifier (`crates/solmath-stark`).
//!
//! Given a [`Config`], a constraint evaluator (the same [`ConstraintEvaluator`] object the
//! verifier calls once at the sumcheck point), a witness trace and the public-input pieces,
//! [`prove`] writes a proof in the wire layout of `crates/solmath-stark/INTERFACE.md`.
//!
//! The protocol is the V2 one: the columns are committed as circle codes over M31 in two
//! salted SHA-256 Merkle trees (C1: base columns and the C1 extension columns; C2: the
//! extension columns built after the first challenges), a multilinear zerocheck sumcheck
//! produces the point `alpha`, and the column evaluations at the opening points and at the
//! out-of-domain circle points are batched and opened through two four-to-one folds, a
//! final message and a final sumcheck.
//!
//! For prefix masking use [`air::prove_air`] with a fresh seed and a flagged
//! version 2 description. `MASKING.md` states the fixed-tape claim and its limits.

pub mod air;
pub mod commit;
pub mod demo;
pub mod hash;
pub mod mask;
pub mod opening;
pub mod poly;
pub mod portable;
pub mod poseidon24;
mod prefix;
pub mod prove;
pub mod sumcheck;
pub mod trace;

pub use solmath_stark::field::{F, G, M31};
pub use solmath_stark::{AirBinding, Config, ConstraintEvaluator, RowOffset, ZkLayout};
pub use hash::Sha256;
pub use prove::{prove, prove_retrying, GuardInput, ProveError, ProveInput, ProverZk, SaltSeeds};
