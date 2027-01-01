//! Verifier errors. The variants match `aspis_r1_cost_probe::verifier::Error`
//! (minus the prover-only ones) plus `Config`, so an adapter can map them one to one.

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Error {
    Parse,
    Semantic,
    Transcript,
    Relation,
    Merkle,
    Query,
    Allocation,
    /// The configuration violates a structural restriction ([`crate::Config::validate`]).
    Config,
}

/// Error returned by a [`crate::ConstraintEvaluator`]; the verifier reports it as [`Error::Semantic`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct EvalError;
