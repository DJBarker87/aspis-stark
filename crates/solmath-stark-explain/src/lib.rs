//! Diagnostics for solmath-stark: explains why a proof is rejected or a circuit description is
//! refused, stage by stage, with the location of the failed check and its likely cause.
//!
//! * [`explain_proof`] re-runs verification with the verifier core's own public functions.
//! * [`explain_description`] locates the validity or registration rule a description breaks.
//! * [`layout`] prints the wire layout of a proof and names the field at any byte offset.
//!
//! The verdict of every [`Report`] is the verdict of the reference function
//! (`solmath_stark::verify`, `solmath_stark_air::validate` or `register`); the diagnostic walk only
//! explains it, and [`Report::consistent`] records whether the walk reached the same result.

pub mod desc;
pub mod json;
pub mod layout;
pub mod proof;
pub mod report;

pub use desc::{explain_description, explain_description_named};
pub use proof::{explain_proof, reference_verdict, Rejection};
pub use report::{Failure, Location, Report, SourceMap, SourceName, Stage, Subject};
