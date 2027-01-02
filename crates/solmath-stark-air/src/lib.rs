//! AIR description format, validator and constraint interpreter for the
//! solmath-stark verifier. The byte format is specified in `AIR-FORMAT.md`.
//!
//! * [`validate`] checks a description at registration and returns its
//!   static degree bound and CU ceiling.
//! * [`register`] adds scope checks and the numeric `config_ok128` predicate.
//!   The prefix extension needs a separate refinement to the Lean model.
//! * `Air::weights()` selects the opening weights after validation.
//! * [`view`] locates the sections of a registered description.
//! * [`evaluate`] runs the constraint program on one set of inputs.
//! * [`interface`] connects a description to the solmath-stark verifier core.
#![no_std]
#![forbid(unsafe_code)]

extern crate alloc;
#[cfg(feature = "std")]
extern crate std;

pub mod air;
pub mod ceiling;
pub mod cu;
mod declared;
pub mod eval;
pub mod field;
pub mod format;
pub mod interface;
pub mod logup;
/// The registration predicate `Config.ok128`; one copy, in the verifier core.
pub use solmath_stark::ok128;
pub mod poseidon;
pub mod register;
mod sparse;
pub mod validate;

#[cfg(feature = "builder")]
pub mod builder;

pub use air::{view, Air, Error};
pub use eval::{combine, evaluate, run, Outputs};
pub use field::F;
pub use interface::stark_config;
pub use register::{config_ok128, config_wf, register};
pub use validate::{validate, validate_located, Info, Located};
