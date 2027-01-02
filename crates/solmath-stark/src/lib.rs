//! solmath-stark: the Aspis V2 sumcheck + circle-code opening verifier, parametrised
//! by a [`Config`]. See `INTERFACE.md` for the contract with circuit code.
//! [`masking::AirWeights`] implements prefix mask openings. `ZK-DESIGN.md`
//! gives the fixed-tape claim and the open adaptive privacy obligations.
#![no_std]
#![forbid(unsafe_code)]

#[cfg(test)]
extern crate std;

extern crate alloc;

pub mod config;
pub mod error;
pub mod evaluator;
pub mod hash;
pub mod domain;
mod domain_tables;
pub mod field;
pub mod fold;
pub mod heap;
pub mod layout;
pub mod masking;
pub mod merkle;
pub mod ok128;
pub mod points;
pub mod semantic;
pub mod transcript;
pub mod verify;
pub mod weights;

pub use crate::hash::Digest32;
pub use config::{config_meta_ok128, config_ok128, AirBinding, CircuitCounts, Config, ConfigMeta, RowOffset, ZkLayout};
pub use error::{Error, EvalError};
pub use evaluator::{ConstraintEvaluator, FlatEvaluator, NoZk, ZkWeights, ZkWeightsMeta};

pub use verify::{verify_explained, verify_flat, Challenges, VerifyStage};

/// Verifies `proof` against the public-input pieces `public` under `cfg`.
#[inline(never)]
pub fn verify<H: Digest32, E: ConstraintEvaluator, Z: ZkWeights>(
    cfg: &Config,
    public: &[&[u8]],
    proof: &[u8],
    eval: &E,
    zk: &Z,
    hash: H,
) -> Result<(), Error> {
    verify::verify_inner(cfg, public, proof, eval, zk, hash, None)
}

/// [`verify`], recording the transcript challenges into `out` (for differential tests).
pub fn verify_recording<H: Digest32, E: ConstraintEvaluator, Z: ZkWeights>(
    cfg: &Config,
    public: &[&[u8]],
    proof: &[u8],
    eval: &E,
    zk: &Z,
    hash: H,
    out: &mut Challenges,
) -> Result<(), Error> {
    verify::verify_inner(cfg, public, proof, eval, zk, hash, Some(out))
}
