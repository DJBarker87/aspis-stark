//! Proving and verifying a compiled circuit.

use crate::check::Report;
use crate::compile::Compiled;
use crate::witness::Trace;
use solmath_stark::{AirBinding, Digest32};
use solmath_stark_prover::air::{prove_air, AirEvaluator, AirRandomness};
use solmath_stark_prover::Sha256;

/// Why `prove` did not produce a proof.
#[derive(Debug)]
pub enum ProveError {
    /// The native checker found failing constraints; the report names them.
    Check(Report),
    /// The prover failed.
    Prover(String),
}

impl std::fmt::Display for ProveError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            ProveError::Check(r) => write!(f, "the trace does not satisfy the circuit:\n{r}"),
            ProveError::Prover(s) => write!(f, "the prover failed: {s}"),
        }
    }
}

/// A proof with the public inputs it was made for.
#[derive(Clone, Debug)]
pub struct Proof {
    pub bytes: Vec<u8>,
    /// Public-input values in declaration order.
    pub publics: Vec<u32>,
    /// Wall time of the prover call in seconds.
    pub seconds: f64,
}

/// The public-input buffer of a list of values.
pub fn public_bytes(p: &[u32]) -> Vec<u8> {
    p.iter().flat_map(|v| v.to_le_bytes()).collect()
}

#[cfg(not(target_arch = "wasm32"))]
fn os_seed() -> Result<[u8; 32], ProveError> {
    use std::io::Read;
    let mut s = [0u8; 32];
    std::fs::File::open("/dev/urandom")
        .and_then(|mut f| f.read_exact(&mut s))
        .map_err(|e| ProveError::Prover(format!("reading /dev/urandom: {e}")))?;
    Ok(s)
}

#[cfg(target_arch = "wasm32")]
fn os_seed() -> Result<[u8; 32], ProveError> {
    Err(ProveError::Prover(
        "os_seed is unavailable on wasm32; pass an explicit seed via prove_with_seed".into(),
    ))
}

impl Compiled {
    /// Check `trace` natively, then prove it with the solmath-stark prover
    /// (leaf salts and mask column from 32 bytes of `/dev/urandom`).
    /// Refuses with the checker's report when a constraint fails.
    pub fn prove(&self, circuit: &crate::Circuit, trace: &Trace) -> Result<Proof, ProveError> {
        self.prove_with_seed(circuit, trace, os_seed()?)
    }

    /// `prove` with an explicit 32-byte randomness seed.
    pub fn prove_with_seed(&self, circuit: &crate::Circuit, trace: &Trace, seed: [u8; 32]) -> Result<Proof, ProveError> {
        let rep = circuit.check(trace);
        if !rep.ok() {
            return Err(ProveError::Check(rep));
        }
        self.prove_unchecked(trace, seed)
    }

    /// Prove without running the native checker first (the prover's own
    /// row check still runs). For tests of the prover and verifier.
    pub fn prove_unchecked(&self, trace: &Trace, seed: [u8; 32]) -> Result<Proof, ProveError> {
        let target_rows = 1usize << self.desc.log_rows;
        let cols = trace
            .cols
            .iter()
            .map(|c| {
                let mut v: Vec<u32> = c.iter().map(|v| v.unwrap_or(0)).collect();
                if self.desc.masked && v.len() < target_rows {
                    v.resize(target_rows, 0);
                }
                v
            })
            .collect::<Vec<Vec<u32>>>();
        let publics: Vec<u32> = trace.publics.iter().map(|v| v.unwrap_or(0)).collect();
        let pb = public_bytes(&publics);
        let t = solmath_stark_prover::portable::Instant::now();
        let (bytes, _) = prove_air(&self.description, &[&pb], &cols, &[], &AirRandomness::Seed(seed), false, Sha256)
            .map_err(|e| ProveError::Prover(format!("{e:?}")))?;
        Ok(Proof { bytes, publics, seconds: t.elapsed().as_secs_f64() })
    }

    /// Verify `proof` with the solmath-stark verifier core and the AIR interpreter.
    pub fn verify(&self, publics: &[u32], proof: &[u8]) -> bool {
        self.verify_result(publics, proof).is_ok()
    }

    /// `verify` with the core's error.
    pub fn verify_result(&self, publics: &[u32], proof: &[u8]) -> Result<(), solmath_stark::Error> {
        let air = solmath_stark_air::view(&self.description).map_err(|_| solmath_stark::Error::Config)?;
        let cfg = solmath_stark_air::stark_config(&air, AirBinding::Hash(Sha256.digest(&[&self.description])));
        let pb = public_bytes(publics);
        solmath_stark::verify(&cfg, &[&pb], proof, &AirEvaluator { air }, &air.weights(), Sha256)
    }
}
