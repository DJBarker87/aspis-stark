//! Ready-made Poseidon2-24 hash preimage template.

use crate::poseidon::{hash, native_hash};
use crate::templates::DOMAIN_PREIMAGE;
use crate::{Poseidon2Unit, Wire};
use solmath_stark_circuit::{
    active_rows, rows, Circuit, CompileError, Compiled, CostReport, Inputs, Proof, ProveError, PublicInput, Trace,
    WitnessError, P,
};

/// Configuration for the [`preimage`] hash preimage template.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct PreimageConfig {
    /// Number of M31 field elements in the private preimage (`len >= 1`). Default: `10` (~310 bits).
    pub len: usize,
    /// Number of public M31 elements for an optional transcript-bound payload (for example
    /// `9` for a 32-byte recipient address encoded via [`crate::templates::encode_bytes32`],
    /// or `0` to omit). Default: `9`.
    pub bound_len: usize,
    /// Nonzero M31 domain separator (`0 < domain < P`). Default: `DOMAIN_PREIMAGE` (`0x50524549`).
    pub domain: u32,
    /// Enable version-2 prefix masking (`FLAG_PREFIX`, zero-knowledge witness hiding).
    /// Default: `true`.
    pub masked: bool,
}

impl Default for PreimageConfig {
    fn default() -> Self {
        PreimageConfig { len: 10, bound_len: 9, domain: DOMAIN_PREIMAGE, masked: true }
    }
}

/// Public inputs of a hash preimage proof.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PreimagePublic {
    /// The 10-element Poseidon2-24 digest `hash(config.domain, preimage)`.
    pub digest: [u32; 10],
    /// Optional transcript-bound payload (`config.bound_len` M31 elements), such as a recipient
    /// address split into field elements via [`crate::templates::encode_bytes32`].
    pub bound: Vec<u32>,
}

impl PreimagePublic {
    /// Public-input vector in the circuit's declaration order (`digest || bound`).
    pub fn to_publics(&self) -> Vec<u32> {
        let mut out = Vec::with_capacity(10 + self.bound.len());
        out.extend_from_slice(&self.digest);
        out.extend_from_slice(&self.bound);
        out
    }
}

/// Private witness for a hash preimage proof.
#[derive(Clone, Debug)]
pub struct PreimageWitness {
    /// The private preimage (`config.len` canonical M31 elements).
    pub preimage: Vec<u32>,
}

/// Compiled hash preimage circuit.
///
/// # Statement established by a verified proof
///
/// A proof verified against [`PreimagePublic`] under this compiled circuit's AIR id establishes
/// that the prover knows a private vector `preimage` of `config.len` canonical M31 elements
/// such that:
///
/// ```text
/// hash(config.domain, preimage) == public.digest
/// ```
///
/// where `hash` is the `solmath-fields 0.1.0` rate-14 Poseidon2-24 sponge over
/// `M31 = Z/(2^31 - 1)` with nonzero domain separator `config.domain`.
pub struct Preimage {
    pub config: PreimageConfig,
    pub circuit: Circuit,
    pub compiled: Compiled,
}

/// Compile a hash preimage circuit for `config`.
///
/// See [`Preimage`] for the exact statement established by a verified proof.
pub fn preimage(config: PreimageConfig) -> Result<Preimage, CompileError> {
    assert!(config.len >= 1, "preimage: len must be at least 1");
    assert!(config.domain != 0 && config.domain < P, "preimage: domain must be nonzero and < P");

    let blocks = config.len.div_ceil(crate::poseidon::RATE).max(1);
    let r = if config.masked {
        active_rows((16 * blocks).max(128))
    } else {
        rows(16 * blocks)
    };
    let mut c = Circuit::new(r);
    if config.masked {
        c.masked(true);
    }
    let unit = Poseidon2Unit::new(&mut c, "p2");
    let digest_pub: [PublicInput; 10] = std::array::from_fn(|j| c.public_input(&format!("digest{j}")));
    let _bound_pub: Vec<PublicInput> = (0..config.bound_len)
        .map(|j| c.public_input(&format!("bound{j}")))
        .collect();
    let pre = Wire::inputs("preimage", config.len);
    let out = hash(&mut c, &unit, config.domain, &pre);
    for j in 0..10 {
        let cell = out[j].cell_ref().unwrap();
        c.on_row(cell.row, cell.col.eq(digest_pub[j])).named(format!("preimage: digest {j}"));
    }
    unit.finish(&mut c);

    let compiled = c.compile()?;
    Ok(Preimage { config, circuit: c, compiled })
}

impl Preimage {
    /// Static and estimated verification costs for this compiled circuit.
    pub fn report(&self) -> &CostReport {
        &self.compiled.report
    }

    /// Compute `hash(config.domain, preimage)` natively.
    pub fn digest(&self, preimage: &[u32]) -> [u32; 10] {
        assert_eq!(preimage.len(), self.config.len, "preimage: length mismatch");
        native_hash(self.config.domain, preimage)
    }

    /// Build the trace witness from typed public and private inputs.
    pub fn witness(&self, public: &PreimagePublic, witness: &PreimageWitness) -> Result<Trace, WitnessError> {
        assert_eq!(witness.preimage.len(), self.config.len, "preimage: length mismatch");
        assert_eq!(public.bound.len(), self.config.bound_len, "preimage: bound length mismatch");
        let mut inp = Inputs::new().set_vec("preimage", witness.preimage.clone());
        for (j, &v) in public.digest.iter().enumerate() {
            inp = inp.set(&format!("digest{j}"), v);
        }
        for (j, &v) in public.bound.iter().enumerate() {
            inp = inp.set(&format!("bound{j}"), v);
        }
        self.circuit.witness(&inp)
    }

    /// Check the witness natively and produce a STARK proof.
    pub fn prove(&self, public: &PreimagePublic, witness: &PreimageWitness) -> Result<Proof, ProveError> {
        let trace = self.witness(public, witness).map_err(|e| ProveError::Prover(e.to_string()))?;
        self.compiled.prove(&self.circuit, &trace)
    }

    /// Check the witness natively and produce a STARK proof with an explicit randomness seed.
    pub fn prove_with_seed(
        &self,
        public: &PreimagePublic,
        witness: &PreimageWitness,
        seed: [u8; 32],
    ) -> Result<Proof, ProveError> {
        let trace = self.witness(public, witness).map_err(|e| ProveError::Prover(e.to_string()))?;
        self.compiled.prove_with_seed(&self.circuit, &trace, seed)
    }

    /// Verify a proof against `public`.
    pub fn verify(&self, public: &PreimagePublic, proof: &[u8]) -> bool {
        if public.bound.len() != self.config.bound_len {
            return false;
        }
        self.compiled.verify(&public.to_publics(), proof)
    }
}
