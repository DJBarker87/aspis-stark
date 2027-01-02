//! Ready-made allowlist membership template.

use crate::merkle::{merkle_membership, MerkleDomains, MerklePath};
use crate::poseidon::native_hash;
use crate::templates::{merkle_proof, DOMAIN_LEAF, DOMAIN_NODE};
use crate::{Poseidon2Unit, Wire};
use solmath_stark_circuit::{
    active_rows, rows, Circuit, CompileError, Compiled, CostReport, Inputs, Proof, ProveError, PublicInput, Trace,
    WitnessError, P,
};

/// Configuration for the [`allowlist`] membership template.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct AllowlistConfig {
    /// Fixed depth of the binary Merkle tree (`depth >= 1`). Default: `20` (up to `2^20` members).
    pub depth: usize,
    /// Number of M31 field elements in each member's private leaf secret (`secret_len >= 1`).
    /// Default: `10` (~310 bits).
    pub secret_len: usize,
    /// Number of public M31 elements for an optional transcript-bound payload (for example
    /// `9` for a 32-byte recipient address encoded via [`crate::templates::encode_bytes32`],
    /// or `0` to omit). Default: `9`.
    pub bound_len: usize,
    /// Distinct nonzero hash domains for leaves and internal nodes.
    /// Default: `DOMAIN_LEAF` (`0x4d4c4541`) and `DOMAIN_NODE` (`0x4d4e4f44`).
    pub domains: MerkleDomains,
    /// Enable version-2 prefix masking (`FLAG_PREFIX`, zero-knowledge witness hiding).
    /// Default: `true`.
    pub masked: bool,
}

impl Default for AllowlistConfig {
    fn default() -> Self {
        AllowlistConfig {
            depth: 20,
            secret_len: 10,
            bound_len: 9,
            domains: MerkleDomains { leaf: DOMAIN_LEAF, node: DOMAIN_NODE },
            masked: true,
        }
    }
}

/// Public inputs of an allowlist membership proof.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct AllowlistPublic {
    /// The 10-element Poseidon2-24 Merkle root of the allowlist.
    pub root: [u32; 10],
    /// Optional transcript-bound payload (`config.bound_len` M31 elements), such as a recipient
    /// address split into field elements via [`crate::templates::encode_bytes32`].
    pub bound: Vec<u32>,
}

impl AllowlistPublic {
    /// Public-input vector in the circuit's declaration order (`root || bound`).
    pub fn to_publics(&self) -> Vec<u32> {
        let mut out = Vec::with_capacity(10 + self.bound.len());
        out.extend_from_slice(&self.root);
        out.extend_from_slice(&self.bound);
        out
    }
}

/// Private witness for an allowlist membership proof.
#[derive(Clone, Debug)]
pub struct AllowlistWitness {
    /// The member's private leaf secret (`config.secret_len` M31 elements).
    pub secret: Vec<u32>,
    /// Zero-based leaf index in the Merkle tree (`0 <= index < 2^depth`).
    pub index: u64,
    /// Sibling digests from leaf level (`0`) to root level (`depth - 1`).
    pub siblings: Vec<[u32; 10]>,
}

/// Compiled allowlist membership circuit.
///
/// # Statement established by a verified proof
///
/// A proof verified against [`AllowlistPublic`] under this compiled circuit's AIR id
/// establishes that the prover knows a private vector `secret` of `config.secret_len`
/// canonical M31 elements, a depth-`config.depth` bit vector `index_bits in {0, 1}^depth`,
/// and `config.depth` sibling digests `siblings[0..depth]` in `M31^10` such that:
///
/// ```text
/// leaf = hash(config.domains.leaf, secret)
/// merkle_root(config.domains.node, leaf, index_bits, siblings) == public.root
/// ```
///
/// where `hash` and `compress` are the `solmath-fields 0.1.0` width-24 Poseidon2 sponge and
/// two-to-one compression over `M31 = Z/(2^31 - 1)` with distinct nonzero domains.
pub struct Allowlist {
    pub config: AllowlistConfig,
    pub circuit: Circuit,
    pub compiled: Compiled,
}

/// Compile an allowlist membership circuit for `config`.
///
/// See [`Allowlist`] for the exact statement established by a verified proof.
pub fn allowlist(config: AllowlistConfig) -> Result<Allowlist, CompileError> {
    assert!(config.depth >= 1, "allowlist: depth must be at least 1");
    assert!(config.secret_len >= 1, "allowlist: secret_len must be at least 1");
    assert!(
        config.domains.leaf != 0
            && config.domains.node != 0
            && config.domains.leaf < P
            && config.domains.node < P
            && config.domains.leaf != config.domains.node,
        "allowlist: leaf and node domains must be distinct, nonzero, and < P"
    );

    let leaf_blocks = config.secret_len.div_ceil(crate::poseidon::RATE).max(1);
    let total_blocks = leaf_blocks + config.depth;
    let r = if config.masked {
        active_rows((16 * total_blocks).max(128))
    } else {
        rows(16 * total_blocks)
    };
    let mut c = Circuit::new(r);
    if config.masked {
        c.masked(true);
    }
    let unit = Poseidon2Unit::new(&mut c, "p2");
    let root: [PublicInput; 10] = std::array::from_fn(|j| c.public_input(&format!("root{j}")));
    let _bound_pub: Vec<PublicInput> = (0..config.bound_len)
        .map(|j| c.public_input(&format!("bound{j}")))
        .collect();
    let secret = Wire::inputs("secret", config.secret_len);
    let path = MerklePath::from_inputs("path", config.depth);
    merkle_membership(&mut c, &unit, "allowlist", &root, &secret, &path, config.depth, config.domains);
    unit.finish(&mut c);

    let compiled = c.compile()?;
    Ok(Allowlist { config, circuit: c, compiled })
}

impl Allowlist {
    /// Static and estimated verification costs for this compiled circuit.
    pub fn report(&self) -> &CostReport {
        &self.compiled.report
    }

    /// Compute the leaf digest `hash(domains.leaf, secret)` natively.
    pub fn leaf(&self, secret: &[u32]) -> [u32; 10] {
        assert_eq!(secret.len(), self.config.secret_len, "allowlist: secret length mismatch");
        native_hash(self.config.domains.leaf, secret)
    }

    /// Build the Merkle root and sibling path for `leaves[index]` natively.
    pub fn proof_for_leaf(&self, leaves: &[[u32; 10]], index: usize) -> ([u32; 10], Vec<[u32; 10]>) {
        merkle_proof(self.config.domains.node, leaves, self.config.depth, index)
    }

    /// Build the trace witness from typed public and private inputs.
    pub fn witness(&self, public: &AllowlistPublic, witness: &AllowlistWitness) -> Result<Trace, WitnessError> {
        assert_eq!(witness.secret.len(), self.config.secret_len, "allowlist: secret length mismatch");
        assert_eq!(witness.siblings.len(), self.config.depth, "allowlist: siblings length mismatch");
        assert_eq!(public.bound.len(), self.config.bound_len, "allowlist: bound length mismatch");
        let bits: Vec<u32> = (0..self.config.depth).map(|l| ((witness.index >> l) & 1) as u32).collect();
        let siblings: Vec<u32> = witness.siblings.iter().flat_map(|s| s.iter().copied()).collect();
        let mut inp = Inputs::new()
            .set_vec("secret", witness.secret.clone())
            .set_vec("path.bits", bits)
            .set_vec("path.siblings", siblings);
        for (j, &v) in public.root.iter().enumerate() {
            inp = inp.set(&format!("root{j}"), v);
        }
        for (j, &v) in public.bound.iter().enumerate() {
            inp = inp.set(&format!("bound{j}"), v);
        }
        self.circuit.witness(&inp)
    }

    /// Check the witness natively and produce a STARK proof.
    pub fn prove(&self, public: &AllowlistPublic, witness: &AllowlistWitness) -> Result<Proof, ProveError> {
        let trace = self.witness(public, witness).map_err(|e| ProveError::Prover(e.to_string()))?;
        self.compiled.prove(&self.circuit, &trace)
    }

    /// Check the witness natively and produce a STARK proof with an explicit randomness seed.
    pub fn prove_with_seed(
        &self,
        public: &AllowlistPublic,
        witness: &AllowlistWitness,
        seed: [u8; 32],
    ) -> Result<Proof, ProveError> {
        let trace = self.witness(public, witness).map_err(|e| ProveError::Prover(e.to_string()))?;
        self.compiled.prove_with_seed(&self.circuit, &trace, seed)
    }

    /// Verify a proof against `public`.
    pub fn verify(&self, public: &AllowlistPublic, proof: &[u8]) -> bool {
        if public.bound.len() != self.config.bound_len {
            return false;
        }
        self.compiled.verify(&public.to_publics(), proof)
    }
}
