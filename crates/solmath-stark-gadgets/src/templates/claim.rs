//! Ready-made one-time claim with application-scoped nullifier template.

use crate::merkle::{merkle_membership, MerkleDomains, MerklePath};
use crate::poseidon::{hash, native_hash};
use crate::templates::{merkle_proof, DOMAIN_LEAF, DOMAIN_NODE, DOMAIN_NULLIFIER};
use crate::{Poseidon2Unit, Wire};
use solmath_stark_circuit::{
    active_rows, rows, Cell, Circuit, CompileError, Compiled, CostReport, Inputs, Proof, ProveError, PublicInput,
    Trace, WitnessError, P,
};

/// Distinct nonzero hash domains for the [`claim`] template.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ClaimDomains {
    pub leaf: u32,
    pub node: u32,
    pub nullifier: u32,
}

impl Default for ClaimDomains {
    fn default() -> Self {
        ClaimDomains { leaf: DOMAIN_LEAF, node: DOMAIN_NODE, nullifier: DOMAIN_NULLIFIER }
    }
}

/// Configuration for the [`claim`] one-time allowlist claim template.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ClaimConfig {
    /// Fixed depth of the binary Merkle tree (`depth >= 1`). Default: `20` (up to `2^20` members).
    pub depth: usize,
    /// Number of M31 field elements in each member's private secret (`secret_len >= 1`).
    /// Default: `10` (~310 bits).
    pub secret_len: usize,
    /// Application identifier hashed with the secret to derive the nullifier, so one secret
    /// yields a distinct nullifier per application (`app_id < P`). Default: `1`.
    pub app_id: u32,
    /// Number of public M31 elements for an optional bound payload (for example `9` for a
    /// 32-byte recipient address encoded via [`crate::templates::encode_bytes32`], or `0` to
    /// omit). Default: `9`.
    pub bound_len: usize,
    /// Distinct nonzero domains for leaves, internal Merkle nodes, and nullifiers.
    pub domains: ClaimDomains,
    /// Enable version-2 prefix masking (`FLAG_PREFIX`, zero-knowledge witness hiding).
    /// Default: `true`.
    pub masked: bool,
}

impl Default for ClaimConfig {
    fn default() -> Self {
        ClaimConfig {
            depth: 20,
            secret_len: 10,
            app_id: 1,
            bound_len: 9,
            domains: ClaimDomains::default(),
            masked: true,
        }
    }
}

/// Public inputs of a one-time claim proof.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ClaimPublic {
    /// The 10-element Poseidon2-24 Merkle root of the allowlist.
    pub root: [u32; 10],
    /// The 10-element application-scoped nullifier `hash(nullifier_domain, [secret..., app_id])`.
    pub nullifier: [u32; 10],
    /// Optional transcript-bound payload (`config.bound_len` M31 elements), such as a recipient
    /// address split into field elements.
    pub bound: Vec<u32>,
}

impl ClaimPublic {
    /// Public-input vector in the circuit's declaration order (`root || nullifier || bound`).
    pub fn to_publics(&self) -> Vec<u32> {
        let mut out = Vec::with_capacity(20 + self.bound.len());
        out.extend_from_slice(&self.root);
        out.extend_from_slice(&self.nullifier);
        out.extend_from_slice(&self.bound);
        out
    }
}

/// Private witness for a one-time claim proof.
#[derive(Clone, Debug)]
pub struct ClaimWitness {
    /// The claimant's private secret (`config.secret_len` M31 elements).
    pub secret: Vec<u32>,
    /// Zero-based leaf index in the Merkle tree (`0 <= index < 2^depth`).
    pub index: u64,
    /// Sibling digests from leaf level (`0`) to root level (`depth - 1`).
    pub siblings: Vec<[u32; 10]>,
}

/// Compiled one-time claim circuit.
///
/// # Statement established by a verified proof
///
/// A proof verified against [`ClaimPublic`] under this compiled circuit's AIR id establishes
/// that:
///
/// 1. The prover knows a private vector `secret` of `config.secret_len` canonical M31 elements,
///    a depth-`config.depth` bit vector `index_bits in {0, 1}^depth`, and `config.depth` sibling
///    digests `siblings[0..depth]` in `M31^10` such that:
///    ```text
///    leaf = hash(config.domains.leaf, secret)
///    merkle_root(config.domains.node, leaf, index_bits, siblings) == public.root
///    ```
/// 2. For the **same** `secret`, the public nullifier equals the application-scoped hash:
///    ```text
///    public.nullifier == hash(config.domains.nullifier, secret || [config.app_id])
///    ```
///    where `hash` and `compress` are `solmath-fields 0.1.0` width-24 Poseidon2 over
///    `M31 = Z/(2^31 - 1)` with pairwise distinct nonzero domains `leaf`, `node`, `nullifier`.
/// 3. The public payload `public.bound` (length `config.bound_len`, canonical M31 elements)
///    is hashed into the Fiat-Shamir transcript seed alongside the AIR id, `public.root`,
///    and `public.nullifier`, so a verified proof cannot be replayed for a different `bound`
///    value.
pub struct Claim {
    pub config: ClaimConfig,
    pub circuit: Circuit,
    pub compiled: Compiled,
}

/// Compile a one-time claim circuit for `config`.
///
/// See [`Claim`] for the exact statement established by a verified proof.
pub fn claim(config: ClaimConfig) -> Result<Claim, CompileError> {
    assert!(config.depth >= 1, "claim: depth must be at least 1");
    assert!(config.secret_len >= 1, "claim: secret_len must be at least 1");
    assert!(config.app_id < P, "claim: app_id must be < P");
    let d = config.domains;
    assert!(
        d.leaf != 0
            && d.node != 0
            && d.nullifier != 0
            && d.leaf < P
            && d.node < P
            && d.nullifier < P
            && d.leaf != d.node
            && d.leaf != d.nullifier
            && d.node != d.nullifier,
        "claim: leaf, node, and nullifier domains must be pairwise distinct, nonzero, and < P"
    );

    let nf_blocks = (config.secret_len + 1).div_ceil(crate::poseidon::RATE).max(1);
    let leaf_blocks = config.secret_len.div_ceil(crate::poseidon::RATE).max(1);
    // When `secret` and `app_id` fit in a single rate-14 block (`secret_len <= 13`),
    // both hashes read `secret` from lanes `0..secret_len` of their input rows and are
    // tied together by one `copy_tuple` (zero extra columns, no dummy block).
    // Larger secrets fall back to a shared `secret` column and scalar copy links.
    let single_block_secret = config.secret_len < crate::poseidon::RATE;
    let total_blocks = if single_block_secret {
        nf_blocks + leaf_blocks + config.depth
    } else {
        1 + nf_blocks + leaf_blocks + config.depth
    };
    let r = if config.masked {
        active_rows((16 * total_blocks).max(128))
    } else {
        rows(16 * total_blocks)
    };
    assert!(
        config.secret_len <= r.count(),
        "claim: secret_len exceeds trace row count"
    );

    let mut c = Circuit::new(r);
    if config.masked {
        c.masked(true);
    }
    let root: [PublicInput; 10] = std::array::from_fn(|j| c.public_input(&format!("root{j}")));
    let nullifier_pub: [PublicInput; 10] = std::array::from_fn(|j| c.public_input(&format!("nullifier{j}")));
    let _bound_pub: Vec<PublicInput> = (0..config.bound_len)
        .map(|j| c.public_input(&format!("bound{j}")))
        .collect();

    let unit = Poseidon2Unit::new(&mut c, "p2");

    if single_block_secret {
        // Block 0: nullifier = hash(domains.nullifier, [secret..., app_id]).
        let secret_nf = Wire::inputs("secret", config.secret_len);
        let mut nf_msg = Vec::with_capacity(config.secret_len + 1);
        nf_msg.extend(secret_nf);
        nf_msg.push(Wire::constant(config.app_id));
        let nf = hash(&mut c, &unit, d.nullifier, &nf_msg);
        for j in 0..10 {
            let cell = nf[j].cell_ref().unwrap();
            c.on_row(cell.row, cell.col.eq(nullifier_pub[j])).named(format!("claim: nullifier {j}"));
        }

        // Block 1..: allowlist membership using a fresh Wire copy of `secret` on row 16,
        // tied to block 0 row 0 by a single LogUp tuple link.
        let secret_leaf = Wire::inputs("secret", config.secret_len);
        let path = MerklePath::from_inputs("path", config.depth);
        merkle_membership(
            &mut c,
            &unit,
            "claim",
            &root,
            &secret_leaf,
            &path,
            config.depth,
            MerkleDomains { leaf: d.leaf, node: d.node },
        );
        let secret_cols: Vec<_> = (0..config.secret_len).map(|j| unit.col(j)).collect();
        c.copy_tuple(0, &secret_cols, 16, &secret_cols);
    } else {
        // Multi-block secret fallback: store `secret` in one shared column so both hashes
        // copy from the exact same committed cells without exceeding 4 copy sources per row.
        let nl = c.trace_rows().log2() / 2;
        let stride = if config.secret_len * (1usize << nl) <= r.count() { 1usize << nl } else { 1 };
        let secret_col = c.column("secret");
        let secret_len = config.secret_len;
        c.assign(secret_col, move |ctx| {
            let row = ctx.row();
            if row % stride == 0 && row / stride < secret_len {
                ctx.input_vec("secret")[row / stride]
            } else {
                0
            }
        });
        let secret_wires: Vec<Wire> = (0..config.secret_len)
            .map(|j| Wire::cell(Cell { col: secret_col, row: j * stride }, move |ctx| ctx.input_vec("secret")[j]))
            .collect();

        let _pad = unit.alloc_block();

        let mut nf_msg = Vec::with_capacity(config.secret_len + 1);
        nf_msg.extend(secret_wires.iter().cloned());
        nf_msg.push(Wire::constant(config.app_id));
        let nf = hash(&mut c, &unit, d.nullifier, &nf_msg);
        for j in 0..10 {
            let cell = nf[j].cell_ref().unwrap();
            c.on_row(cell.row, cell.col.eq(nullifier_pub[j])).named(format!("claim: nullifier {j}"));
        }

        let path = MerklePath::from_inputs("path", config.depth);
        merkle_membership(
            &mut c,
            &unit,
            "claim",
            &root,
            &secret_wires,
            &path,
            config.depth,
            MerkleDomains { leaf: d.leaf, node: d.node },
        );
    }

    unit.finish(&mut c);

    let compiled = c.compile()?;
    Ok(Claim { config, circuit: c, compiled })
}

impl Claim {
    /// Static and estimated verification costs for this compiled circuit.
    pub fn report(&self) -> &CostReport {
        &self.compiled.report
    }

    /// Compute the leaf digest `hash(domains.leaf, secret)` natively.
    pub fn leaf(&self, secret: &[u32]) -> [u32; 10] {
        assert_eq!(secret.len(), self.config.secret_len, "claim: secret length mismatch");
        native_hash(self.config.domains.leaf, secret)
    }

    /// Compute the application-scoped nullifier `hash(domains.nullifier, [secret..., app_id])` natively.
    pub fn nullifier(&self, secret: &[u32]) -> [u32; 10] {
        assert_eq!(secret.len(), self.config.secret_len, "claim: secret length mismatch");
        let mut msg = Vec::with_capacity(secret.len() + 1);
        msg.extend_from_slice(secret);
        msg.push(self.config.app_id);
        native_hash(self.config.domains.nullifier, &msg)
    }

    /// Build the Merkle root and sibling path for `leaves[index]` natively.
    pub fn proof_for_leaf(&self, leaves: &[[u32; 10]], index: usize) -> ([u32; 10], Vec<[u32; 10]>) {
        merkle_proof(self.config.domains.node, leaves, self.config.depth, index)
    }

    /// Build the trace witness from typed public and private inputs.
    pub fn witness(&self, public: &ClaimPublic, witness: &ClaimWitness) -> Result<Trace, WitnessError> {
        assert_eq!(witness.secret.len(), self.config.secret_len, "claim: secret length mismatch");
        assert_eq!(witness.siblings.len(), self.config.depth, "claim: siblings length mismatch");
        assert_eq!(public.bound.len(), self.config.bound_len, "claim: bound length mismatch");
        let bits: Vec<u32> = (0..self.config.depth).map(|l| ((witness.index >> l) & 1) as u32).collect();
        let siblings: Vec<u32> = witness.siblings.iter().flat_map(|s| s.iter().copied()).collect();
        let mut inp = Inputs::new()
            .set_vec("secret", witness.secret.clone())
            .set_vec("path.bits", bits)
            .set_vec("path.siblings", siblings);
        for (j, &v) in public.root.iter().enumerate() {
            inp = inp.set(&format!("root{j}"), v);
        }
        for (j, &v) in public.nullifier.iter().enumerate() {
            inp = inp.set(&format!("nullifier{j}"), v);
        }
        for (j, &v) in public.bound.iter().enumerate() {
            inp = inp.set(&format!("bound{j}"), v);
        }
        self.circuit.witness(&inp)
    }

    /// Check the witness natively and produce a STARK proof.
    pub fn prove(&self, public: &ClaimPublic, witness: &ClaimWitness) -> Result<Proof, ProveError> {
        let trace = self.witness(public, witness).map_err(|e| ProveError::Prover(e.to_string()))?;
        self.compiled.prove(&self.circuit, &trace)
    }

    /// Check the witness natively and produce a STARK proof with an explicit randomness seed.
    pub fn prove_with_seed(
        &self,
        public: &ClaimPublic,
        witness: &ClaimWitness,
        seed: [u8; 32],
    ) -> Result<Proof, ProveError> {
        let trace = self.witness(public, witness).map_err(|e| ProveError::Prover(e.to_string()))?;
        self.compiled.prove_with_seed(&self.circuit, &trace, seed)
    }

    /// Verify a proof against `public`.
    pub fn verify(&self, public: &ClaimPublic, proof: &[u8]) -> bool {
        if public.bound.len() != self.config.bound_len {
            return false;
        }
        self.compiled.verify(&public.to_publics(), proof)
    }
}
