//! Ready-made circuits configured from small structs, without writing constraints.
//!
//! Each template returns a compiled circuit bundled with a typed witness builder,
//! a typed public-input struct, a [`CostReport`](solmath_stark_circuit::CostReport),
//! and `prove` / `verify` helpers:
//!
//! * [`allowlist`]: Merkle allowlist membership with optional transcript-bound payload (`root`,
//!   `bound` public; member secret and path private).
//! * [`claim`]: one-time allowlist claim with an application-scoped nullifier and optional
//!   transcript-bound payload such as a recipient address (`root`, `nullifier`, `bound` public;
//!   secret and path private).
//! * [`preimage`]: Poseidon2-24 hash preimage of configurable length with optional
//!   transcript-bound payload (`digest`, `bound` public; preimage private).
//! * [`range_check`]: committed value inside public bounds `0 <= min <= value <= max < 2^bits`
//!   with optional transcript-bound payload (`commitment`, `min`, `max`, `bound` public; `value`
//!   and `blinding` private).
//!
//! All four templates use distinct nonzero M31 domain separators for leaves, internal Merkle
//! nodes, nullifiers, commitments and preimage hashes, matching `solmath-fields 0.1.0`
//! Poseidon2-24 bit for bit.

pub mod allowlist;
pub mod claim;
pub mod preimage;
pub mod range_check;

pub use allowlist::{allowlist, Allowlist, AllowlistConfig, AllowlistPublic, AllowlistWitness};
pub use claim::{claim, Claim, ClaimConfig, ClaimDomains, ClaimPublic, ClaimWitness};
pub use preimage::{preimage, Preimage, PreimageConfig, PreimagePublic, PreimageWitness};
pub use range_check::{range_check, RangeCheck, RangeCheckConfig, RangeCheckPublic, RangeCheckWitness};

/// Domain separator for Merkle leaf hashes (`"MLEA"`). Matches [`crate::MerkleDomains::default`].
pub const DOMAIN_LEAF: u32 = 0x4d4c_4541;
/// Domain separator for Merkle internal node compressions (`"MNOD"`). Matches [`crate::MerkleDomains::default`].
pub const DOMAIN_NODE: u32 = 0x4d4e_4f44;
/// Domain separator for one-time claim nullifiers (`"NULL"`).
pub const DOMAIN_NULLIFIER: u32 = 0x4e55_4c4c;
/// Domain separator for range-check value commitments (`"COMM"`).
pub const DOMAIN_COMMITMENT: u32 = 0x434f_4d4d;
/// Default domain separator for hash preimage proofs (`"PREI"`).
pub const DOMAIN_PREIMAGE: u32 = 0x5052_4549;

/// Encode a 32-byte value (for example a Solana public key or transaction hash) into
/// nine canonical 30-bit M31 field elements (little-endian bit chunks, 270 bits total;
/// top 14 bits of the ninth element are zero).
pub fn encode_bytes32(bytes: &[u8; 32]) -> [u32; 9] {
    let mut out = [0u32; 9];
    for bit in 0..256 {
        let b = (bytes[bit / 8] >> (bit % 8)) & 1;
        out[bit / 30] |= (b as u32) << (bit % 30);
    }
    out
}

/// Inverse of [`encode_bytes32`]: reconstruct a 32-byte value from nine canonical
/// 30-bit M31 elements, returning `None` if any limb has nonzero bits above its
/// valid width (`>= 2^30` for limbs `0..8`, `>= 2^16` for limb `8`).
pub fn decode_bytes32(limbs: &[u32; 9]) -> Option<[u8; 32]> {
    for &x in &limbs[..8] {
        if x >= (1u32 << 30) {
            return None;
        }
    }
    if limbs[8] >= (1u32 << 16) {
        return None;
    }
    let mut out = [0u8; 32];
    for bit in 0..256 {
        if (limbs[bit / 30] >> (bit % 30)) & 1 != 0 {
            out[bit / 8] |= 1u8 << (bit % 8);
        }
    }
    Some(out)
}

/// Build a Merkle proof `(index, siblings)` for leaf `index` from a complete list of leaf digests.
pub fn merkle_proof(node_domain: u32, leaves: &[[u32; 10]], depth: usize, index: usize) -> ([u32; 10], Vec<[u32; 10]>) {
    assert!(depth >= 1, "merkle_proof: depth >= 1");
    assert!(depth < 64 && index < (1usize << depth), "merkle_proof: index out of range for depth");
    let levels = crate::merkle::native_tree(node_domain, leaves, depth);
    let siblings = (0..depth)
        .map(|l| levels[l].get((index >> l) ^ 1).copied().unwrap_or([0; 10]))
        .collect();
    (levels[depth][0], siblings)
}
