//! Seed expansion for unflagged AIRs with a mask column. Prefix AIRs use
//! `prefix.rs` for their field draws and mask. See `MASKING.md`.
//!
//! From one 32-byte secret seed: the leaf-salt seeds of the three trees
//! (`SaltSeeds::from_seed`) and the values of the mask column, one uniform element of `F`
//! per row. The sumcheck mask is zero, matching the core's `NoZk` weights, so the mask
//! column enters the proof only through the commitment, the batched openings and the OOD
//! evaluations.

use crate::prove::{ProverZk, SaltSeeds};
use crate::F;
use aspis_stark::field::ordinary_sample_f;
use aspis_stark::{Config, Digest32, ZkWeights};

pub const MASK_COLUMN_DOMAIN: &[u8] = b"ASPIS-STARK:PROVER:MASK-COLUMN";

/// `U - (U mod p^5)` for `U = 2^256`, little-endian 64-bit limbs (the V2 bound
/// `UNIFORM_F_LIMIT_LE_U64` of `f5w24_prover.rs`): a 256-bit block below it reduces to a
/// uniform element of `F` through `ordinary_sample_f`.
const UNIFORM_F_LIMIT_LE_U64: [u64; 4] = [0x0000_4fff_ffff_dd00, 0x0000_1bff_ffff_ba00, 0xffff_ffff_ffff_fba0, 0xffff_ffff_ffff_ffff];

pub(crate) fn below_limit(block: &[u8; 32]) -> bool {
    let x: [u64; 4] = core::array::from_fn(|i| u64::from_le_bytes(block[8 * i..8 * i + 8].try_into().unwrap()));
    for i in (0..4).rev() {
        if x[i] != UNIFORM_F_LIMIT_LE_U64[i] {
            return x[i] < UNIFORM_F_LIMIT_LE_U64[i];
        }
    }
    false
}

/// Uniform element of `F` for `(seed, row)`: the first accepted block of
/// `H(MASK_COLUMN_DOMAIN || seed || u32le(row) || [t])`, `t = 0, 1, ...` (a block is
/// rejected with probability below `2^-46`).
pub fn uniform_f<H: Digest32>(hash: H, seed: &[u8; 32], row: u32) -> F {
    let mut t = 0u8;
    loop {
        let b = hash.digest(&[MASK_COLUMN_DOMAIN, seed, &row.to_le_bytes(), &[t]]);
        if below_limit(&b) {
            return ordinary_sample_f(&b);
        }
        t = t.wrapping_add(1);
    }
}

/// The mask column of `2^log_rows` rows drawn from `seed`.
pub fn mask_column<H: Digest32>(hash: H, seed: &[u8; 32], log_rows: u32) -> Vec<F> {
    let s = hash.digest(&[b"ASPIS-STARK:PROVER:MASK-SEED", seed]);
    (0..1u32 << log_rows).map(|r| uniform_f(hash, &s, r)).collect()
}

/// Salt seeds and mask column of one proof.
pub fn from_seed<H: Digest32>(hash: H, seed: &[u8; 32], log_rows: u32) -> (SaltSeeds, Vec<F>) {
    (SaltSeeds::from_seed(hash, seed), mask_column(hash, seed, log_rows))
}

/// A zero sumcheck mask and zero boundary functional over `2^n` rows: the prover side of the
/// core's `NoZk` weights (which this type also implements). With it the mask column's values
/// are free; [`mask_column`] fills them.
pub struct ZeroMask(pub usize);

impl ZkWeights for ZeroMask {
    fn accumulate(&self, _cfg: &Config, _m: &mut [[F; 4]; 4], _alpha: &[F], _eq: &[F], _k: F) {}
}

impl ProverZk for ZeroMask {
    fn mask_sum(&self) -> F {
        F::ZERO
    }
    fn mask_at(&self, _x: &[F]) -> F {
        F::ZERO
    }
    fn mask_weights(&self, _alpha: &[F]) -> Vec<F> {
        vec![F::ZERO; 1 << self.0]
    }
    fn boundary_weights(&self) -> Vec<F> {
        vec![F::ZERO; 1 << self.0]
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::Sha256;

    #[test]
    fn mask_column_is_seeded_and_fresh() {
        let a = mask_column(Sha256, &[1; 32], 8);
        assert_eq!(a, mask_column(Sha256, &[1; 32], 8));
        let b = mask_column(Sha256, &[2; 32], 8);
        assert!(a.iter().zip(&b).all(|(x, y)| x != y));
        // Distinct rows, canonical limbs.
        let mut s: Vec<[u32; 5]> = a.iter().map(|x| x.0).collect();
        s.sort();
        s.dedup();
        assert_eq!(s.len(), 256);
        assert!(a.iter().all(|x| x.0.iter().all(|&l| l < 0x7fff_ffff)));
    }
}
