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
use solmath_stark::field::ordinary_sample_f;
use solmath_stark::{Config, Digest32, ZkWeights};

pub const MASK_COLUMN_DOMAIN: &[u8] = b"ASPIS-STARK:PROVER:MASK-COLUMN";

/// `U - (U mod p^5)` for `U = 2^256`, little-endian 64-bit limbs (the V2 bound
/// `UNIFORM_F_LIMIT_LE_U64` of `f5w24_prover.rs`): a 256-bit block below it reduces to a
/// uniform element of `F` through `ordinary_sample_f`.
const UNIFORM_F_LIMIT_LE_U64: [u64; 4] = [
    0x0000_4fff_ffff_dd00,
    0x0000_1bff_ffff_ba00,
    0xffff_ffff_ffff_fba0,
    0xffff_ffff_ffff_ffff,
];

fn rd_u64_le(block: &[u8; 32], off: usize) -> u64 {
    u64::from_le_bytes([
        block[off],
        block[off + 1],
        block[off + 2],
        block[off + 3],
        block[off + 4],
        block[off + 5],
        block[off + 6],
        block[off + 7],
    ])
}

pub(crate) fn below_limit(block: &[u8; 32]) -> bool {
    let x = [
        rd_u64_le(block, 0),
        rd_u64_le(block, 8),
        rd_u64_le(block, 16),
        rd_u64_le(block, 24),
    ];
    let mut i = 4usize;
    let mut decided = false;
    let mut res = false;
    while i > 0 && !decided {
        i -= 1;
        if x[i] != UNIFORM_F_LIMIT_LE_U64[i] {
            res = x[i] < UNIFORM_F_LIMIT_LE_U64[i];
            decided = true;
        }
    }
    res
}

fn uniform_f_block<H: Digest32>(hash: H, seed: &[u8; 32], row: u32, t: u8) -> [u8; 32] {
    let row_bytes = row.to_le_bytes();
    let tb = [t];
    hash.digest(&[MASK_COLUMN_DOMAIN, seed, &row_bytes, &tb])
}

/// Uniform element of `F` for `(seed, row)`: the first accepted block of
/// `H(MASK_COLUMN_DOMAIN || seed || u32le(row) || [t])`, `t = 0, 1, ...` (a block is
/// rejected with probability below `2^-46`).
pub fn uniform_f<H: Digest32>(hash: H, seed: &[u8; 32], row: u32) -> F {
    let mut t = 0u8;
    let mut done = false;
    let mut out = F::ZERO;
    while !done {
        let b = uniform_f_block(hash, seed, row, t);
        if below_limit(&b) {
            out = ordinary_sample_f(&b);
            done = true;
        } else {
            t = t.wrapping_add(1);
        }
    }
    out
}

/// The mask column of `2^log_rows` rows drawn from `seed`.
pub fn mask_column<H: Digest32>(hash: H, seed: &[u8; 32], log_rows: u32) -> Vec<F> {
    let s = hash.digest(&[b"ASPIS-STARK:PROVER:MASK-SEED", seed]);
    let count = 1u32 << log_rows;
    let mut out = Vec::with_capacity(count as usize);
    let mut r = 0u32;
    while r < count {
        out.push(uniform_f(hash, &s, r));
        r += 1;
    }
    out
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

    fn oracle_below_limit(block: &[u8; 32]) -> bool {
        let x: [u64; 4] =
            core::array::from_fn(|i| u64::from_le_bytes(block[8 * i..8 * i + 8].try_into().unwrap()));
        for i in (0..4).rev() {
            if x[i] != UNIFORM_F_LIMIT_LE_U64[i] {
                return x[i] < UNIFORM_F_LIMIT_LE_U64[i];
            }
        }
        false
    }

    fn oracle_uniform_f<H: Digest32>(hash: H, seed: &[u8; 32], row: u32) -> F {
        let mut t = 0u8;
        loop {
            let b = hash.digest(&[MASK_COLUMN_DOMAIN, seed, &row.to_le_bytes(), &[t]]);
            if oracle_below_limit(&b) {
                return ordinary_sample_f(&b);
            }
            t = t.wrapping_add(1);
        }
    }

    #[test]
    fn mask_column_is_seeded_and_fresh() {
        let a = mask_column(Sha256, &[1; 32], 8);
        assert_eq!(a, mask_column(Sha256, &[1; 32], 8));
        let b = mask_column(Sha256, &[2; 32], 8);
        assert!(a.iter().zip(&b).all(|(x, y)| x != y));
        let mut s: Vec<[u32; 5]> = a.iter().map(|x| x.0).collect();
        s.sort();
        s.dedup();
        assert_eq!(s.len(), 256);
        assert!(a.iter().all(|x| x.0.iter().all(|&l| l < 0x7fff_ffff)));
    }

    #[test]
    fn below_limit_and_uniform_f_match_oracle() {
        let mut limit_bytes = [0u8; 32];
        for i in 0..4 {
            limit_bytes[8 * i..8 * i + 8].copy_from_slice(&UNIFORM_F_LIMIT_LE_U64[i].to_le_bytes());
        }
        assert_eq!(below_limit(&limit_bytes), oracle_below_limit(&limit_bytes));
        assert!(!below_limit(&limit_bytes));
        // Flip every byte around the boundary and random blocks.
        for pos in 0..32 {
            for delta in [0u8, 1, 2, 0x7f, 0x80, 0xfe, 0xff] {
                let mut blk = limit_bytes;
                blk[pos] = blk[pos].wrapping_add(delta);
                assert_eq!(below_limit(&blk), oracle_below_limit(&blk), "pos={pos} delta={delta}");
            }
        }
        for seed_b in 0..8u8 {
            let seed = [seed_b; 32];
            for row in 0..128u32 {
                assert_eq!(uniform_f(Sha256, &seed, row), oracle_uniform_f(Sha256, &seed, row));
            }
        }
    }
}
