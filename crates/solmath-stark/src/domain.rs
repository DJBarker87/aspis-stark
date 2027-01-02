//! The committed circle domain and M31 helpers on canonical `u32` values.
//!
//! The domain has `2^L` points, `L = log_rows + log_blowup <= MAX_LOG_DOMAIN = 28`, grouped
//! in `2^(L-2)` four-point fibres. The fibre point of index `u` is
//! `g^(2^(30-L) + 2^(32-L) rev_{L-2}(u))` for the generator `g = 2 + 1268011823 i` of the
//! order-`2^31` circle group. For `u < 2^(L-2)`, `2^(32-L) rev_{L-2}(u) = 16 rev26(u)
//! = 512 rev21(u mod 2^21) + 16 rev5(u >> 21)`: `TABLE_A`, `TABLE_B` (the `L = 23` tables)
//! give the first term and `TABLE_C` the second (identity for `L <= 23`), and one correction
//! factor `g^(2^(30-L) - 128)` moves the base point. The circle group order `2^31` bounds
//! `L` by 30; 28 is the limit of the wire format and the tables (`u < 2^26`).

use crate::domain_tables::{TABLE_A, TABLE_B, TABLE_C};
use crate::field::P_U64;

pub const P32: u32 = 0x7fff_ffff;

#[inline(always)]
pub fn mulm(a: u32, b: u32) -> u32 {
    ((a as u64 * b as u64) % P_U64) as u32
}
#[inline(always)]
pub fn subm(a: u32, b: u32) -> u32 {
    ((a as u64 + P_U64 - b as u64) % P_U64) as u32
}
#[inline(always)]
pub fn addm(a: u32, b: u32) -> u32 {
    ((a as u64 + b as u64) % P_U64) as u32
}
/// `2x^2 - 1`.
#[inline(always)]
pub fn doublem(x: u32) -> u32 {
    let xx = x as u64 * x as u64;
    ((2 * xx + P_U64 - 1) % P_U64) as u32
}

/// `(a + b i)(c + d i)` over M31, the aspis-core `CM31::mul` formula.
#[inline(always)]
pub fn cmul(x: (u32, u32), y: (u32, u32)) -> (u32, u32) {
    let (a, b, c, d) = (x.0 as u64, x.1 as u64, y.0 as u64, y.1 as u64);
    let re = ((a * c + P_U64 * P_U64 - b * d) % P_U64) as u32;
    let im = ((a * d + b * c) % P_U64) as u32;
    (re, im)
}

fn cpow(mut a: (u32, u32), mut e: u64) -> (u32, u32) {
    let mut r = (1u32, 0u32);
    while e != 0 {
        if e & 1 != 0 {
            r = cmul(r, a);
        }
        a = cmul(a, a);
        e >>= 1;
    }
    r
}

/// Correction factor for a `2^log_domain`-point domain (`None` for `L = 23`).
pub fn correction(log_domain: u32) -> Option<(u32, u32)> {
    if log_domain == 23 {
        None
    } else {
        // g^(2^(30-L) - 128); the exponent is taken modulo the group order 2^31.
        let e = ((1u64 << (30 - log_domain)) + (1u64 << 31) - 128) % (1u64 << 31);
        Some(cpow((2, 1268011823), e))
    }
}

/// Fibre point `(x, y)` of fibre index `u < 2^(L-2)`.
#[inline(always)]
pub fn fibre_point(u: usize, corr: Option<(u32, u32)>) -> (u32, u32) {
    let left = TABLE_A[u & 2047];
    let right = TABLE_B[(u >> 11u32) & 1023];
    let mut p = cmul(left, right);
    let high = (u >> 21u32) & 31;
    if high != 0 {
        p = cmul(p, TABLE_C[high]);
    }
    match corr {
        None => p,
        Some(c) => cmul(p, c),
    }
}

/// Line node `2 x_u^2 - 1`.
#[inline(always)]
pub fn line_node(u: usize, corr: Option<(u32, u32)>) -> u32 {
    doublem(fibre_point(u, corr).0)
}

#[cfg(test)]
mod tests {
    use super::*;

    fn rev(x: u64, bits: u32) -> u64 {
        x.reverse_bits() >> (64 - bits)
    }

    /// The factored fibre point equals `g^(2^(30-L) + 2^(32-L) rev_{L-2}(u))` for every
    /// domain size up to `2^28`, at the ends and at spread indices.
    #[test]
    fn fibre_point_matches_exponent_formula() {
        for l in 10u32..=28 {
            let corr = correction(l);
            let fibres = 1u64 << (l - 2);
            let mut us: std::vec::Vec<u64> = (0..16).chain(fibres - 16..fibres).collect();
            let mut x = 0x9e37_79b9_7f4a_7c15u64;
            for _ in 0..200 {
                x = x.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
                us.push((x >> 20) % fibres);
            }
            for u in us {
                let e = ((1u64 << (30 - l)) + (rev(u, l - 2) << (32 - l))) % (1u64 << 31);
                assert_eq!(fibre_point(u as usize, corr), cpow((2, 1268011823), e), "L={l} u={u}");
            }
        }
    }
}
