#![allow(dead_code)]
//! Shared test helpers: a deterministic generator and a reference
//! multilinear evaluation of trace columns at the opening points.

pub mod p2;

use aspis_stark_air::builder::Protocol;
use aspis_stark_air::field::{Quintic, F};

pub const P: u32 = 0x7fff_ffff;

pub struct Rng(pub u64);
impl Rng {
    pub fn u64(&mut self) -> u64 {
        self.0 = self
            .0
            .wrapping_mul(6364136223846793005)
            .wrapping_add(1442695040888963407);
        let mut x = self.0;
        x ^= x >> 29;
        x = x.wrapping_mul(0xbf58476d1ce4e5b9);
        x ^ (x >> 32)
    }
    pub fn m31(&mut self) -> u32 {
        (self.u64() % P as u64) as u32
    }
    pub fn f(&mut self) -> F {
        Quintic([self.m31(), self.m31(), self.m31(), self.m31(), self.m31()])
    }
    pub fn below(&mut self, n: u64) -> u64 {
        self.u64() % n
    }
}

pub fn lift(k: u32) -> F {
    Quintic([k % P, 0, 0, 0, 0])
}

/// `eq_row(x, r)` with `x_0` the most significant bit.
pub fn eq_row(x: &[F], r: usize) -> F {
    let n = x.len();
    let mut acc = F::ONE;
    for j in 0..n {
        let bit = (r >> (n - 1 - j)) & 1;
        acc = acc.mul(if bit == 1 { x[j] } else { F::ONE.sub(x[j]) });
    }
    acc
}

pub fn successor_point(x: &[F]) -> Vec<F> {
    let n = x.len();
    let mut s = x.to_vec();
    let mut carry = F::ONE;
    for j in (0..n).rev() {
        let bc = x[j].mul(carry);
        s[j] = x[j].add(carry).sub(bc.add(bc));
        carry = bc;
    }
    s
}

pub fn xor_point(x: &[F], mask: u32) -> Vec<F> {
    let n = x.len();
    let mut s = x.to_vec();
    for j in 0..n {
        if (mask >> (n - 1 - j)) & 1 == 1 {
            s[j] = F::ONE.sub(x[j]);
        }
    }
    s
}

/// Multilinear extension of a column at `pt`.
pub fn mle(col: &[F], pt: &[F]) -> F {
    let mut acc = F::ZERO;
    for (r, v) in col.iter().enumerate() {
        acc = acc.add(eq_row(pt, r).mul(*v));
    }
    acc
}

pub fn bits_point(r: usize, n: usize) -> Vec<F> {
    (0..n).map(|j| lift(((r >> (n - 1 - j)) & 1) as u32)).collect()
}

pub fn pub_bytes(vals: &[u32]) -> Vec<u8> {
    let mut o = Vec::new();
    for v in vals {
        o.extend_from_slice(&v.to_le_bytes());
    }
    o
}

/// Protocol parameters of the V2 payment verifier with `post_c2` challenges,
/// no challenges before C2, no zero knowledge, zerocheck point at 0 and the
/// combination challenge right after it.
pub fn plain_protocol(log_rows: u8, sumcheck_degree: u8) -> Protocol {
    Protocol {
        log_blowup: 13,
        queries: 21,
        query_blocks: 8,
        query_draws: 64,
        ood_points: 3,
        ood_max_attempts: 16,
        sumcheck_degree,
        pre_c2: 0,
        post_c2: log_rows + 1,
        zk: None,
        zc: 0,
        theta: log_rows as u16,
        slot_nodes: [347, 347, 307],
        fold_log_arity: [2, 2],
        magic: *b"ASPISAIR",
        variant: 1,
        lanes: 0,
        helpers: 0,
        links: 0,
        link_degree: 0,
        seed_domain: b"aspis-stark-air test seed".to_vec(),
        opening_domain: b"aspis-stark-air test opening".to_vec(),
    }
}
