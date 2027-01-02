//! Shared test inputs: the committed prover vectors and two smaller demo proofs written with
//! fixed seeds, and a fixed-seed generator.
#![allow(dead_code)]

use solmath_stark_air::builder::encode;
use solmath_stark_prover::air::{prove_air, AirRandomness};
use solmath_stark_prover::demo::{chain_air_tight, chain_trace, fib_air, fib_trace, pub_bytes};
use solmath_stark_prover::Sha256;
use std::path::PathBuf;

/// One proof case: description, public input (one piece), proof.
#[derive(Clone)]
pub struct Case {
    pub name: String,
    pub air: Vec<u8>,
    pub public: Vec<u8>,
    pub proof: Vec<u8>,
}

fn vector(name: &str) -> Case {
    let d = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../solmath-stark-prover/tests/vectors").join(name);
    let r = |f: &str| std::fs::read(d.join(f)).unwrap();
    Case { name: name.into(), air: r("air.bin"), public: r("public.bin"), proof: r("proof.bin") }
}

/// A demo proof written by the prover with the fixed seed `[n ^ b ^ q; 32]`.
pub fn demo(kind: &str, n: u8, b: u8, q: u8) -> Case {
    let (desc, base, pv): (_, _, Vec<u32>) = if kind == "fib" {
        let (t, pv) = fib_trace(n as u32, 2, 3);
        (fib_air(n, b, q, true), t, pv.to_vec())
    } else {
        let (t, pv) = chain_trace(n, core::array::from_fn(|i| 1000 + 17 * i as u32));
        (chain_air_tight(n, b, q, true), t, pv)
    };
    let air = encode(&desc);
    let public = pub_bytes(&pv);
    let (proof, _) = prove_air(&air, &[&public], &base, &[], &AirRandomness::Seed([n ^ b ^ q; 32]), false, Sha256).expect("prove");
    Case { name: format!("{kind}-n{n}-b{b}-q{q}"), air, public, proof }
}

/// The four proof cases of the tests: Fibonacci and Poseidon2 chain, two sizes each.
pub fn cases() -> Vec<Case> {
    vec![vector("fib-n12-b13"), demo("fib", 8, 8, 20), vector("chain-n10-b14"), demo("chain", 8, 9, 20)]
}

/// SplitMix64.
pub struct Rng(pub u64);
impl Rng {
    pub fn next(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9e37_79b9_7f4a_7c15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
        z ^ (z >> 31)
    }
    pub fn below(&mut self, n: usize) -> usize {
        (self.next() % n as u64) as usize
    }
}
