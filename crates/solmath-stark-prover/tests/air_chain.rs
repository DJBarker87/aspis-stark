//! Slice b: the Poseidon2-24 hash chain AIR (round macro `POS2`).

mod common;
use solmath_stark::Digest32;
use solmath_stark::NoZk;
use solmath_stark_air::builder::encode;
use solmath_stark_prover::air::{config_from_air, prove_air, AirEvaluator, AirProveError, AirRandomness};
use solmath_stark_prover::prove::ProveError;
use solmath_stark_prover::Sha256;
use common::*;

fn verify(desc: &[u8], pb: &[u8], proof: &[u8]) -> Result<(), solmath_stark::Error> {
    let air = solmath_stark_air::view(desc).unwrap();
    let cfg = config_from_air(&air, Sha256.digest(&[desc]));
    let public: [&[u8]; 1] = [pb];
    solmath_stark::verify(&cfg, &public, proof, &AirEvaluator { air }, &NoZk, Sha256)
}

fn prove(_n: u8, desc: &[u8], trace: &[Vec<u32>], pb: &[u8], unchecked: bool) -> Result<Vec<u8>, AirProveError> {
    let public: [&[u8]; 1] = [pb];
    prove_air(desc, &public, trace, &[], &AirRandomness::Seed([9u8; 32]), unchecked, Sha256).map(|(p, _)| p)
}

#[test]
fn chain_air_proof() {
    let n = 8u8;
    let desc = encode(&chain_air_tight(n, 2, 8, true));
    let init: [u32; 24] = core::array::from_fn(|i| 1000 + 17 * i as u32);
    let (trace, pv) = chain_trace(n, init);
    let pb = pub_bytes(&pv);
    let proof = prove(n, &desc, &trace, &pb, false).expect("honest proof");
    assert_eq!(verify(&desc, &pb, &proof), Ok(()));

    // Tampered state cell and tampered partial-round witness.
    for (col, row) in [(5usize, 16 * 3 + 7), (25, 16 * 9 + 3)] {
        let mut bad = trace.clone();
        bad[col][row] = (bad[col][row] + 1) % 0x7fff_ffff;
        assert!(matches!(prove(n, &desc, &bad, &pb, false), Err(AirProveError::Prove(ProveError::Unsatisfied { .. }))));
        let forced = prove(n, &desc, &bad, &pb, true).expect("forced");
        assert!(verify(&desc, &pb, &forced).is_err());
    }
    // Wrong claimed output.
    let mut pv2 = pv.clone();
    pv2[30] = (pv2[30] + 1) % 0x7fff_ffff;
    assert!(verify(&desc, &pub_bytes(&pv2), &proof).is_err());
    // Flipped proof bytes.
    for o in [20usize, proof.len() / 3, proof.len() / 2, proof.len() - 3] {
        let mut t = proof.clone();
        t[o] ^= 4;
        assert!(verify(&desc, &pb, &t).is_err(), "flip at {o}");
    }
}
