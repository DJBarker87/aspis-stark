//! Slice a: the two-column Fibonacci AIR, proved from its description and verified by the
//! parametrised core with the AIR interpreter as evaluator.

mod common;
use solmath_stark::NoZk;
use solmath_stark_air::builder::encode;
use solmath_stark_prover::air::{config_from_air, prove_air, AirEvaluator, AirProveError, AirRandomness};
use solmath_stark_prover::prove::ProveError;
use solmath_stark_prover::Sha256;
use solmath_stark::Digest32;
use common::*;

const N: u8 = 8;
const B: u8 = 2;
const Q: u8 = 8;

fn verify(desc: &[u8], pb: &[u8], proof: &[u8]) -> Result<(), solmath_stark::Error> {
    let air = solmath_stark_air::view(desc).unwrap();
    let cfg = config_from_air(&air, Sha256.digest(&[desc]));
    let public: [&[u8]; 1] = [pb];
    solmath_stark::verify(&cfg, &public, proof, &AirEvaluator { air }, &NoZk, Sha256)
}

fn prove(desc: &[u8], _zk: bool, trace: &[Vec<u32>], pb: &[u8], unchecked: bool) -> Result<Vec<u8>, AirProveError> {
    let public: [&[u8]; 1] = [pb];
    prove_air(desc, &public, trace, &[], &AirRandomness::Seed([5u8; 32]), unchecked, Sha256).map(|(p, _)| p)
}

fn case(zk: bool) {
    let desc = encode(&fib_air(N, B, Q, zk));
    let (trace, pv) = fib_trace(N as u32, 2, 3);
    let pb = pub_bytes(&pv);
    let proof = prove(&desc, zk, &trace, &pb, false).expect("honest proof");
    assert_eq!(verify(&desc, &pb, &proof), Ok(()), "honest proof rejected");

    // Tampered trace: the prover refuses, and a proof forced from it is rejected.
    let mut bad = trace.clone();
    bad[1][77] = (bad[1][77] + 1) % 0x7fff_ffff;
    assert!(matches!(prove(&desc, zk, &bad, &pb, false), Err(AirProveError::Prove(ProveError::Unsatisfied { .. }))));
    let forced = prove(&desc, zk, &bad, &pb, true).expect("forced proof");
    assert!(verify(&desc, &pb, &forced).is_err(), "proof of a tampered trace accepted");

    // Tampered public input.
    let mut pv2 = pv;
    pv2[2] = (pv2[2] + 1) % 0x7fff_ffff;
    assert!(verify(&desc, &pub_bytes(&pv2), &proof).is_err(), "wrong public input accepted");

    // Tampered proof: one byte in every section.
    let air = solmath_stark_air::view(&desc).unwrap();
    let cfg = config_from_air(&air, Sha256.digest(&[&desc[..]]));
    let lay = solmath_stark::layout::Layout::new(&cfg);
    let offsets = [
        lay.off_semantic + 3,
        lay.off_semantic + 40,
        lay.off_semantic + lay.semantic_bytes - 7,
        lay.off_ood + 5,
        lay.off_round0 + 1,
        lay.off_folded_root + 2,
        lay.off_round1 + 3,
        lay.off_final + 4,
        lay.off_openings + 1,
        lay.off_openings + lay.c1_leaf + 2,
        lay.off_openings + lay.c1_leaf + lay.c2_leaf + 3,
        lay.off_openings + lay.opening - 5,
        lay.off_nodes + 6,
        lay.off_certificate + 2,
        lay.off_geometry + 1,
        lay.proof_bytes - 1,
    ];
    for &o in &offsets {
        let mut t = proof.clone();
        t[o] ^= 0x01;
        assert!(verify(&desc, &pb, &t).is_err(), "flip at {o} accepted");
    }
    // A different AIR (same circuit, other blowup) does not accept the proof.
    let other = encode(&fib_air(N, B + 1, Q, zk));
    assert!(verify(&other, &pb, &proof).is_err());
}

#[test]
fn fib_air_zk_path() {
    case(true);
}

#[test]
fn fib_air_no_zk() {
    case(false);
}
