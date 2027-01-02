//! Seed-mode prover randomness (`AirRandomness::Seed`, `src/mask.rs`): a random mask column
//! and salted leaves from a per-proof seed. Two witnesses of one statement are both
//! accepted; the mask column and the salts change with the seed; one seed reproduces its
//! proof.

use solmath_stark::{Digest32, NoZk};
use solmath_stark_air::builder::{encode, Desc};
use solmath_stark_prover::air::{config_from_air, prove_air, AirEvaluator, AirRandomness};
use solmath_stark_prover::demo::{fib_air, fib_trace, pub_bytes};
use solmath_stark_prover::Sha256;

const N: u8 = 10;

/// The Fibonacci AIR with a third, unconstrained base column: many witnesses per statement.
fn free_air() -> Desc {
    let mut d = fib_air(N, 13, 21, true);
    d.n_base = 3;
    d.protocol.zk = Some(4);
    d.fill_counts();
    d
}

fn prove(desc: &[u8], base: &[Vec<u32>], pb: &[u8], seed: u8) -> Vec<u8> {
    prove_air(desc, &[pb], base, &[], &AirRandomness::Seed([seed; 32]), false, Sha256).expect("prove").0
}

fn verify(desc: &[u8], pb: &[u8], proof: &[u8]) -> Result<(), solmath_stark::Error> {
    let air = solmath_stark_air::view(desc).unwrap();
    let cfg = config_from_air(&air, Sha256.digest(&[desc]));
    solmath_stark::verify(&cfg, &[pb], proof, &AirEvaluator { air }, &NoZk, Sha256)
}

#[test]
fn two_witnesses_fresh_mask_material() {
    let desc = encode(&free_air());
    solmath_stark_air::register(&desc).expect("registrable");
    let (mut w1, pv) = fib_trace(N as u32, 2, 3);
    let mut w2 = w1.clone();
    w1.push((0..1u32 << N).map(|r| r * 7 % 1000).collect());
    w2.push((0..1u32 << N).map(|r| r * 11 % 1000 + 5).collect());
    let pb = pub_bytes(&pv);
    let p1 = prove(&desc, &w1, &pb, 1);
    let p2 = prove(&desc, &w2, &pb, 2);
    assert_eq!(verify(&desc, &pb, &p1), Ok(()));
    assert_eq!(verify(&desc, &pb, &p2), Ok(()));

    // Same witness, other seed: another C1 root (mask column and salts), both accepted.
    let p1b = prove(&desc, &w1, &pb, 3);
    assert_eq!(verify(&desc, &pb, &p1b), Ok(()));
    let root = |p: &[u8]| p[16..48].to_vec();
    assert_ne!(root(&p1), root(&p1b));
    // Same witness and seed: the same proof.
    assert_eq!(prove(&desc, &w1, &pb, 1), p1);
    // The opened salts differ between seeds at every query position.
    let air = solmath_stark_air::view(&desc).unwrap();
    let cfg = config_from_air(&air, Sha256.digest(&[&desc[..]]));
    let lay = solmath_stark::layout::Layout::new(&cfg);
    let salt = |p: &[u8]| p[lay.off_openings + lay.c1_leaf + lay.c2_leaf..][..32].to_vec();
    assert_ne!(salt(&p1), salt(&p1b));
}
