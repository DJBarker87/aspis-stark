//! Proofs at domains of `2^24` to `2^25` points (`log_rows + log_blowup > 23`, admitted since
//! INTERFACE.md v4), verified natively by the core, and the committed test vectors in
//! `tests/vectors/`.
//!
//! The sizes run one after another in a single test to bound memory (about 2 GB at `2^25`).
//! `SOLMATH_STARK_WRITE_VECTORS=1` rewrites the vectors.

use solmath_stark::{Digest32, NoZk};
use solmath_stark_air::builder::{encode, Desc};
use solmath_stark_prover::air::{config_from_air, prove_air, AirEvaluator, AirRandomness};
use solmath_stark_prover::demo::{chain_air_tight, chain_trace, fib_air, fib_trace, pub_bytes};
use solmath_stark_prover::trace::TraceFile;
use solmath_stark_prover::Sha256;
use std::path::PathBuf;

fn verify(desc: &[u8], pb: &[u8], proof: &[u8]) -> Result<(), solmath_stark::Error> {
    let air = solmath_stark_air::view(desc).unwrap();
    let cfg = config_from_air(&air, Sha256.digest(&[desc]));
    solmath_stark::verify(&cfg, &[pb], proof, &AirEvaluator { air }, &NoZk, Sha256)
}

fn case(kind: &str, n: u8, b: u8, q: u8) -> (Vec<u8>, Vec<Vec<u32>>, Vec<u8>, Vec<u8>) {
    let (desc, base, pv): (Desc, _, Vec<u32>) = if kind == "fib" {
        let (t, pv) = fib_trace(n as u32, 2, 3);
        (fib_air(n, b, q, true), t, pv.to_vec())
    } else {
        let (t, pv) = chain_trace(n, core::array::from_fn(|i| 1000 + 17 * i as u32));
        (chain_air_tight(n, b, q, true), t, pv)
    };
    let bytes = encode(&desc);
    solmath_stark_air::validate(&bytes).expect("valid description");
    let pb = pub_bytes(&pv);
    let t = std::time::Instant::now();
    let (proof, _) = prove_air(&bytes, &[&pb], &base, &[], &AirRandomness::Seed([n ^ b; 32]), false, Sha256).expect("prove");
    eprintln!("{kind} n={n} b={b}: {} bytes in {:.2?}", proof.len(), t.elapsed());
    assert_eq!(verify(&bytes, &pb, &proof), Ok(()), "{kind} ({n},{b}) rejected");
    let mut bad = proof.clone();
    bad[proof.len() / 2] ^= 1;
    assert!(verify(&bytes, &pb, &bad).is_err());
    (bytes, base, pb, proof)
}

#[test]
fn accepted_beyond_two_to_the_23() {
    for (kind, n, b, q) in [("fib", 12, 13, 21), ("chain", 12, 13, 21), ("fib", 14, 10, 27), ("chain", 14, 10, 27), ("fib", 16, 8, 34), ("chain", 16, 8, 34)] {
        case(kind, n, b, q);
    }
}

fn vec_dir(name: &str) -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("tests/vectors").join(name)
}

#[test]
fn vectors_verify() {
    for (name, kind, n, b, q) in [("fib-n12-b13", "fib", 12u8, 13u8, 21u8), ("chain-n10-b14", "chain", 10, 14, 21)] {
        let d = vec_dir(name);
        if std::env::var("SOLMATH_STARK_WRITE_VECTORS").is_ok() {
            let (air, base, pb, proof) = case(kind, n, b, q);
            std::fs::create_dir_all(&d).unwrap();
            std::fs::write(d.join("air.bin"), &air).unwrap();
            std::fs::write(d.join("public.bin"), &pb).unwrap();
            std::fs::write(d.join("proof.bin"), &proof).unwrap();
            std::fs::write(d.join("trace.bin"), TraceFile { log_rows: n as u32, base, c1_ext: vec![] }.encode()).unwrap();
        }
        let r = |f: &str| std::fs::read(d.join(f)).unwrap();
        solmath_stark_air::register(&r("air.bin")).expect("registrable description");
        assert_eq!(verify(&r("air.bin"), &r("public.bin"), &r("proof.bin")), Ok(()), "{name}");
        let mut bad = r("public.bin");
        bad[0] ^= 1;
        assert!(verify(&r("air.bin"), &bad, &r("proof.bin")).is_err());
    }
}
