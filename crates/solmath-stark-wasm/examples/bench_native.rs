//! Measures native proving time and fixed-seed proof SHA-256 digests for the
//! benchmark circuits: Fibonacci (n=10, n=12) and Poseidon2-24 chain (n=10),
//! all at log_blowup=13, queries=21.
use solmath_stark::Digest32;
use solmath_stark_prover::air::{prove_air, AirRandomness};
use solmath_stark_prover::demo::{chain_air_tight, chain_trace, fib_air, fib_trace, pub_bytes};
use solmath_stark_prover::trace::TraceFile;
use solmath_stark_prover::Sha256;
use std::time::Instant;

fn bench_one(label: &str, desc: &[u8], trace: &[u8], public: &[u8]) {
    let tr = TraceFile::decode(trace).expect("decode trace");
    let seed = [7u8; 32];
    let t0 = Instant::now();
    let (proof, _) = prove_air(desc, &[public], &tr.base, &tr.c1_ext, &AirRandomness::Seed(seed), false, Sha256)
        .expect("prove");
    let prove_ms = t0.elapsed().as_secs_f64() * 1000.0;
    let tv0 = Instant::now();
    let ok = solmath_stark_wasm::verify(desc, public, &proof);
    let verify_ms = tv0.elapsed().as_secs_f64() * 1000.0;
    assert!(ok, "{label}: verify failed");
    let digest: String = Sha256.digest(&[&proof]).iter().map(|b| format!("{b:02x}")).collect();
    println!("{{\"case\":\"{label}\",\"proofBytes\":{},\"proveMs\":{prove_ms:.1},\"verifyMs\":{verify_ms:.2},\"sha256\":\"{digest}\"}}", proof.len());
}

fn main() {
    let filter = std::env::args().nth(1);
    let run = |name: &str| filter.as_deref().map_or(true, |f| f == name);

    if run("fib-n10") {
        let d = solmath_stark_air::builder::encode(&fib_air(10, 13, 21, true));
        let (t, pv) = fib_trace(10, 2, 3);
        let tr = TraceFile { log_rows: 10, base: t, c1_ext: vec![] }.encode();
        bench_one("fib-n10", &d, &tr, &pub_bytes(&pv));
    }
    if run("fib-n12") {
        let d = solmath_stark_air::builder::encode(&fib_air(12, 13, 21, true));
        let (t, pv) = fib_trace(12, 2, 3);
        let tr = TraceFile { log_rows: 12, base: t, c1_ext: vec![] }.encode();
        bench_one("fib-n12", &d, &tr, &pub_bytes(&pv));
    }
    if run("chain-n10") {
        let d = solmath_stark_air::builder::encode(&chain_air_tight(10, 13, 21, true));
        let init: [u32; 24] = core::array::from_fn(|i| 1000 + 17 * i as u32);
        let (t, pv) = chain_trace(10, init);
        let tr = TraceFile { log_rows: 10, base: t, c1_ext: vec![] }.encode();
        bench_one("chain-n10", &d, &tr, &pub_bytes(&pv));
    }
}
