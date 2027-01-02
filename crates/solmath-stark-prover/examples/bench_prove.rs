//! Proving time of the demo AIRs at a given size.
//!
//! ```text
//! bench_prove <fib|chain> <log_rows> <log_blowup> <queries>
//! ```
//!
//! Prints one line: circuit, rows, columns, blowup, phase times, proof size and whether the
//! core accepted. Sizes with `log_rows + log_blowup > 28`, which the core does not admit, are
//! proved without configuration validation and not verified. Run one size per process and
//! read the peak resident set from the process accounting (`/usr/bin/time`).

use solmath_stark::{Digest32, NoZk};
use solmath_stark_air::builder::encode;
use solmath_stark_prover::air::{config_from_air, prove_air_config, AirEvaluator, AirRandomness};
use solmath_stark_prover::demo::{chain_air_tight, chain_trace, fib_air, fib_trace, pub_bytes};
use solmath_stark_prover::Sha256;

fn main() {
    let a: Vec<String> = std::env::args().collect();
    let n: u8 = a[2].parse().unwrap();
    let b: u8 = a[3].parse().unwrap();
    let q: u8 = a[4].parse().unwrap();
    let legal_b = b.min(28 - n);
    let with_zk = true;
    let (desc, base, pv) = match a[1].as_str() {
        "fib" => {
            let (t, pv) = fib_trace(n as u32, 2, 3);
            (fib_air(n, legal_b, q, with_zk), t, pv.to_vec())
        }
        _ => {
            let init: [u32; 24] = core::array::from_fn(|i| 1000 + 17 * i as u32);
            let (t, pv) = chain_trace(n, init);
            (chain_air_tight(n, legal_b, q, with_zk), t, pv)
        }
    };
    let bytes = encode(&desc);
    let air = solmath_stark_air::view(&bytes).unwrap();
    let mut cfg = config_from_air(&air, Sha256.digest(&[&bytes]));
    cfg.log_blowup = b as u32;
    let depth = (n + b - 2) as usize;
    cfg.slot_nodes = [q as usize * depth; 3];
    let beyond = n + b > 28;
    let pb = pub_bytes(&pv);
    let (proof, tm) = prove_air_config(air, &desc, &cfg, &[&pb], &base, &[], &AirRandomness::Seed([1; 32]), false, beyond, Sha256)
        .expect("prove");
    let verdict = if beyond {
        "not verified (n+b>28)".to_string()
    } else {
        format!("{:?}", solmath_stark::verify(&cfg, &[&pb], &proof, &AirEvaluator { air }, &NoZk, Sha256))
    };
    println!(
        "{} n={} b={} q={} zk={} cols={} degree={} c1={:.3}s c2={:.3}s sumcheck={:.3}s opening={:.3}s total={:.3}s proof={}B verify={}",
        a[1], n, b, q, with_zk, cfg.cols(), cfg.sumcheck_degree, tm.commit_c1, tm.commit_c2, tm.sumcheck, tm.opening, tm.total, proof.len(), verdict
    );
}
