//! Fixed-seed proof-byte pin across prover fixtures.
//! Every refactor of `crates/solmath-stark-prover` must reproduce byte-identical proofs.

mod common;

use solmath_stark::{Digest32, NoZk};
use solmath_stark_air::builder::encode;
use solmath_stark_prover::air::{config_from_air, prove_air, AirEvaluator, AirProveError, AirRandomness};
use solmath_stark_prover::demo::{chain_air_tight, chain_trace, fib_air, fib_trace, masked_chain, masked_fib, pub_bytes};
use solmath_stark_prover::prove::{prove, C2Builder, ProveError, ProveInput, ProverZk, SaltSeeds};
use solmath_stark_prover::{Sha256, F};
use common::{fib_config, FibEval, NullZk};

fn sha_hex(bytes: &[u8]) -> String {
    let h = Sha256.digest(&[bytes]);
    h.iter().map(|b| format!("{b:02x}")).collect()
}

fn seed_of(i: u32) -> [u8; 32] {
    let mut s = [0u8; 32];
    s[..4].copy_from_slice(&i.to_le_bytes());
    s
}

#[test]
fn fixed_seed_proof_bytes_unchanged() {
    let mut results: Vec<(&'static str, usize, String)> = Vec::new();

    // 1. fib_hand_nullzk
    {
        let (n, b, q) = (8u32, 2u32, 8usize);
        let cfg = fib_config(n, b, q, true);
        let (trace, pv) = fib_trace(n, 1, 1);
        let pb = pub_bytes(&pv);
        let public: [&[u8]; 1] = [&pb];
        let rows = 1usize << n;
        let c2: &C2Builder = &move |_ch: &[F]| Ok(vec![vec![F::ZERO; rows]]);
        let nz = NullZk(n as usize);
        let inp = ProveInput {
            cfg: &cfg,
            public: &public,
            eval: &FibEval,
            base: &trace,
            c1_ext: &[],
            c2,
            zk: Some(&nz as &(dyn ProverZk + Sync)),
            salts: SaltSeeds::from_seed(Sha256, &[3u8; 32]),
            unchecked: false,
        };
        let proof = prove(&inp, Sha256).expect("fib_hand_nullzk");
        assert_eq!(solmath_stark::verify(&cfg, &public, &proof, &FibEval, &nz, Sha256), Ok(()));
        results.push(("fib_hand_nullzk", proof.len(), sha_hex(&proof)));
    }

    // 2. fib_hand_nozk
    {
        let (n, b, q) = (8u32, 2u32, 8usize);
        let cfg = fib_config(n, b, q, false);
        let (trace, pv) = fib_trace(n, 1, 1);
        let pb = pub_bytes(&pv);
        let public: [&[u8]; 1] = [&pb];
        let rows = 1usize << n;
        let c2: &C2Builder = &move |_ch: &[F]| Ok(vec![vec![F::ZERO; rows]]);
        let inp = ProveInput {
            cfg: &cfg,
            public: &public,
            eval: &FibEval,
            base: &trace,
            c1_ext: &[],
            c2,
            zk: None,
            salts: SaltSeeds::from_seed(Sha256, &[3u8; 32]),
            unchecked: false,
        };
        let proof = prove(&inp, Sha256).expect("fib_hand_nozk");
        assert_eq!(solmath_stark::verify(&cfg, &public, &proof, &FibEval, &NoZk, Sha256), Ok(()));
        results.push(("fib_hand_nozk", proof.len(), sha_hex(&proof)));
    }

    // 3. fib_air_zk
    {
        let desc = encode(&fib_air(8, 2, 8, true));
        let (trace, pv) = fib_trace(8, 2, 3);
        let pb = pub_bytes(&pv);
        let (proof, _) = prove_air(&desc, &[&pb], &trace, &[], &AirRandomness::Seed([5u8; 32]), false, Sha256)
            .expect("fib_air_zk");
        let air = solmath_stark_air::view(&desc).unwrap();
        let cfg = config_from_air(&air, Sha256.digest(&[&desc]));
        assert_eq!(solmath_stark::verify(&cfg, &[&pb], &proof, &AirEvaluator { air }, &NoZk, Sha256), Ok(()));
        results.push(("fib_air_zk", proof.len(), sha_hex(&proof)));
    }

    // 4. fib_air_nozk
    {
        let desc = encode(&fib_air(8, 2, 8, false));
        let (trace, pv) = fib_trace(8, 2, 3);
        let pb = pub_bytes(&pv);
        let (proof, _) = prove_air(&desc, &[&pb], &trace, &[], &AirRandomness::Seed([5u8; 32]), false, Sha256)
            .expect("fib_air_nozk");
        let air = solmath_stark_air::view(&desc).unwrap();
        let cfg = config_from_air(&air, Sha256.digest(&[&desc]));
        assert_eq!(solmath_stark::verify(&cfg, &[&pb], &proof, &AirEvaluator { air }, &NoZk, Sha256), Ok(()));
        results.push(("fib_air_nozk", proof.len(), sha_hex(&proof)));
    }

    // 5. chain_air_tight
    {
        let desc = encode(&chain_air_tight(8, 2, 8, true));
        let init: [u32; 24] = core::array::from_fn(|i| 1000 + 17 * i as u32);
        let (trace, pv) = chain_trace(8, init);
        let pb = pub_bytes(&pv);
        let (proof, _) = prove_air(&desc, &[&pb], &trace, &[], &AirRandomness::Seed([9u8; 32]), false, Sha256)
            .expect("chain_air_tight");
        let air = solmath_stark_air::view(&desc).unwrap();
        let cfg = config_from_air(&air, Sha256.digest(&[&desc]));
        assert_eq!(solmath_stark::verify(&cfg, &[&pb], &proof, &AirEvaluator { air }, &NoZk, Sha256), Ok(()));
        results.push(("chain_air_tight", proof.len(), sha_hex(&proof)));
    }

    // 6. masked_fib_prefix (passing seed 0, plus guard refusal on seed 8)
    {
        let mut d = masked_fib(8, 4, 16);
        d.protocol.query_blocks = 2;
        d.protocol.query_draws = 16;
        let desc = encode(&d);
        let (mut base, pv) = fib_trace(7, 2, 3);
        for col in &mut base {
            col.resize(256, 0);
        }
        let pb = pub_bytes(&pv);
        let (proof, _) = prove_air(&desc, &[&pb], &base, &[], &AirRandomness::Seed(seed_of(0)), false, Sha256)
            .expect("masked_fib_prefix");
        let air = solmath_stark_air::view(&desc).unwrap();
        let cfg = config_from_air(&air, Sha256.digest(&[&desc]));
        assert_eq!(solmath_stark::verify(&cfg, &[&pb], &proof, &AirEvaluator { air }, &air.weights(), Sha256), Ok(()));
        assert_eq!(
            prove_air(&desc, &[&pb], &base, &[], &AirRandomness::Seed(seed_of(8)), false, Sha256).unwrap_err(),
            AirProveError::Prove(ProveError::Guard),
        );
        results.push(("masked_fib_prefix", proof.len(), sha_hex(&proof)));
    }

    // 7. masked_chain_prefix (prefix masking + Poseidon2 chain)
    {
        let mut d = masked_chain(10, 4, 16);
        d.protocol.query_blocks = 2;
        d.protocol.query_draws = 16;
        let desc = encode(&d);
        let init: [u32; 24] = core::array::from_fn(|i| 1000 + 17 * i as u32);
        let (mut base, pv) = chain_trace(9, init);
        for col in &mut base {
            col.resize(1024, 0);
        }
        let pb = pub_bytes(&pv);
        let (proof, _) = prove_air(&desc, &[&pb], &base, &[], &AirRandomness::Seed(seed_of(0)), false, Sha256)
            .expect("masked_chain_prefix");
        let air = solmath_stark_air::view(&desc).unwrap();
        let cfg = config_from_air(&air, Sha256.digest(&[&desc]));
        assert_eq!(solmath_stark::verify(&cfg, &[&pb], &proof, &AirEvaluator { air }, &air.weights(), Sha256), Ok(()));
        results.push(("masked_chain_prefix", proof.len(), sha_hex(&proof)));
    }

    let expected: [(&str, usize, &str); 7] = [
        ("fib_hand_nullzk", 12855, "7344a7ee2d98907b0ec767f76c0d82ffeddbd7215ab5e44a916c2f17ba7f6149"),
        ("fib_hand_nozk", 12730, "9cbb54892e23937c528ac60abf73f7f27f02197a0388b02b21abe5a7c3033b19"),
        ("fib_air_zk", 13620, "64e0e8f3446953aa50077267e97c103511755ed2fc78dbb004edb577aab2fbc4"),
        ("fib_air_nozk", 12730, "1ddf0786689a80c581aad38faa8f3b6ab54c1803beee050dffba04be82c5acec"),
        ("chain_air_tight", 22040, "e5f39ae33b331d67ee0a2bb3568da87cf548b260a7932ac08b2d6abec3e7248a"),
        ("masked_fib_prefix", 27960, "422899bd80e7e46d493d3cd209437e6da6229f00768cb7ba351457f64c62d730"),
        ("masked_chain_prefix", 45832, "f0d0c2c90413933e6afc7a78157d63d6641cedd51c875a8e70c40946d168cb57"),
    ];
    assert_eq!(results.len(), expected.len());
    for ((name, len, hex), (ename, elen, ehex)) in results.iter().zip(expected.iter()) {
        assert_eq!(name, ename);
        assert_eq!(len, elen, "proof length changed for {name}");
        assert_eq!(hex.as_str(), *ehex, "proof bytes changed for {name}");
    }
}
