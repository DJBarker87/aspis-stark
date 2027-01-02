//! Slice a, first half: the opening pipeline against the parametrised verifier with a
//! hand-written Fibonacci evaluator.

mod common;
use solmath_stark::NoZk;
use solmath_stark_prover::prove::{prove, C2Builder, ProveInput, ProverZk, SaltSeeds};
use solmath_stark_prover::{Sha256, F};
use common::*;

fn run(n: u32, b: u32, q: usize, zk: bool) -> (Vec<u8>, Vec<u8>) {
    let cfg = fib_config(n, b, q, zk);
    let (trace, pv) = fib_trace(n, 1, 1);
    let pb = pub_bytes(&pv);
    let public: [&[u8]; 1] = [&pb];
    let rows = 1usize << n;
    let c2: &C2Builder = &move |_ch: &[F]| Ok(vec![vec![F::ZERO; rows]]);
    let nz = NullZk(n as usize);
    let zkp: Option<&(dyn ProverZk + Sync)> = if zk { Some(&nz) } else { None };
    let inp = ProveInput {
        cfg: &cfg,
        public: &public,
        eval: &FibEval,
        base: &trace,
        c1_ext: &[],
        c2,
        zk: zkp,
        salts: SaltSeeds::from_seed(Sha256, &[3u8; 32]),
        unchecked: false,
    };
    let proof = prove(&inp, Sha256).expect("prove");
    (proof, pb)
}

fn verify(n: u32, b: u32, q: usize, zk: bool, proof: &[u8], pb: &[u8]) -> Result<(), solmath_stark::Error> {
    let cfg = fib_config(n, b, q, zk);
    let public: [&[u8]; 1] = [pb];
    if zk {
        solmath_stark::verify(&cfg, &public, proof, &FibEval, &NullZk(n as usize), Sha256)
    } else {
        solmath_stark::verify(&cfg, &public, proof, &FibEval, &NoZk, Sha256)
    }
}

#[test]
fn fib_hand_nullzk_accepts() {
    let (proof, pb) = run(8, 2, 8, true);
    assert_eq!(verify(8, 2, 8, true, &proof, &pb), Ok(()));
}

#[test]
fn fib_hand_nozk_accepts() {
    let (proof, pb) = run(8, 2, 8, false);
    assert_eq!(verify(8, 2, 8, false, &proof, &pb), Ok(()));
}
