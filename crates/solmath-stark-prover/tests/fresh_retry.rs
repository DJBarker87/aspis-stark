//! Deterministic tests for independent fresh-seed retry on `ProveError::Guard`.

use solmath_stark::Digest32;
use solmath_stark_air::builder::encode;
use solmath_stark_prover::air::{
    config_from_air, prove_air, prove_air_fresh, try_prove_air_fresh, AirEvaluator, AirProveError,
    AirRandomness, FreshProveError, MAX_FRESH_ATTEMPTS,
};
use solmath_stark_prover::demo::{fib_trace, masked_fib, pub_bytes};
use solmath_stark_prover::{ProveError, Sha256};

// Small masked Fibonacci circuit (`log_rows = 8`, `log_blowup = 4`, `queries = 16`,
// `query_blocks = 2`, `query_draws = 16`). Searching sequential seeds
// `seed(i) = i.to_le_bytes() || [0; 28]` from `i = 0` found:
//   - first `Guard` failure at `i = 8` (9 seeds searched: `0..=8`)
//   - 8 distinct `Guard` failures at `i = [8, 35, 52, 54, 87, 90, 98, 113]` (114 seeds searched)
//   - passing seed at `i = 0`
const EXPECTED_AIR_ID_HEX: &str = "e6263c17aa5d89f4c4206c2c81a43391ff979265a8974fcb32f6728b26888df5";
const PASSING_SEED_IDX: u32 = 0;
const FAILING_SEED_INDICES: [u32; MAX_FRESH_ATTEMPTS] = [8, 35, 52, 54, 87, 90, 98, 113];

fn seed_of(i: u32) -> [u8; 32] {
    let mut s = [0u8; 32];
    s[..4].copy_from_slice(&i.to_le_bytes());
    s
}

fn small_masked_fixture() -> (Vec<u8>, Vec<Vec<u32>>, Vec<u8>) {
    let mut desc = masked_fib(8, 4, 16);
    desc.protocol.query_blocks = 2;
    desc.protocol.query_draws = 16;
    let bytes = encode(&desc);
    let id = Sha256.digest(&[&bytes]);
    let hex: String = id.iter().map(|b| format!("{b:02x}")).collect();
    assert_eq!(hex, EXPECTED_AIR_ID_HEX);
    let (mut base, pv) = fib_trace(7, 2, 3);
    for col in &mut base {
        col.resize(256, 0);
    }
    (bytes, base, pub_bytes(&pv))
}

fn verify_proof(desc_bytes: &[u8], public: &[u8], proof: &[u8]) {
    let air = solmath_stark_air::view(desc_bytes).expect("valid air");
    let cfg = config_from_air(&air, Sha256.digest(&[desc_bytes]));
    solmath_stark::verify(&cfg, &[public], proof, &AirEvaluator { air }, &air.weights(), Sha256)
        .expect("verifier accepts proof");
}

#[test]
fn one_attempt_returns_guard_for_failing_seed() {
    let (desc, base, public) = small_masked_fixture();
    let err = prove_air(
        &desc,
        &[&public],
        &base,
        &[],
        &AirRandomness::Seed(seed_of(FAILING_SEED_INDICES[0])),
        false,
        Sha256,
    )
    .unwrap_err();
    assert_eq!(err, AirProveError::Prove(ProveError::Guard));
}

#[test]
fn fresh_seed_retries_on_guard_and_verifies() {
    let (desc, base, public) = small_masked_fixture();
    let scripted = [seed_of(FAILING_SEED_INDICES[0]), seed_of(PASSING_SEED_IDX)];
    let mut draws = 0usize;
    let res = prove_air_fresh(&desc, &[&public], &base, &[], false, Sha256, || {
        let s = scripted[draws];
        draws += 1;
        s
    })
    .expect("second independent seed succeeds");
    assert_eq!(draws, 2);
    assert_eq!(res.attempts, 2);
    verify_proof(&desc, &public, &res.proof);

    // The proof equals a direct one-attempt proof made with the second seed (no attempt index or seed derivation).
    let (direct, _) = prove_air(
        &desc,
        &[&public],
        &base,
        &[],
        &AirRandomness::Seed(seed_of(PASSING_SEED_IDX)),
        false,
        Sha256,
    )
    .expect("passing seed succeeds directly");
    assert_eq!(res.proof, direct);
}

#[test]
fn fresh_seed_stops_after_eight_guard_failures() {
    let (desc, base, public) = small_masked_fixture();
    let mut scripted: Vec<[u8; 32]> = FAILING_SEED_INDICES.into_iter().map(seed_of).collect();
    // Sentinel 9th seed that must never be drawn.
    scripted.push(seed_of(PASSING_SEED_IDX));
    let mut draws = 0usize;
    let err = prove_air_fresh(&desc, &[&public], &base, &[], false, Sha256, || {
        let s = scripted[draws];
        draws += 1;
        s
    })
    .unwrap_err();
    assert_eq!(err, AirProveError::Prove(ProveError::Guard));
    assert_eq!(draws, MAX_FRESH_ATTEMPTS);
}

#[test]
fn fresh_seed_does_not_retry_other_errors() {
    let (desc, mut base, public) = small_masked_fixture();
    // Break a constraint in the active prefix.
    base[1][1] ^= 1;
    let mut draws = 0usize;
    let err = prove_air_fresh(&desc, &[&public], &base, &[], false, Sha256, || {
        draws += 1;
        seed_of(draws as u32)
    })
    .unwrap_err();
    assert!(matches!(err, AirProveError::Prove(ProveError::Unsatisfied { .. })));
    assert_eq!(draws, 1);

    // Invalid description also returns immediately after one attempt.
    let mut bad_draws = 0usize;
    let bad = prove_air_fresh(b"not-an-air", &[&public], &base, &[], false, Sha256, || {
        bad_draws += 1;
        seed_of(bad_draws as u32)
    })
    .unwrap_err();
    assert!(matches!(bad, AirProveError::Description(_)));
    assert_eq!(bad_draws, 1);
}

#[test]
fn fresh_seed_rejects_duplicate_seed() {
    let (desc, base, public) = small_masked_fixture();
    let mut draws = 0usize;
    let err = prove_air_fresh(&desc, &[&public], &base, &[], false, Sha256, || {
        draws += 1;
        seed_of(FAILING_SEED_INDICES[0])
    })
    .unwrap_err();
    assert_eq!(err, AirProveError::Prove(ProveError::Config));
    assert_eq!(draws, 2);
}

#[test]
fn try_prove_air_fresh_propagates_seed_source_error() {
    let (desc, base, public) = small_masked_fixture();
    let mut draws = 0usize;
    let err = try_prove_air_fresh(&desc, &[&public], &base, &[], false, Sha256, || {
        draws += 1;
        if draws == 1 {
            Ok(seed_of(FAILING_SEED_INDICES[0]))
        } else {
            Err("rng unavailable")
        }
    })
    .unwrap_err();
    assert_eq!(err, FreshProveError::Seed("rng unavailable"));
    assert_eq!(draws, 2);
}
