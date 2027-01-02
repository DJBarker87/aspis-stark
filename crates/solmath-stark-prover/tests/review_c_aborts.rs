//! Self-check, aborts, LogUp pole fallbacks, folded slot overflow,
//! sampler exhaustions, and single-attempt error-collapsing tests.

use solmath_stark::Digest32;
use solmath_stark_air::builder::{encode, Entry, Instr, Table, Window};
use solmath_stark_prover::air::{config_from_air, prove_air, AirEvaluator, AirProveError, AirRandomness};
use solmath_stark_prover::demo::{fib_trace, masked_fib, pub_bytes};
use solmath_stark_prover::{prove_retrying, ProveError, Sha256};

/// Exact copy of `solmath_stark_circuit::compile::multiproof_nodes`.
fn multiproof_nodes(q: u32, d: u32) -> u16 {
    let mut s: i64 = 2 - q as i64;
    for l in 1..d {
        s += (q as i64).min(1i64 << (d - l).min(40));
    }
    s.clamp(1, u16::MAX as i64) as u16
}

/// Exact sibling count of `Tree::multiproof` for sorted distinct indices at `depth`.
fn exact_multiproof_siblings(indices: &[u32], depth: usize) -> usize {
    let mut ix = indices.to_vec();
    let mut count = 0usize;
    for _ in 0..depth {
        let mut next = Vec::with_capacity(ix.len());
        let mut i = 0;
        while i < ix.len() {
            let cur = ix[i];
            if i + 1 < ix.len() && (ix[i + 1] >> 1) == (cur >> 1) {
                i += 2;
            } else {
                count += 1;
                i += 1;
            }
            next.push(cur >> 1);
        }
        ix = next;
    }
    count
}

/// Build a masked AIR with a 2-link LogUp table where row 0 participates in BOTH links:
/// - Link 0 (tag_delta=0): producer at row 0 (col 2), consumer at row 1 (col 2)
/// - Link 1 (tag_delta=1): producer at row 2 (col 2), consumer at row 0 (col 2)
/// Thus row 0 has both a producer entry and a consumer entry (`n_p = 1, n_c = 1`).
/// Col 2 is a private Boolean witness column with `col2[0] == col2[1] == col2[2]`.
fn multi_link_row_air() -> (Vec<u8>, Vec<Vec<u32>>, Vec<u8>) {
    let mut d = masked_fib(8, 4, 4);
    d.n_base = 3;
    d.n_c2 = 4; // h1 (col 3), h2 (col 4), U (col 5), V (col 6)
    d.n_c1 = 1; // D (col 7)
    d.protocol.zk = Some(7);
    d.tau.swap(0, 1);

    // Table entries sorted by (side, lo, block):
    // side 0 (producer): (block=0, lo=0, delta=0), (block=0, lo=2, delta=1)
    // side 1 (consumer): (block=0, lo=0, delta=1), (block=0, lo=1, delta=0)
    d.tables = vec![Table {
        n_p: 1,
        n_c: 1,
        nl: 4,
        n_lanes: 1,
        tag_base: 10,
        windows: vec![Window::Direct { start: 0, len: 1 }],
        entries: vec![
            Entry { side: 0, block: 0, lo: 0, tag_delta: 0, window: 0, cond: 0, cond_pub: 0 },
            Entry { side: 0, block: 0, lo: 2, tag_delta: 1, window: 0, cond: 0, cond_pub: 0 },
            Entry { side: 1, block: 0, lo: 0, tag_delta: 1, window: 0, cond: 0, cond_pub: 0 },
            Entry { side: 1, block: 0, lo: 1, tag_delta: 0, window: 0, cond: 0, cond_pub: 0 },
        ],
    }];

    d.program.extend([
        Instr::LdCol { d: 20, col: 2, open: 0 },
        Instr::SqSub { d: 21, a: 20 },
        Instr::Emit { a: 21 },
        Instr::SelProd { d: 24, first: 0, len: 4 },
        Instr::SelProd { d: 40, first: 4, len: 4 },
        Instr::LdChs { d: 56, i: 0, m: 4 },
        Instr::LdCol { d: 60, col: 3, open: 0 },
        Instr::LdCol { d: 61, col: 4, open: 0 },
        Instr::LogUp {
            d: 62,
            tbl: 0,
            z: 20,
            hi: 24,
            lo: 40,
            act: 1,
            lch: vec![(56, 57, 60), (58, 59, 61)],
        },
        Instr::Emit { a: 62 },
        Instr::Emit { a: 63 },
        Instr::LdCh { d: 64, i: 13 },
        Instr::Sqr { d: 65, a: 64 },
        Instr::Sub { d: 66, a: 1, b: 1 },
        Instr::Fma { d: 67, a: 65, b: 66, c: 64 },
        Instr::Fma { d: 68, a: 65, b: 61, c: 60 },
        Instr::Mul { d: 69, a: 67, b: 68 },
        Instr::EmitSum { a: 69 },
    ]);
    d.n_regs = 80;
    d.protocol.sumcheck_degree = 14;
    d.fill_counts();

    let bytes = encode(&d);
    let air = solmath_stark_air::view(&bytes).unwrap();
    solmath_stark_air::validate(&bytes).expect("validate");
    solmath_stark_air::register::scope(&air).expect("scope");
    solmath_stark_air::register::scope_lanes(&air).expect("scope_lanes");

    let (mut base, pv) = fib_trace(7, 2, 3);
    base.push(vec![0u32; 128]);
    for c in &mut base {
        c.resize(256, 0);
    }
    (bytes, base, pub_bytes(&pv))
}

/// Custom Digest32 that intercepts semantic challenge rows 0 (lambda_0) and 1 (chi_0)
/// to inject `(lambda_0 = 5, chi_0 = 10 + 5 * 1 = 15)`.
/// For witness w1 (where col2[0..3] = 1), producer link 0 at row 0 has value
/// `tag_base + 0 + lambda_0 * 1 = 15 == chi_0` (a pole!), while consumer link 1 at row 0
/// has `tag_base + 1 + lambda_0 * 1 = 16 != chi_0`.
/// For witness w0 (where col2[0..3] = 0), link 0 has value `10 != 15` and link 1 has `11 != 15` (no pole).
#[derive(Clone, Copy)]
struct PoleOracle {
    lambda0_abs: [u8; 32],
    chi0_abs: [u8; 32],
}

impl Digest32 for PoleOracle {
    fn digest(&self, parts: &[&[u8]]) -> [u8; 32] {
        let total: usize = parts.iter().map(|p| p.len()).sum();
        if total == 33 {
            let mut flat = [0u8; 33];
            let mut at = 0;
            for p in parts {
                flat[at..at + p.len()].copy_from_slice(p);
                at += p.len();
            }
            if flat[32] == 1 {
                if flat[..32] == self.lambda0_abs {
                    let mut blk = [0u8; 32];
                    blk[0..4].copy_from_slice(&5u32.to_le_bytes()); // ordinary_sample_f -> F([5,0,0,0,0])
                    return blk;
                }
                if flat[..32] == self.chi0_abs {
                    let mut blk = [0u8; 32];
                    blk[0..4].copy_from_slice(&15u32.to_le_bytes()); // ordinary_sample_f -> F([15,0,0,0,0])
                    return blk;
                }
            }
        }
        Sha256.digest(parts)
    }
}

/// Compute the absorbed states for semantic rows 0 and 1 given a witness and seed,
/// so `PoleOracle` injects the exact same `(lambda_0 = 5, chi_0 = 15)` on both witnesses.
fn absorbed_rows_0_1(bytes: &[u8], public: &[u8], base: &[Vec<u32>], seed: [u8; 32]) -> ([u8; 32], [u8; 32]) {
    let air = solmath_stark_air::view(bytes).unwrap();
    let cfg = config_from_air(&air, Sha256.digest(&[bytes]));
    // Run a normal proof to extract c1_root from proof[16..48].
    let (p, _) = prove_air(bytes, &[public], base, &[], &AirRandomness::Seed(seed), false, Sha256).unwrap();
    let c1_root = &p[16..48];
    let st0 = solmath_stark::semantic::seed(&cfg, &[public], c1_root, Sha256).unwrap();
    let framed_empty = [0u8, 0, 0, 0, 0];
    let abs0 = Sha256.digest(&[&st0, &[0, 0xa0], &framed_empty]);
    let st1 = Sha256.digest(&[&abs0, &[2]]);
    let abs1 = Sha256.digest(&[&st1, &[0, 0xa1], &framed_empty]);
    (abs0, abs1)
}

#[test]
fn logup_pole_on_multi_link_row_returns_witness_dependent_unsatisfied() {
    let (bytes, mut base0, public) = multi_link_row_air();
    // Witness 0: col2[0..3] = 0 (satisfies all constraints & copies).
    base0[2][0] = 0;
    base0[2][1] = 0;
    base0[2][2] = 0;

    // Witness 1: col2[0..3] = 1 (also satisfies all constraints & copies on the SAME public statement).
    let mut base1 = base0.clone();
    base1[2][0] = 1;
    base1[2][1] = 1;
    base1[2][2] = 1;

    let seed = [0x42u8; 32];
    let (abs0_w0, abs1_w0) = absorbed_rows_0_1(&bytes, &public, &base0, seed);
    let (abs0_w1, abs1_w1) = absorbed_rows_0_1(&bytes, &public, &base1, seed);

    let oracle0 = PoleOracle { lambda0_abs: abs0_w0, chi0_abs: abs1_w0 };
    let oracle1 = PoleOracle { lambda0_abs: abs0_w1, chi0_abs: abs1_w1 };

    // On witness 0, (lambda0=5, chi0=15) hits no pole -> proof SUCCEEDS and verifies!
    let res0 = prove_air(&bytes, &[&public], &base0, &[], &AirRandomness::Seed(seed), false, oracle0);
    let (proof0, _) = res0.expect("witness 0 must succeed under PoleOracle");
    let air = solmath_stark_air::view(&bytes).unwrap();
    let cfg = config_from_air(&air, oracle0.digest(&[&bytes]));
    solmath_stark::verify(&cfg, &[&public], &proof0, &AirEvaluator { air }, &air.weights(), oracle0)
        .expect("proof0 must verify");

    // On witness 1 (valid witness!), (lambda0=5, chi0=15) hits the LogUp pole at row 0:
    // Regression test for C2: try_build_helpers detects the pole on an active row and
    // maps it to Guard (the restart signal), NOT witness-dependent Unsatisfied { round: 0 }.
    let res1 = prove_air(&bytes, &[&public], &base1, &[], &AirRandomness::Seed(seed), false, oracle1);
    assert_eq!(
        res1.unwrap_err(),
        AirProveError::Prove(ProveError::Guard),
        "LogUp pole on multi-link row must return Guard (restart signal), not Unsatisfied"
    );

    // And prove_air_fresh restarts on the pole with a fresh independent seed and succeeds!
    let seeds = [seed, [0x43u8; 32]];
    let mut draw = 0usize;
    let fresh = solmath_stark_prover::air::prove_air_fresh(
        &bytes,
        &[&public],
        &base1,
        &[],
        false,
        oracle1,
        || {
            let s = seeds[draw];
            draw += 1;
            s
        },
    )
    .expect("prove_air_fresh must recover from LogUp pole on fresh seed");
    assert_eq!(fresh.attempts, 2);
    solmath_stark::verify(&cfg, &[&public], &fresh.proof, &AirEvaluator { air }, &air.weights(), oracle1)
        .expect("fresh-seed proof after LogUp pole must verify");
}

#[test]
fn compiler_folded_slot_nodes_overflows_post_guard_with_unmapped_slot_error() {
    // Regression test for C1:
    // 1. Default template parameters (n=10, b=14, q=19 => d1=22, d2=20):
    //    `commit_folded` builds depth d2+2=22 with leaves in 0..2^20, needing up to
    //    `multiproof_nodes(19, 20) + 2 = 300` siblings.
    let slot_old = multiproof_nodes(19, 20) as usize;
    assert_eq!(slot_old, 298);
    let mut bitrev19: Vec<u32> = (0u32..19).map(|i| i.reverse_bits() >> (32 - 20)).collect();
    bitrev19.sort_unstable();
    let max_folded_default = exact_multiproof_siblings(&bitrev19, 22);
    assert_eq!(max_folded_default, 300);

    // 2. Artificially under-sized slot_nodes[2] = 24 on n=8, b=4, q=4 (d1=10, d2=8):
    //    When a real Sha256 masked proof passes Mask::guard and overflows the slot,
    //    `prove_air` maps the post-guard capacity failure to `ProveError::Guard` (restart path),
    //    never exposing `ProveError::Slot`.
    let mut d = masked_fib(8, 4, 4);
    d.tau.swap(0, 1);
    let d1 = 8 + 4 - 2;
    let d2 = 8 + 4 - 4;
    d.protocol.slot_nodes = [
        multiproof_nodes(4, d1),
        multiproof_nodes(4, d1),
        multiproof_nodes(4, d2), // 24 (artificially 2 too small)
    ];
    assert_eq!(d.protocol.slot_nodes, [32, 32, 24]);
    d.fill_counts();
    let bytes_under = encode(&d);

    let (mut base, pv) = fib_trace(7, 2, 3);
    for c in &mut base {
        c.resize(256, 0);
    }
    let pb = pub_bytes(&pv);

    // Search real Sha256 seeds: any post-guard slot overflow must collapse to Guard (never Slot).
    let mut guard_seed = None;
    for s in 0u8..=255 {
        let seed = [s; 32];
        match prove_air(&bytes_under, &[&pb], &base, &[], &AirRandomness::Seed(seed), false, Sha256) {
            Err(AirProveError::Prove(ProveError::Guard)) => {
                // Verify this seed succeeds once slot_nodes[2] is fixed by +2 (proving it was a Slot overflow).
                let mut d_try = d.clone();
                d_try.protocol.slot_nodes[2] += 2;
                let bytes_try = encode(&d_try);
                if prove_air(&bytes_try, &[&pb], &base, &[], &AirRandomness::Seed(seed), false, Sha256).is_ok() {
                    guard_seed = Some(seed);
                    break;
                }
            }
            Ok(_) => {}
            Err(other) => panic!("unexpected non-Guard error on seed {s}: {other:?}"),
        }
    }
    let bad_seed = guard_seed.expect("expected real Sha256 proof to hit post-guard Slot->Guard within 256 seeds");

    // Adding +2 to slot_nodes[2] (24 -> 26, matching compiler's folded_multiproof_nodes) succeeds and verifies!
    d.protocol.slot_nodes[2] += 2;
    let bytes_fixed = encode(&d);
    let (proof, _) = prove_air(&bytes_fixed, &[&pb], &base, &[], &AirRandomness::Seed(bad_seed), false, Sha256)
        .expect("with slot_nodes[2] + 2, proof must succeed");
    let air = solmath_stark_air::view(&bytes_fixed).unwrap();
    let cfg = config_from_air(&air, Sha256.digest(&[&bytes_fixed]));
    solmath_stark::verify(&cfg, &[&pb], &proof, &AirEvaluator { air }, &air.weights(), Sha256)
        .expect("fixed proof must verify");
}

#[test]
fn all_sampler_and_guard_failures_collapse_to_single_attempt_guard_error() {
    let mut d = masked_fib(8, 4, 4);
    d.tau.swap(0, 1);
    d.fill_counts();
    let bytes = encode(&d);
    let (mut base, pv) = fib_trace(7, 2, 3);
    for c in &mut base {
        c.resize(256, 0);
    }
    let pb = pub_bytes(&pv);

    // Case 1: PREFIX:2 draw counter exhaustion -> every block is [0xff; 32] >= limit -> Rejected -> Guard.
    #[derive(Clone, Copy)]
    struct ExhaustDraw;
    impl Digest32 for ExhaustDraw {
        fn digest(&self, parts: &[&[u8]]) -> [u8; 32] {
            if !parts.is_empty() && parts[0] == b"ASPIS-STARK:PREFIX:2" {
                return [0xff; 32];
            }
            Sha256.digest(parts)
        }
    }

    // Case 2: OOD sampler exhaustion -> returns [0; 32] (in M31) for all OOD draws -> Rejected -> Guard.
    #[derive(Clone, Copy)]
    struct ExhaustOod;
    impl Digest32 for ExhaustOod {
        fn digest(&self, parts: &[&[u8]]) -> [u8; 32] {
            if let [b] = parts {
                // sample_ood uses 35-byte buffer: state(32) || [1, draw, counter]
                if b.len() == 35 && b[32] == 1 && b[33] <= 1 {
                    return [0u8; 32];
                }
            }
            Sha256.digest(parts)
        }
    }

    // Case 3: Query sampler exhaustion -> returns all-zero query blocks at row 34 -> Transcript -> Guard.
    use std::sync::atomic::{AtomicBool, Ordering::Relaxed};
    #[derive(Clone, Copy)]
    struct ExhaustQueriesAt34<'a>(&'a AtomicBool);
    impl Digest32 for ExhaustQueriesAt34<'_> {
        fn digest(&self, parts: &[&[u8]]) -> [u8; 32] {
            if !parts.is_empty() && parts[0].len() == 38 && parts[0][32] == 0 && parts[0][33] == 0xa0 + 34 {
                self.0.store(true, Relaxed);
            } else if self.0.load(Relaxed) && parts.len() == 1 && parts[0].len() == 33 && parts[0][32] == 1 {
                return [0u8; 32];
            }
            Sha256.digest(parts)
        }
    }

    // Case 4: U,V basis failure -> force U multiplier (col 2, idx 2) to 0 -> Rejected -> Guard.
    #[derive(Clone, Copy)]
    struct DependentUv;
    impl Digest32 for DependentUv {
        fn digest(&self, parts: &[&[u8]]) -> [u8; 32] {
            if let [b] = parts {
                if b.len() == 35 && b[32] == 1 && b[33] == 2 {
                    return [0u8; 32];
                }
            }
            Sha256.digest(parts)
        }
    }

    // Helper: verify single attempt under prove_retrying(max_attempts = 5) and exact Guard error.
    let check_single_guard = |label: &str, f: &dyn Fn(&[u8; 32]) -> Result<Vec<u8>, AirProveError>| {
        let mut attempts = 0usize;
        let res = prove_retrying(Sha256, &[7u8; 32], b"review_c_retry", 5, |seed| {
            attempts += 1;
            f(seed).map_err(|e| match e {
                AirProveError::Prove(pe) => pe,
                other => panic!("{label}: unexpected {other:?}"),
            })
        });
        assert_eq!(res, Err(ProveError::Guard), "{label}: must collapse to ProveError::Guard");
        assert_eq!(attempts, 1, "{label}: must make strictly 1 attempt (no retry)");
    };

    check_single_guard("draw_exhaust", &|s| {
        prove_air(&bytes, &[&pb], &base, &[], &AirRandomness::Seed(*s), false, ExhaustDraw).map(|(p, _)| p)
    });
    check_single_guard("ood_exhaust", &|s| {
        prove_air(&bytes, &[&pb], &base, &[], &AirRandomness::Seed(*s), false, ExhaustOod).map(|(p, _)| p)
    });
    let flag = AtomicBool::new(false);
    check_single_guard("query_exhaust", &|s| {
        flag.store(false, Relaxed);
        prove_air(&bytes, &[&pb], &base, &[], &AirRandomness::Seed(*s), false, ExhaustQueriesAt34(&flag))
            .map(|(p, _)| p)
    });
    check_single_guard("uv_dependent", &|s| {
        prove_air(&bytes, &[&pb], &base, &[], &AirRandomness::Seed(*s), false, DependentUv).map(|(p, _)| p)
    });
}
