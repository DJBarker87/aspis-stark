//! Whole-proof cases: truncation, extension, wrong public input, wrong circuit, wrong
//! configuration, a trace that does not satisfy the constraints, and the two format findings
//! recorded in NOTES.md. On every case the report's verdict equals `solmath_stark::verify`'s and
//! the walk reaches the core's error variant.

mod common;
use solmath_stark_air::builder::{decode, encode};
use solmath_stark_explain::{explain_proof, reference_verdict, Report, Stage};
use solmath_stark_prover::air::{prove_air, AirRandomness};
use solmath_stark_prover::demo::{fib_air, fib_trace, pub_bytes};
use solmath_stark_prover::Sha256;
use common::*;

fn run(air: &[u8], public: &[u8], proof: &[u8]) -> Report {
    let reference = reference_verdict(air, &[public], proof);
    let r = explain_proof(air, &[public], proof, None);
    assert_eq!(r.accepted, reference.is_ok());
    assert!(r.consistent, "walk and core disagree ({reference:?})\n{}", r.to_text());
    if let Some(f) = &r.failure {
        assert!(!f.cause.is_empty() && !f.cause.contains("not located"), "{}", r.to_text());
    }
    r
}

fn fail(r: &Report) -> &solmath_stark_explain::Failure {
    r.failure.as_ref().expect("rejected")
}

#[test]
fn honest_proofs_are_accepted() {
    for c in cases() {
        let r = run(&c.air, &c.public, &c.proof);
        assert!(r.accepted && r.failure.is_none(), "{}", c.name);
    }
}

#[test]
fn truncations_and_extensions() {
    for c in cases() {
        let n = c.proof.len();
        for cut in [0, 1, 15, 16, 100, n / 2, n - 420, n - 32, n - 1] {
            let r = run(&c.air, &c.public, &c.proof[..cut]);
            let f = fail(&r);
            assert_eq!((f.stage, f.check.as_str()), (Stage::Parse, "proof-truncated"), "{}", r.to_text());
            assert_eq!(f.location.byte_offset, Some(cut));
            assert!(f.cause.contains(&format!("expected {n} bytes for this configuration, got {cut}")) || f.cause.contains("different configuration"), "{}", f.cause);
        }
        for extra in [1usize, 4, 32, 1000] {
            let mut p = c.proof.clone();
            p.extend(std::iter::repeat_n(0u8, extra));
            let r = run(&c.air, &c.public, &p);
            let f = fail(&r);
            assert_eq!((f.stage, f.check.as_str()), (Stage::Parse, "proof-extended"), "{}", r.to_text());
            assert_eq!(f.location.byte_offset, Some(n));
        }
    }
}

#[test]
fn wrong_public_input() {
    for c in cases() {
        let words = c.public.len() / 4;
        for k in [0, words / 2, words - 1] {
            // A different canonical value: the transcript changes.
            let mut p = c.public.clone();
            p[4 * k] ^= 1;
            let r = run(&c.air, &p, &c.proof);
            let f = fail(&r);
            assert_eq!(f.stage, Stage::TerminalRelation, "{}", r.to_text());
            assert!(f.cause.contains("the public input or the circuit differs"), "{}", f.cause);
            // A non-canonical value: located at the input.
            let mut p = c.public.clone();
            p[4 * k..4 * k + 4].copy_from_slice(&0x7fff_ffffu32.to_le_bytes());
            let r = run(&c.air, &p, &c.proof);
            let f = fail(&r);
            assert_eq!((f.stage, f.location.public_input), (Stage::ConstraintEvaluation, Some(k)), "{}", r.to_text());
            assert_eq!(f.check, "public-input-range");
        }
        // Wrong length.
        let r = run(&c.air, &c.public[..c.public.len() - 4], &c.proof);
        assert_eq!(fail(&r).check, "public-input-length", "{}", r.to_text());
    }
}

#[test]
fn wrong_circuit() {
    let cs = cases();
    for c in &cs {
        // Same layout, different circuit id: one byte of the seed domain changed.
        let mut d = decode(&c.air).unwrap();
        *d.protocol.seed_domain.last_mut().unwrap() ^= 1;
        let other = encode(&d);
        let r = run(&other, &c.public, &c.proof);
        let f = fail(&r);
        assert_eq!(f.stage, Stage::TerminalRelation, "{}", r.to_text());
        assert!(f.cause.contains("the public input or the circuit differs"), "{}", f.cause);
        // A different circuit with a different layout.
        for o in &cs {
            if o.name != c.name && o.public.len() == c.public.len() {
                let r = run(&o.air, &c.public, &c.proof);
                assert_eq!(fail(&r).stage, Stage::Parse, "{}", r.to_text());
            }
        }
    }
}

#[test]
fn wrong_configuration() {
    // A 20-query proof checked against the same circuit with 16 queries.
    let c = demo("fib", 8, 8, 20);
    let other = encode(&fib_air(8, 8, 16, true));
    let r = run(&other, &c.public, &c.proof);
    let f = fail(&r);
    assert_eq!(f.stage, Stage::Parse);
    assert!(f.cause.starts_with("the proof was made for a different configuration: its length matches this circuit with 20 queries instead of 16"), "{}", f.cause);
    // Blowup 9 against blowup 8.
    let other = encode(&fib_air(8, 9, 20, true));
    let r = run(&other, &c.public, &c.proof);
    assert!(fail(&r).cause.contains("log_blowup 8 instead of 9"), "{}", r.to_text());
    // Zero knowledge off against on: a different layout altogether.
    let other = encode(&fib_air(8, 8, 20, false));
    let r = run(&other, &c.public, &c.proof);
    assert_eq!(fail(&r).stage, Stage::Parse, "{}", r.to_text());
}

#[test]
fn trace_that_does_not_satisfy_the_constraints() {
    for row in [0usize, 100, 255] {
        let air = encode(&fib_air(8, 8, 20, true));
        let (mut t, pv) = fib_trace(8, 2, 3);
        t[1][row] = (t[1][row] + 1) % 0x7fff_ffff;
        let public = pub_bytes(&pv);
        let (proof, _) = prove_air(&air, &[&public], &t, &[], &AirRandomness::Seed([7; 32]), true, Sha256).expect("unchecked prove");
        let r = run(&air, &public, &proof);
        let f = fail(&r);
        assert_eq!(f.stage, Stage::TerminalRelation, "{}", r.to_text());
        assert!(f.cause.starts_with("the prover's trace does not satisfy the constraints"), "{}", f.cause);
        // Constraint names supplied by a front end are attached to the failure.
        let mut m = solmath_stark_explain::SourceMap::default();
        m.constraints.insert(1, solmath_stark_explain::SourceName { name: "fib_step_b".into(), location: None });
        let named = explain_proof(&air, &[&public], &proof, Some(&m));
        assert!(named.failure.unwrap().names.contains(&"constraint 1: fib_step_b".to_string()));
    }
}

/// NOTES.md finding F1 (resolved in format v2): a seed domain of 161 to 255 bytes is now
/// rejected by `validate` with `Protocol` (max 160 bytes, matching the verifier core).
#[test]
fn finding_f1_long_seed_domain() {
    let c = cases().remove(0);
    let mut d = decode(&c.air).unwrap();
    d.protocol.seed_domain = vec![b's'; 200];
    let air = encode(&d);
    assert_eq!(solmath_stark_air::validate(&air), Err(solmath_stark_air::Error::Protocol));
    let r = run(&air, &c.public, &c.proof);
    assert_eq!(r.reference_error.as_deref(), Some("Protocol"));
    assert_eq!(fail(&r).stage, Stage::Description, "{}", r.to_text());
}

/// NOTES.md finding F2 (resolved in format v2): unequal C1 and C2 multiproof slots are now
/// rejected by `validate` with `Protocol`.
#[test]
fn finding_f2_unequal_slots() {
    let c = demo("fib", 8, 8, 20);
    let mut d = decode(&c.air).unwrap();
    d.protocol.slot_nodes[1] += 1;
    let air = encode(&d);
    assert_eq!(solmath_stark_air::validate(&air), Err(solmath_stark_air::Error::Protocol));
    let r = run(&air, &c.public, &c.proof);
    assert_eq!(r.reference_error.as_deref(), Some("Protocol"), "{}", r.to_text());
    assert_eq!(fail(&r).stage, Stage::Description, "{}", r.to_text());
}

#[test]
fn v2_masked_fib_accepted_and_tampered_explained() {
    use solmath_stark::Digest32;
    let d = solmath_stark_prover::demo::masked_fib(10, 13, 21);
    let air_b = encode(&d);
    let (mut t, pv) = fib_trace(9, 2, 3);
    for c in &mut t {
        c.resize(1 << 10, 0);
    }
    let public = pub_bytes(&pv);
    let (proof, _) = prove_air(&air_b, &[&public], &t, &[], &AirRandomness::Seed([42; 32]), false, Sha256).expect("masked fib proves");
    let ok = explain_proof(&air_b, &[&public], &proof, None);
    assert!(ok.accepted && ok.consistent, "{}", ok.to_text());
    // Flip a byte in the proof and verify explain_proof agrees with reference and verify_explained.
    let mut bad = proof.clone();
    let mid = bad.len() / 2;
    bad[mid] ^= 0x01;
    let rep = explain_proof(&air_b, &[&public], &bad, None);
    assert!(!rep.accepted && rep.consistent, "{}", rep.to_text());
    let air = solmath_stark_air::view(&air_b).unwrap();
    let cfg = solmath_stark_air::stark_config(&air, solmath_stark::AirBinding::Hash(Sha256.digest(&[&air_b])));
    let exp_err = solmath_stark::verify_explained(&cfg, &[&public], &bad, &solmath_stark_prover::air::AirEvaluator { air }, &air.weights(), Sha256);
    assert!(exp_err.is_err());
}
