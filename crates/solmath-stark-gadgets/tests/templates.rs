//! End-to-end compile, cost-report, prove, verify, and tamper tests for all four
//! ready-made circuit templates.

use solmath_stark_circuit::ceiling::MAX_VERIFY_CEILING;
use solmath_stark_circuit::P;
use solmath_stark_gadgets::templates::{
    allowlist, claim, decode_bytes32, encode_bytes32, preimage, range_check, AllowlistConfig,
    AllowlistPublic, AllowlistWitness, ClaimConfig, ClaimPublic, ClaimWitness, PreimageConfig,
    PreimagePublic, PreimageWitness, RangeCheckConfig, RangeCheckPublic, RangeCheckWitness,
    DOMAIN_COMMITMENT, DOMAIN_LEAF, DOMAIN_NODE, DOMAIN_NULLIFIER, DOMAIN_PREIMAGE,
};

fn flip_proof_byte(proof: &[u8]) -> Vec<u8> {
    let mut bad = proof.to_vec();
    let idx = bad.len() / 2;
    bad[idx] ^= 1;
    bad
}

#[test]
fn domains_are_distinct_and_nonzero() {
    let domains = [DOMAIN_LEAF, DOMAIN_NODE, DOMAIN_NULLIFIER, DOMAIN_COMMITMENT, DOMAIN_PREIMAGE];
    for (i, &d) in domains.iter().enumerate() {
        assert!(d != 0 && d < P, "domain {i} out of range");
        for (j, &e) in domains.iter().enumerate() {
            if i != j {
                assert_ne!(d, e, "domains {i} and {j} collide");
            }
        }
    }
}

#[test]
fn template_allowlist_e2e_and_tamper() {
    for masked in [false, true] {
        let cfg = AllowlistConfig { masked, ..AllowlistConfig::default() };
        let tpl = allowlist(cfg).expect("compile allowlist");
        let r = tpl.report();
        assert_eq!(tpl.compiled.desc.masked, masked);
        assert_eq!(r.rows, 1024);
        assert_eq!(tpl.compiled.desc.n_c2, if masked { 2 } else { 1 });
        println!(
            "=== TEMPLATE: allowlist (masked={masked}, depth={}, secret_len={}) ===\n{r}",
            tpl.config.depth, tpl.config.secret_len
        );
        assert!(
            r.verify_ceiling_cu <= MAX_VERIFY_CEILING,
            "allowlist (masked={masked}) verify ceiling {} exceeds {}",
            r.verify_ceiling_cu,
            MAX_VERIFY_CEILING
        );

        let secrets: Vec<Vec<u32>> = (0..6u32)
            .map(|i| (0..tpl.config.secret_len as u32).map(|j| 1000 * i + j + 7).collect())
            .collect();
        let leaves: Vec<[u32; 10]> = secrets.iter().map(|s| tpl.leaf(s)).collect();
        let (root, siblings) = tpl.proof_for_leaf(&leaves, 4);

        let recipient = encode_bytes32(&[0x41u8; 32]).to_vec();
        let public = AllowlistPublic { root, bound: recipient };
        let witness = AllowlistWitness { secret: secrets[4].clone(), index: 4, siblings: siblings.clone() };
        let proof = tpl.prove_with_seed(&public, &witness, [1; 32]).expect("prove allowlist");
        println!(
            "allowlist (masked={masked}) proved: rows={} cols={} ceil={} proof={}B txs={} prove={:.2}s",
            r.rows, r.columns, r.verify_ceiling_cu, proof.bytes.len(), r.proof_upload_txs, proof.seconds
        );
        assert!(tpl.verify(&public, &proof.bytes), "honest allowlist proof rejected");

        // Tampered public root rejected.
        let mut bad_pub = public.clone();
        bad_pub.root[0] = (bad_pub.root[0] + 1) % P;
        assert!(!tpl.verify(&bad_pub, &proof.bytes), "tampered root accepted");

        // Replaying proof for a different bound recipient rejected.
        let mut other_recipient = public.clone();
        other_recipient.bound = encode_bytes32(&[0x91u8; 32]).to_vec();
        assert!(!tpl.verify(&other_recipient, &proof.bytes), "replayed allowlist bound accepted");

        // Tampered proof byte rejected.
        assert!(!tpl.verify(&public, &flip_proof_byte(&proof.bytes)), "tampered proof accepted");

        // Outsider secret refused by checker/prover.
        let mut bad_secret = secrets[4].clone();
        bad_secret[0] = (bad_secret[0] + 1) % P;
        let bad_w = AllowlistWitness { secret: bad_secret, index: 4, siblings };
        assert!(tpl.prove_with_seed(&public, &bad_w, [1; 32]).is_err(), "outsider secret proved");

        if masked {
            // Optional bound omitted (`bound_len = 0`) also compiles and verifies.
            let no_bound = allowlist(AllowlistConfig { depth: 4, bound_len: 0, masked: true, ..AllowlistConfig::default() }).expect("compile no-bound");
            let (r4, s4) = no_bound.proof_for_leaf(&leaves, 1);
            let p4 = AllowlistPublic { root: r4, bound: vec![] };
            let w4 = AllowlistWitness { secret: secrets[1].clone(), index: 1, siblings: s4 };
            let pr4 = no_bound.prove_with_seed(&p4, &w4, [11; 32]).expect("prove no-bound");
            assert!(no_bound.verify(&p4, &pr4.bytes));
        }
    }
}

#[test]
fn template_claim_e2e_and_tamper() {
    for masked in [false, true] {
        let cfg = ClaimConfig { masked, ..ClaimConfig::default() };
        let tpl = claim(cfg).expect("compile claim");
        let r = tpl.report();
        assert_eq!(tpl.compiled.desc.masked, masked);
        assert_eq!(r.rows, 1024);
        assert_eq!(tpl.compiled.desc.n_c2, if masked { 4 } else { 2 });
        println!(
            "=== TEMPLATE: claim (masked={masked}, depth={}, secret_len={}, app_id={}, bound_len={}) ===\n{r}",
            tpl.config.depth, tpl.config.secret_len, tpl.config.app_id, tpl.config.bound_len
        );
        assert!(
            r.verify_ceiling_cu <= MAX_VERIFY_CEILING,
            "claim (masked={masked}) verify ceiling {} exceeds {}",
            r.verify_ceiling_cu,
            MAX_VERIFY_CEILING
        );

        let secrets: Vec<Vec<u32>> = (0..5u32)
            .map(|i| (0..tpl.config.secret_len as u32).map(|j| 2000 * i + j + 11).collect())
            .collect();
        let leaves: Vec<[u32; 10]> = secrets.iter().map(|s| tpl.leaf(s)).collect();
        let (root, siblings) = tpl.proof_for_leaf(&leaves, 2);

        // Distinct app_id produces a distinct nullifier for the exact same secret.
        let other_app = claim(ClaimConfig { app_id: 2, depth: 4, masked, ..ClaimConfig::default() }).expect("compile app 2");
        assert_ne!(tpl.nullifier(&secrets[2]), other_app.nullifier(&secrets[2]));

        let recipient = encode_bytes32(&[0x42u8; 32]).to_vec();
        let public = ClaimPublic {
            root,
            nullifier: tpl.nullifier(&secrets[2]),
            bound: recipient,
        };
        let witness = ClaimWitness { secret: secrets[2].clone(), index: 2, siblings: siblings.clone() };
        let proof = tpl.prove_with_seed(&public, &witness, [2; 32]).expect("prove claim");
        println!(
            "claim (masked={masked}) proved: rows={} cols={} ceil={} proof={}B txs={} prove={:.2}s",
            r.rows, r.columns, r.verify_ceiling_cu, proof.bytes.len(), r.proof_upload_txs, proof.seconds
        );
        assert!(tpl.verify(&public, &proof.bytes), "honest claim proof rejected");

        // Tampered root rejected.
        let mut bad_root = public.clone();
        bad_root.root[3] = (bad_root.root[3] + 1) % P;
        assert!(!tpl.verify(&bad_root, &proof.bytes), "tampered root accepted");

        // Tampered nullifier rejected.
        let mut bad_nf = public.clone();
        bad_nf.nullifier[0] = (bad_nf.nullifier[0] + 1) % P;
        assert!(!tpl.verify(&bad_nf, &proof.bytes), "tampered nullifier accepted");

        // Replaying proof for a different recipient (bound value) rejected.
        let mut other_recipient = public.clone();
        other_recipient.bound = encode_bytes32(&[0x99u8; 32]).to_vec();
        assert!(!tpl.verify(&other_recipient, &proof.bytes), "replayed recipient bound accepted");

        // Tampered proof byte rejected.
        assert!(!tpl.verify(&public, &flip_proof_byte(&proof.bytes)), "tampered proof accepted");

        // Wrong nullifier for valid member secret refused by checker/prover.
        let wrong_nf_pub = ClaimPublic {
            root,
            nullifier: tpl.nullifier(&secrets[3]),
            bound: public.bound.clone(),
        };
        assert!(tpl.prove_with_seed(&wrong_nf_pub, &witness, [2; 32]).is_err(), "mismatched nullifier proved");

        if masked {
            // Optional bound omitted (`bound_len = 0`) also compiles and verifies.
            let no_bound = claim(ClaimConfig { depth: 4, bound_len: 0, masked: true, ..ClaimConfig::default() }).expect("compile no-bound");
            let (r4, s4) = no_bound.proof_for_leaf(&leaves, 1);
            let p4 = ClaimPublic { root: r4, nullifier: no_bound.nullifier(&secrets[1]), bound: vec![] };
            let w4 = ClaimWitness { secret: secrets[1].clone(), index: 1, siblings: s4 };
            let pr4 = no_bound.prove_with_seed(&p4, &w4, [9; 32]).expect("prove no-bound");
            assert!(no_bound.verify(&p4, &pr4.bytes));
        }
    }
}

#[test]
fn template_preimage_e2e_and_tamper() {
    for masked in [false, true] {
        let cfg = PreimageConfig { masked, ..PreimageConfig::default() };
        let tpl = preimage(cfg).expect("compile preimage");
        let r = tpl.report();
        assert_eq!(tpl.compiled.desc.masked, masked);
        assert_eq!(r.rows, if masked { 1024 } else { 256 });
        assert_eq!(tpl.compiled.desc.n_c2, if masked { 2 } else { 1 });
        println!("=== TEMPLATE: preimage (masked={masked}, len={}) ===\n{r}", tpl.config.len);
        assert!(
            r.verify_ceiling_cu <= MAX_VERIFY_CEILING,
            "preimage (masked={masked}) verify ceiling {} exceeds {}",
            r.verify_ceiling_cu,
            MAX_VERIFY_CEILING
        );

        let msg: Vec<u32> = (0..tpl.config.len as u32).map(|i| 31337 + i * 19).collect();
        let recipient = encode_bytes32(&[0x43u8; 32]).to_vec();
        let public = PreimagePublic { digest: tpl.digest(&msg), bound: recipient };
        let witness = PreimageWitness { preimage: msg.clone() };
        let proof = tpl.prove_with_seed(&public, &witness, [3; 32]).expect("prove preimage");
        println!(
            "preimage (masked={masked}) proved: rows={} cols={} ceil={} proof={}B txs={} prove={:.2}s",
            r.rows, r.columns, r.verify_ceiling_cu, proof.bytes.len(), r.proof_upload_txs, proof.seconds
        );
        assert!(tpl.verify(&public, &proof.bytes), "honest preimage proof rejected");

        // Tampered digest rejected.
        let mut bad_pub = public.clone();
        bad_pub.digest[9] = (bad_pub.digest[9] + 1) % P;
        assert!(!tpl.verify(&bad_pub, &proof.bytes), "tampered digest accepted");

        // Replaying proof for a different bound recipient rejected.
        let mut other_recipient = public.clone();
        other_recipient.bound = encode_bytes32(&[0x93u8; 32]).to_vec();
        assert!(!tpl.verify(&other_recipient, &proof.bytes), "replayed preimage bound accepted");

        // Tampered proof byte rejected.
        assert!(!tpl.verify(&public, &flip_proof_byte(&proof.bytes)), "tampered proof accepted");

        // Wrong preimage refused by checker/prover.
        let mut bad_msg = msg.clone();
        bad_msg[0] = (bad_msg[0] + 1) % P;
        assert!(tpl.prove_with_seed(&public, &PreimageWitness { preimage: bad_msg }, [3; 32]).is_err());

        if masked {
            // Multi-block configurable length (28 elements = 2 blocks) also works.
            let tpl2 = preimage(PreimageConfig { len: 28, masked: true, ..PreimageConfig::default() }).expect("compile len=28");
            let msg2: Vec<u32> = (0..28u32).map(|i| i * 101 + 5).collect();
            let pub2 = PreimagePublic { digest: tpl2.digest(&msg2), bound: encode_bytes32(&[0x44u8; 32]).to_vec() };
            let pr2 = tpl2.prove_with_seed(&pub2, &PreimageWitness { preimage: msg2 }, [4; 32]).expect("prove len=28");
            assert!(tpl2.verify(&pub2, &pr2.bytes));

            // Optional bound omitted (`bound_len = 0`) also compiles and verifies.
            let no_bound = preimage(PreimageConfig { bound_len: 0, masked: true, ..PreimageConfig::default() }).expect("compile no-bound");
            let pub_nb = PreimagePublic { digest: no_bound.digest(&msg), bound: vec![] };
            let pr_nb = no_bound.prove_with_seed(&pub_nb, &PreimageWitness { preimage: msg }, [12; 32]).expect("prove no-bound");
            assert!(no_bound.verify(&pub_nb, &pr_nb.bytes));
        }
    }
}

#[test]
fn template_range_check_e2e_and_tamper() {
    for masked in [false, true] {
        let cfg = RangeCheckConfig { masked, ..RangeCheckConfig::default() };
        let tpl = range_check(cfg).expect("compile range_check");
        let r = tpl.report();
        assert_eq!(tpl.compiled.desc.masked, masked);
        assert_eq!(r.rows, if masked { 1024 } else { 256 });
        assert_eq!(tpl.compiled.desc.n_c2, if masked { 2 } else { 1 });
        println!(
            "=== TEMPLATE: range_check (masked={masked}, bits={}, blinding_len={}) ===\n{r}",
            tpl.config.bits, tpl.config.blinding_len
        );
        assert!(
            r.verify_ceiling_cu <= MAX_VERIFY_CEILING,
            "range_check (masked={masked}) verify ceiling {} exceeds {}",
            r.verify_ceiling_cu,
            MAX_VERIFY_CEILING
        );

        let value = 250_000u32;
        let blinding: Vec<u32> = (0..tpl.config.blinding_len as u32).map(|i| 5000 + i * 29).collect();
        let recipient = encode_bytes32(&[0x45u8; 32]).to_vec();
        let public = RangeCheckPublic {
            commitment: tpl.commit(value, &blinding),
            min: 100_000,
            max: 500_000,
            bound: recipient.clone(),
        };
        let witness = RangeCheckWitness { value, blinding: blinding.clone() };
        let proof = tpl.prove_with_seed(&public, &witness, [5; 32]).expect("prove range_check");
        println!(
            "range_check (masked={masked}) proved: rows={} cols={} ceil={} proof={}B txs={} prove={:.2}s",
            r.rows, r.columns, r.verify_ceiling_cu, proof.bytes.len(), r.proof_upload_txs, proof.seconds
        );
        assert!(tpl.verify(&public, &proof.bytes), "honest range_check proof rejected");

        // Boundary cases: value == min and value == max pass native check.
        for (v, mn, mx) in [(0u32, 0u32, 0u32), (100, 100, 200), (200, 100, 200), ((1 << 30) - 1, 0, (1 << 30) - 1)] {
            let p = RangeCheckPublic { commitment: tpl.commit(v, &blinding), min: mn, max: mx, bound: recipient.clone() };
            let tr = tpl.witness(&p, &RangeCheckWitness { value: v, blinding: blinding.clone() }).unwrap();
            assert!(tpl.circuit.check(&tr).ok(), "boundary ({v}, {mn}, {mx}) failed");
        }

        // Tampered commitment, min, max, bound, and proof byte rejected.
        let mut bad_cm = public.clone();
        bad_cm.commitment[0] = (bad_cm.commitment[0] + 1) % P;
        assert!(!tpl.verify(&bad_cm, &proof.bytes), "tampered commitment accepted");

        let mut bad_min = public.clone();
        bad_min.min = 100_001;
        assert!(!tpl.verify(&bad_min, &proof.bytes), "tampered min accepted");

        let mut bad_max = public.clone();
        bad_max.max = 499_999;
        assert!(!tpl.verify(&bad_max, &proof.bytes), "tampered max accepted");

        let mut other_recipient = public.clone();
        other_recipient.bound = encode_bytes32(&[0x95u8; 32]).to_vec();
        assert!(!tpl.verify(&other_recipient, &proof.bytes), "replayed range_check bound accepted");

        assert!(!tpl.verify(&public, &flip_proof_byte(&proof.bytes)), "tampered proof accepted");

        // Out-of-range witnesses (below min, above max, inverted bounds, out-of-2^30 bound, wrong blinding) refused.
        let below = RangeCheckPublic { commitment: tpl.commit(99_999, &blinding), min: 100_000, max: 500_000, bound: recipient.clone() };
        assert!(tpl.prove_with_seed(&below, &RangeCheckWitness { value: 99_999, blinding: blinding.clone() }, [5; 32]).is_err());

        let above = RangeCheckPublic { commitment: tpl.commit(500_001, &blinding), min: 100_000, max: 500_000, bound: recipient.clone() };
        assert!(tpl.prove_with_seed(&above, &RangeCheckWitness { value: 500_001, blinding: blinding.clone() }, [5; 32]).is_err());

        // Modular wraparound attempt: min = P - 5, value = 1 (so value - min = 6 mod P < 2^30).
        let wrap_min = RangeCheckPublic { commitment: tpl.commit(1, &blinding), min: P - 5, max: 100, bound: recipient.clone() };
        assert!(tpl.prove_with_seed(&wrap_min, &RangeCheckWitness { value: 1, blinding: blinding.clone() }, [5; 32]).is_err());

        // Wrong blinding refused.
        let mut bad_blind = blinding.clone();
        bad_blind[0] = (bad_blind[0] + 1) % P;
        assert!(tpl.prove_with_seed(&public, &RangeCheckWitness { value, blinding: bad_blind }, [5; 32]).is_err());

        if masked {
            // Optional bound omitted (`bound_len = 0`) also compiles and verifies.
            let no_bound = range_check(RangeCheckConfig { bound_len: 0, masked: true, ..RangeCheckConfig::default() }).expect("compile no-bound");
            let p_nb = RangeCheckPublic { commitment: no_bound.commit(value, &blinding), min: 100_000, max: 500_000, bound: vec![] };
            let pr_nb = no_bound.prove_with_seed(&p_nb, &RangeCheckWitness { value, blinding: blinding.clone() }, [13; 32]).expect("prove no-bound");
            assert!(no_bound.verify(&p_nb, &pr_nb.bytes));
        }
    }
}

/// F1: `claim`'s `public.bound` is hashed into the Fiat-Shamir seed (not constrained in the
/// AIR bytecode), changing `bound` makes a copied proof fail, and `decode_bytes32` recovers
/// the exact 32-byte recipient from the public-input buffer.
#[test]
fn f1_claim_bound_is_seed_only_not_constrained() {
    let tpl = claim(ClaimConfig::default()).expect("compile claim");
    let tpl_nobound = claim(ClaimConfig { bound_len: 0, ..ClaimConfig::default() }).expect("compile claim bound_len=0");
    assert_eq!(tpl.compiled.desc.pub_types.len(), 29);
    assert_eq!(tpl_nobound.compiled.desc.pub_types.len(), 20);
    // Identical AIR bytecode, columns, tables, and rowsets: `bound0..bound8` are never
    // constrained in the circuit and enter security solely via the Fiat-Shamir transcript seed.
    assert_eq!(tpl.compiled.desc.program, tpl_nobound.compiled.desc.program);
    assert_eq!(tpl.compiled.desc.tables, tpl_nobound.compiled.desc.tables);
    assert_eq!(tpl.compiled.desc.rowsets, tpl_nobound.compiled.desc.rowsets);
    assert_eq!(tpl.compiled.desc.n_regs, tpl_nobound.compiled.desc.n_regs);
    assert_eq!(tpl.compiled.desc.n_base, tpl_nobound.compiled.desc.n_base);
    assert_eq!(tpl.compiled.desc.n_c2, tpl_nobound.compiled.desc.n_c2);
    assert_eq!(tpl.compiled.desc.n_c1, tpl_nobound.compiled.desc.n_c1);

    let secret: Vec<u32> = (0..10u32).map(|j| 400 + j).collect();
    let leaves = vec![tpl.leaf(&secret)];
    let (root, siblings) = tpl.proof_for_leaf(&leaves, 0);
    let recipient_a = [0x11u8; 32];
    let recipient_b = [0x22u8; 32];
    let bound_a = encode_bytes32(&recipient_a);
    let bound_b = encode_bytes32(&recipient_b);
    assert_eq!(decode_bytes32(&bound_a), Some(recipient_a));
    assert_eq!(decode_bytes32(&bound_b), Some(recipient_b));

    let pub_a = ClaimPublic { root, nullifier: tpl.nullifier(&secret), bound: bound_a.to_vec() };
    let pub_b = ClaimPublic { root, nullifier: tpl.nullifier(&secret), bound: bound_b.to_vec() };
    let w = ClaimWitness { secret, index: 0, siblings };

    // Because `bound` is unconstrained in the AIR, the trace for pub_a satisfies constraints under pub_b,
    // yet the STARK verifier rejects the copied proof under pub_b because `bound` enters the Fiat-Shamir seed.
    let proof_a = tpl.prove_with_seed(&pub_a, &w, [0x77; 32]).expect("prove claim");
    assert!(tpl.verify(&pub_a, &proof_a.bytes), "valid claim proof for recipient A accepted");
    assert!(!tpl.verify(&pub_b, &proof_a.bytes), "copied claim proof with recipient B rejected by Fiat-Shamir seed");
}

/// F2: `allowlist` default (`bound_len = 9`) rejects a copied proof when the bound recipient changes.
#[test]
fn f2_allowlist_redirect_resistance() {
    let tpl = allowlist(AllowlistConfig::default()).expect("compile allowlist");
    assert_eq!(tpl.config.bound_len, 9);
    assert_eq!(tpl.compiled.desc.pub_types.len(), 19);
    let secret: Vec<u32> = (0..10u32).map(|j| 500 + j).collect();
    let leaves = vec![tpl.leaf(&secret)];
    let (root, siblings) = tpl.proof_for_leaf(&leaves, 0);
    let pub_a = AllowlistPublic { root, bound: encode_bytes32(&[0xa1u8; 32]).to_vec() };
    let pub_b = AllowlistPublic { root, bound: encode_bytes32(&[0xb2u8; 32]).to_vec() };
    let proof = tpl.prove_with_seed(&pub_a, &AllowlistWitness { secret, index: 0, siblings }, [0x21; 32]).expect("prove");
    assert!(tpl.verify(&pub_a, &proof.bytes));
    assert!(!tpl.verify(&pub_b, &proof.bytes), "copied allowlist proof with changed bound recipient must fail");
}

/// F2: `preimage` default (`bound_len = 9`) rejects a copied proof when the bound recipient changes.
#[test]
fn f2_preimage_redirect_resistance() {
    let tpl = preimage(PreimageConfig::default()).expect("compile preimage");
    assert_eq!(tpl.config.bound_len, 9);
    assert_eq!(tpl.compiled.desc.pub_types.len(), 19);
    let msg: Vec<u32> = (0..10u32).map(|j| 600 + j).collect();
    let digest = tpl.digest(&msg);
    let pub_a = PreimagePublic { digest, bound: encode_bytes32(&[0xa2u8; 32]).to_vec() };
    let pub_b = PreimagePublic { digest, bound: encode_bytes32(&[0xb3u8; 32]).to_vec() };
    let proof = tpl.prove_with_seed(&pub_a, &PreimageWitness { preimage: msg }, [0x22; 32]).expect("prove");
    assert!(tpl.verify(&pub_a, &proof.bytes));
    assert!(!tpl.verify(&pub_b, &proof.bytes), "copied preimage proof with changed bound recipient must fail");
}

/// F2: `range_check` default (`bound_len = 9`) rejects a copied proof when the bound recipient changes.
#[test]
fn f2_range_check_redirect_resistance() {
    let tpl = range_check(RangeCheckConfig::default()).expect("compile range_check");
    assert_eq!(tpl.config.bound_len, 9);
    assert_eq!(tpl.compiled.desc.pub_types.len(), 21);
    let value = 42_000u32;
    let blinding: Vec<u32> = (0..10u32).map(|j| 700 + j).collect();
    let commitment = tpl.commit(value, &blinding);
    let pub_a = RangeCheckPublic { commitment, min: 1_000, max: 100_000, bound: encode_bytes32(&[0xa3u8; 32]).to_vec() };
    let pub_b = RangeCheckPublic { commitment, min: 1_000, max: 100_000, bound: encode_bytes32(&[0xb4u8; 32]).to_vec() };
    let proof = tpl.prove_with_seed(&pub_a, &RangeCheckWitness { value, blinding }, [0x23; 32]).expect("prove");
    assert!(tpl.verify(&pub_a, &proof.bytes));
    assert!(!tpl.verify(&pub_b, &proof.bytes), "copied range_check proof with changed bound recipient must fail");
}
