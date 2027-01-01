//! End-to-end compile, cost-report, prove, verify, and tamper tests for all four
//! ready-made circuit templates.

use aspis_stark_circuit::ceiling::MAX_VERIFY_CEILING;
use aspis_stark_circuit::P;
use aspis_stark_gadgets::templates::{
    allowlist, claim, encode_bytes32, preimage, range_check, AllowlistConfig, AllowlistPublic,
    AllowlistWitness, ClaimConfig, ClaimPublic, ClaimWitness, PreimageConfig, PreimagePublic,
    PreimageWitness, RangeCheckConfig, RangeCheckPublic, RangeCheckWitness, DOMAIN_COMMITMENT,
    DOMAIN_LEAF, DOMAIN_NODE, DOMAIN_NULLIFIER, DOMAIN_PREIMAGE,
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

        let public = AllowlistPublic { root };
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

        // Tampered proof byte rejected.
        assert!(!tpl.verify(&public, &flip_proof_byte(&proof.bytes)), "tampered proof accepted");

        // Outsider secret refused by checker/prover.
        let mut bad_secret = secrets[4].clone();
        bad_secret[0] = (bad_secret[0] + 1) % P;
        let bad_w = AllowlistWitness { secret: bad_secret, index: 4, siblings };
        assert!(tpl.prove_with_seed(&public, &bad_w, [1; 32]).is_err(), "outsider secret proved");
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
        let public = PreimagePublic { digest: tpl.digest(&msg) };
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
            let pub2 = PreimagePublic { digest: tpl2.digest(&msg2) };
            let pr2 = tpl2.prove_with_seed(&pub2, &PreimageWitness { preimage: msg2 }, [4; 32]).expect("prove len=28");
            assert!(tpl2.verify(&pub2, &pr2.bytes));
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
        let public = RangeCheckPublic {
            commitment: tpl.commit(value, &blinding),
            min: 100_000,
            max: 500_000,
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
            let p = RangeCheckPublic { commitment: tpl.commit(v, &blinding), min: mn, max: mx };
            let tr = tpl.witness(&p, &RangeCheckWitness { value: v, blinding: blinding.clone() }).unwrap();
            assert!(tpl.circuit.check(&tr).ok(), "boundary ({v}, {mn}, {mx}) failed");
        }

        // Tampered commitment, min, max, and proof byte rejected.
        let mut bad_cm = public.clone();
        bad_cm.commitment[0] = (bad_cm.commitment[0] + 1) % P;
        assert!(!tpl.verify(&bad_cm, &proof.bytes), "tampered commitment accepted");

        let mut bad_min = public.clone();
        bad_min.min = 100_001;
        assert!(!tpl.verify(&bad_min, &proof.bytes), "tampered min accepted");

        let mut bad_max = public.clone();
        bad_max.max = 499_999;
        assert!(!tpl.verify(&bad_max, &proof.bytes), "tampered max accepted");

        assert!(!tpl.verify(&public, &flip_proof_byte(&proof.bytes)), "tampered proof accepted");

        // Out-of-range witnesses (below min, above max, inverted bounds, out-of-2^30 bound, wrong blinding) refused.
        let below = RangeCheckPublic { commitment: tpl.commit(99_999, &blinding), min: 100_000, max: 500_000 };
        assert!(tpl.prove_with_seed(&below, &RangeCheckWitness { value: 99_999, blinding: blinding.clone() }, [5; 32]).is_err());

        let above = RangeCheckPublic { commitment: tpl.commit(500_001, &blinding), min: 100_000, max: 500_000 };
        assert!(tpl.prove_with_seed(&above, &RangeCheckWitness { value: 500_001, blinding: blinding.clone() }, [5; 32]).is_err());

        // Modular wraparound attempt: min = P - 5, value = 1 (so value - min = 6 mod P < 2^30).
        let wrap_min = RangeCheckPublic { commitment: tpl.commit(1, &blinding), min: P - 5, max: 100 };
        assert!(tpl.prove_with_seed(&wrap_min, &RangeCheckWitness { value: 1, blinding: blinding.clone() }, [5; 32]).is_err());

        // Wrong blinding refused.
        let mut bad_blind = blinding.clone();
        bad_blind[0] = (bad_blind[0] + 1) % P;
        assert!(tpl.prove_with_seed(&public, &RangeCheckWitness { value, blinding: bad_blind }, [5; 32]).is_err());
    }
}
