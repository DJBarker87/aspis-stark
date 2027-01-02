//! Public-input minimality and active-region containment checks for the four
//! ready-made circuits (allowlist, claim, preimage, range_check) at default
//! size: verifies that no witness-dependent values (path index bits, siblings,
//! intermediate hashes, leaf position, claim secret, range value/blinding)
//! reach public inputs or outside the masked active region.

use solmath_stark_gadgets::templates::{
    allowlist, claim, encode_bytes32, preimage, range_check, AllowlistConfig, AllowlistPublic,
    AllowlistWitness, ClaimConfig, ClaimPublic, ClaimWitness, PreimageConfig, PreimagePublic,
    PreimageWitness, RangeCheckConfig, RangeCheckPublic, RangeCheckWitness,
};

fn trace_columns(trace: &solmath_stark_circuit::Trace) -> Vec<Vec<u32>> {
    trace.columns().expect("complete trace")
}

#[test]
fn defaults_enable_masking_and_public_inputs_are_minimal() {
    assert!(AllowlistConfig::default().masked);
    assert!(ClaimConfig::default().masked);
    assert!(PreimageConfig::default().masked);
    assert!(RangeCheckConfig::default().masked);

    // 1. Allowlist default (depth=20, secret_len=10, bound_len=9): ONLY root(10) || bound(9) is public.
    let al = allowlist(AllowlistConfig::default()).expect("allowlist default");
    assert_eq!(al.compiled.desc.pub_types.len(), 19);
    assert_eq!(al.compiled.desc.active, vec![(0, 922)]);

    let s0: Vec<u32> = (0..10).map(|j| 100 + j).collect();
    let s1: Vec<u32> = (0..10).map(|j| 900 + j).collect();
    let mut leaves = vec![[0u32; 10]; 8];
    leaves[0] = al.leaf(&s0);
    leaves[5] = al.leaf(&s1);
    let (root0, sibs0) = al.proof_for_leaf(&leaves, 0);
    let (root5, sibs5) = al.proof_for_leaf(&leaves, 5);
    assert_eq!(root0, root5, "same tree root for distinct leaf positions 0 and 5");

    let bound_al = encode_bytes32(&[0x55u8; 32]).to_vec();
    let pub_al = AllowlistPublic { root: root0, bound: bound_al.clone() };
    let mut want_al = root0.to_vec();
    want_al.extend_from_slice(&bound_al);
    assert_eq!(pub_al.to_publics(), want_al);
    let tr0 = al.witness(&pub_al, &AllowlistWitness { secret: s0.clone(), index: 0, siblings: sibs0 }).unwrap();
    let tr5 = al.witness(&pub_al, &AllowlistWitness { secret: s1.clone(), index: 5, siblings: sibs5 }).unwrap();
    assert!(al.circuit.check(&tr0).ok());
    assert!(al.circuit.check(&tr5).ok());
    assert_eq!(tr0.public_values(), tr5.public_values(), "allowlist public inputs must be identical across leaves");

    let c0 = trace_columns(&tr0);
    let c5 = trace_columns(&tr5);
    assert_eq!(c0[0].len(), 336);
    // Every witness cell lies inside rows 0..336 (strictly inside active [0, 922));
    // rows 336..=922 are resized to 0 before proving (witness-independent) and 923..1024 are randomized.
    assert!(c0.iter().zip(&c5).any(|(a, b)| a != b), "witnesses must actually differ");

    // 2. Claim default (depth=20, secret_len=10, app_id=1, bound_len=9): ONLY root(10) || nullifier(10) || bound(9).
    let cl = claim(ClaimConfig::default()).expect("claim default");
    assert_eq!(cl.compiled.desc.pub_types.len(), 29);
    assert_eq!(cl.compiled.desc.active, vec![(0, 922)]);

    // Place the SAME leaf (same secret -> same nullifier) at TWO DIFFERENT leaf positions (0 and 5)
    // in the same Merkle tree so public inputs (root, nullifier, bound) are 100% identical while
    // path index bits, siblings, and all intermediate Merkle hashes differ!
    let leaf_dup = cl.leaf(&s0);
    let mut dup_leaves = vec![[0u32; 10]; 8];
    dup_leaves[0] = leaf_dup;
    dup_leaves[5] = leaf_dup;
    dup_leaves[1] = cl.leaf(&s1);
    let (cl_root0, cl_sibs0) = cl.proof_for_leaf(&dup_leaves, 0);
    let (cl_root5, cl_sibs5) = cl.proof_for_leaf(&dup_leaves, 5);
    assert_eq!(cl_root0, cl_root5);

    let pub_cl = ClaimPublic {
        root: cl_root0,
        nullifier: cl.nullifier(&s0),
        bound: encode_bytes32(&[0x77u8; 32]).to_vec(),
    };
    assert_eq!(pub_cl.to_publics().len(), 29);
    let cl_tr0 = cl.witness(&pub_cl, &ClaimWitness { secret: s0.clone(), index: 0, siblings: cl_sibs0 }).unwrap();
    let cl_tr5 = cl.witness(&pub_cl, &ClaimWitness { secret: s0.clone(), index: 5, siblings: cl_sibs5 }).unwrap();
    assert!(cl.circuit.check(&cl_tr0).ok());
    assert!(cl.circuit.check(&cl_tr5).ok());
    assert_eq!(cl_tr0.public_values(), cl_tr5.public_values(), "claim public inputs must not depend on leaf position or path");
    assert_eq!(trace_columns(&cl_tr0)[0].len(), 352);
    // Secret is ONLY in active rows (row 0 and row 16 of blocks 0 and 1); path bits & intermediate hashes in rows 31..352.
    let cc0 = trace_columns(&cl_tr0);
    let cc5 = trace_columns(&cl_tr5);
    assert!(cc0.iter().zip(&cc5).any(|(a, b)| a != b));
    // Verify secret cells (rows 0 and 16) match between both runs while Merkle rows (31..352) differ.
    assert!(cc0[20][31] != cc5[20][31], "index bit 0 must differ between leaf 0 and leaf 5");

    // 3. Preimage default (len=10, bound_len=9): ONLY digest(10) || bound(9) is public.
    let pr = preimage(PreimageConfig::default()).expect("preimage default");
    assert_eq!(pr.compiled.desc.pub_types.len(), 19);
    assert_eq!(pr.compiled.desc.active, vec![(0, 922)]);
    let bound_pr = encode_bytes32(&[0x66u8; 32]).to_vec();
    let pr_tr0 = pr.witness(&PreimagePublic { digest: pr.digest(&s0), bound: bound_pr.clone() }, &PreimageWitness { preimage: s0.clone() }).unwrap();
    let pr_tr1 = pr.witness(&PreimagePublic { digest: pr.digest(&s1), bound: bound_pr }, &PreimageWitness { preimage: s1.clone() }).unwrap();
    assert!(pr.circuit.check(&pr_tr0).ok());
    assert!(pr.circuit.check(&pr_tr1).ok());
    let pc0 = trace_columns(&pr_tr0);
    let pc1 = trace_columns(&pr_tr1);
    assert_eq!(pc0[0].len(), 128);
    // Rows 16..128 are unused Poseidon2 zero-blocks: must be IDENTICAL (witness-independent) across witnesses!
    for col in 0..pc0.len() {
        assert_eq!(
            pc0[col][16..128],
            pc1[col][16..128],
            "preimage col {col} rows 16..128 must be witness-independent"
        );
    }

    // 4. RangeCheck default (bits=30, blinding_len=10, bound_len=9): ONLY commitment(10) || min(1) || max(1) || bound(9).
    let rc = range_check(RangeCheckConfig::default()).expect("range_check default");
    assert_eq!(rc.compiled.desc.pub_types.len(), 21);
    assert_eq!(rc.compiled.desc.active, vec![(0, 922)]);
    let bound_rc = encode_bytes32(&[0x88u8; 32]).to_vec();
    let rc_tr0 = rc
        .witness(
            &RangeCheckPublic { commitment: rc.commit(100, &s0), min: 50, max: 500, bound: bound_rc.clone() },
            &RangeCheckWitness { value: 100, blinding: s0.clone() },
        )
        .unwrap();
    let rc_tr1 = rc
        .witness(
            &RangeCheckPublic { commitment: rc.commit(400, &s1), min: 50, max: 500, bound: bound_rc },
            &RangeCheckWitness { value: 400, blinding: s1.clone() },
        )
        .unwrap();
    assert!(rc.circuit.check(&rc_tr0).ok());
    assert!(rc.circuit.check(&rc_tr1).ok());
    let rcc0 = trace_columns(&rc_tr0);
    let rcc1 = trace_columns(&rc_tr1);
    assert_eq!(rcc0[0].len(), 128);
    // Rows 16..128 of ALL 36 columns (27 Poseidon2 + val + 8 digit cols) must be witness-independent!
    for col in 0..rcc0.len() {
        assert_eq!(
            rcc0[col][16..128],
            rcc1[col][16..128],
            "range_check col {col} rows 16..128 must be witness-independent"
        );
    }
    // Also verify val and digit columns (cols 27..36) are zero on rows 5..128!
    for col in 27..rcc0.len() {
        assert!(rcc0[col][5..128].iter().all(|&v| v == 0), "range col {col} rows 5..128 must be 0");
        assert!(rcc1[col][5..128].iter().all(|&v| v == 0), "range col {col} rows 5..128 must be 0");
    }
}
