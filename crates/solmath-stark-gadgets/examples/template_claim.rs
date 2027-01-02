//! Ready-made one-time claim with nullifier and recipient binding example.

use solmath_stark_gadgets::templates::{
    claim, encode_bytes32, ClaimConfig, ClaimPublic, ClaimWitness,
};

fn main() {
    let tpl = claim(ClaimConfig { app_id: 42, ..ClaimConfig::default() }).expect("compile claim");
    println!("{}", tpl.report());

    let secrets: Vec<Vec<u32>> = (0..4u32)
        .map(|i| (0..10u32).map(|j| 2000 * i + j + 1).collect())
        .collect();
    let leaves: Vec<[u32; 10]> = secrets.iter().map(|s| tpl.leaf(s)).collect();
    let (root, siblings) = tpl.proof_for_leaf(&leaves, 1);

    let recipient = [0xabu8; 32];
    let public = ClaimPublic {
        root,
        nullifier: tpl.nullifier(&secrets[1]),
        bound: encode_bytes32(&recipient).to_vec(),
    };
    let witness = ClaimWitness { secret: secrets[1].clone(), index: 1, siblings };
    let proof = tpl.prove(&public, &witness).expect("prove");
    assert!(tpl.verify(&public, &proof.bytes));
    println!("verified claim proof ({} bytes, {:.2} s)", proof.bytes.len(), proof.seconds);

    let mut replayed = public.clone();
    replayed.bound = encode_bytes32(&[0xcdu8; 32]).to_vec();
    assert!(!tpl.verify(&replayed, &proof.bytes));
}
