//! Ready-made allowlist membership template example.

use aspis_stark_gadgets::templates::{allowlist, AllowlistConfig, AllowlistPublic, AllowlistWitness};

fn main() {
    let tpl = allowlist(AllowlistConfig::default()).expect("compile allowlist");
    println!("{}", tpl.report());

    let secrets: Vec<Vec<u32>> = (0..4u32)
        .map(|i| (0..10u32).map(|j| 1000 * i + j + 1).collect())
        .collect();
    let leaves: Vec<[u32; 10]> = secrets.iter().map(|s| tpl.leaf(s)).collect();
    let (root, siblings) = tpl.proof_for_leaf(&leaves, 2);

    let public = AllowlistPublic { root };
    let witness = AllowlistWitness { secret: secrets[2].clone(), index: 2, siblings };
    let proof = tpl.prove(&public, &witness).expect("prove");
    assert!(tpl.verify(&public, &proof.bytes));
    println!("verified allowlist proof ({} bytes, {:.2} s)", proof.bytes.len(), proof.seconds);

    let mut wrong = public.clone();
    wrong.root[0] ^= 1;
    assert!(!tpl.verify(&wrong, &proof.bytes));
}
