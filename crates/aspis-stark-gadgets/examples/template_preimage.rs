//! Ready-made hash preimage template example.

use aspis_stark_gadgets::templates::{preimage, PreimageConfig, PreimagePublic, PreimageWitness};

fn main() {
    let tpl = preimage(PreimageConfig::default()).expect("compile preimage");
    println!("{}", tpl.report());

    let secret: Vec<u32> = (1..=10).map(|i| i * 17).collect();
    let public = PreimagePublic { digest: tpl.digest(&secret) };
    let witness = PreimageWitness { preimage: secret };

    let proof = tpl.prove(&public, &witness).expect("prove");
    assert!(tpl.verify(&public, &proof.bytes));
    println!("verified preimage proof ({} bytes, {:.2} s)", proof.bytes.len(), proof.seconds);

    let mut wrong = public.clone();
    wrong.digest[0] ^= 1;
    assert!(!tpl.verify(&wrong, &proof.bytes));
}
