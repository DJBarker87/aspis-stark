//! Ready-made committed range-check template example.

use solmath_stark_gadgets::templates::{
    encode_bytes32, range_check, RangeCheckConfig, RangeCheckPublic, RangeCheckWitness,
};

fn main() {
    let tpl = range_check(RangeCheckConfig::default()).expect("compile range_check");
    println!("{}", tpl.report());

    let value = 250_000u32;
    let blinding: Vec<u32> = (1..=10).map(|i| i * 997).collect();
    let public = RangeCheckPublic {
        commitment: tpl.commit(value, &blinding),
        min: 100_000,
        max: 500_000,
        bound: encode_bytes32(&[0x42u8; 32]).to_vec(),
    };
    let witness = RangeCheckWitness { value, blinding };

    let proof = tpl.prove(&public, &witness).expect("prove");
    assert!(tpl.verify(&public, &proof.bytes));
    println!("verified range_check proof ({} bytes, {:.2} s)", proof.bytes.len(), proof.seconds);

    let mut wrong = public.clone();
    wrong.max = 200_000;
    assert!(!tpl.verify(&wrong, &proof.bytes));
}
