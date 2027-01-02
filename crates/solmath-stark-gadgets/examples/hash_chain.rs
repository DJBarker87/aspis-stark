//! Hash chain of fixed length `K`: public starting digest `x_0`, public final
//! digest `x_K`, and `x_{i+1} = hash(CHAIN_DOMAIN, x_i)` for `0 <= i < K`.

use solmath_stark_circuit::*;
use solmath_stark_gadgets::poseidon::native_hash;
use solmath_stark_gadgets::{hash, Digest, Poseidon2Unit, Wire};

/// Chain length (each link is one 16-row Poseidon2 block; 16 blocks fill a
/// 256-row trace).
pub const K: usize = 16;
/// Nonzero domain separator for the hash chain.
pub const CHAIN_DOMAIN: u32 = 0x4348_4149; // "CHAI"

/// Build a hash-chain circuit of length `k`.
pub fn hash_chain_circuit(k: usize) -> Circuit {
    assert!(k >= 1);
    let mut c = Circuit::new(rows(16 * k));
    let unit = Poseidon2Unit::new(&mut c, "p2");
    let start_pub: [PublicInput; 10] = std::array::from_fn(|j| c.public_input(&format!("start{j}")));
    let end_pub: [PublicInput; 10] = std::array::from_fn(|j| c.public_input(&format!("end{j}")));
    let mut cur: Digest = std::array::from_fn(|j| Wire::input_at("start", j));
    for step in 0..k {
        let next = hash(&mut c, &unit, CHAIN_DOMAIN, &cur);
        if step == 0 {
            for (j, p) in start_pub.iter().enumerate() {
                c.on_row(0, unit.col(j).eq(*p)).named(format!("start digest {j}"));
            }
        }
        cur = next;
    }
    for (j, p) in end_pub.iter().enumerate() {
        let cell = cur[j].cell_ref().unwrap();
        c.on_row(cell.row, cell.col.eq(*p)).named(format!("end digest {j}"));
    }
    unit.finish(&mut c);
    c
}

/// Witness inputs for a chain of length `k` starting from `start`.
pub fn hash_chain_inputs(start: [u32; 10], k: usize) -> (Inputs, [u32; 10]) {
    let mut cur = start;
    for _ in 0..k {
        cur = native_hash(CHAIN_DOMAIN, &cur);
    }
    let mut inp = Inputs::new().set_vec("start", start.to_vec());
    for (j, v) in start.iter().enumerate() {
        inp = inp.set(&format!("start{j}"), *v);
    }
    for (j, v) in cur.iter().enumerate() {
        inp = inp.set(&format!("end{j}"), *v);
    }
    (inp, cur)
}

pub fn main() {
    let c = hash_chain_circuit(K);
    let compiled = c.compile().expect("compile");
    println!("{}", compiled.report);

    let start: [u32; 10] = std::array::from_fn(|j| 100 + j as u32);
    let (inp, end) = hash_chain_inputs(start, K);
    let trace = c.witness(&inp).expect("witness");
    assert!(c.check(&trace).ok());
    let proof = compiled.prove(&c, &trace).expect("prove");
    assert!(compiled.verify(&proof.publics, &proof.bytes));
    println!("hash chain (k = {K}): proof of {} bytes verified", proof.bytes.len());

    // Wrong claimed end digest: checker and prover refuse.
    let bad_inp = inp.set("end0", (end[0] + 1) % P);
    let bad = c.witness(&bad_inp).expect("witness");
    let report = c.check(&bad);
    assert!(!report.ok());
    println!("wrong end digest refused: {}", report.failures[0].name);
    assert!(compiled.prove(&c, &bad).is_err());
}
