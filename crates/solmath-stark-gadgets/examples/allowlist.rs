//! Allowlist membership: a public Merkle root, a private member and path.
//!
//! The circuit proves that the prover knows a member `m` (nine field
//! elements, for example a 32-byte address in 30-bit pieces) whose leaf
//! `hash(leaf, m)` is in the depth-20 tree with the public root.

use solmath_stark_circuit::*;
use solmath_stark_gadgets::merkle::{native_tree, MerkleDomains, MerklePath};
use solmath_stark_gadgets::poseidon::native_hash;
use solmath_stark_gadgets::{merkle_membership, Poseidon2Unit, Wire};

const DEPTH: usize = 20;
const MEMBER_LEN: usize = 9;

/// The circuit: one Poseidon2 unit, one membership check.
pub fn allowlist_circuit() -> Circuit {
    let mut c = Circuit::new(rows(16 * (DEPTH + 1)));
    let unit = Poseidon2Unit::new(&mut c, "p2");
    let root: [PublicInput; 10] = std::array::from_fn(|j| c.public_input(&format!("root{j}")));
    let member = Wire::inputs("member", MEMBER_LEN);
    let path = MerklePath::from_inputs("path", DEPTH);
    merkle_membership(&mut c, &unit, "allowlist", &root, &member, &path, DEPTH, MerkleDomains::default());
    unit.finish(&mut c);
    c
}

/// Witness inputs for member `k` of a native tree of `members`.
pub fn allowlist_inputs(members: &[[u32; MEMBER_LEN]], k: usize) -> Inputs {
    let d = MerkleDomains::default();
    let leaves: Vec<[u32; 10]> = members.iter().map(|m| native_hash(d.leaf, m)).collect();
    let levels = native_tree(d.node, &leaves, DEPTH);
    let sibling = |l: usize| levels[l].get((k >> l) ^ 1).copied().unwrap_or([0; 10]);
    let mut inp = Inputs::new()
        .set_vec("member", members[k].to_vec())
        .set_vec("path.bits", (0..DEPTH).map(|l| ((k >> l) & 1) as u32).collect())
        .set_vec("path.siblings", (0..DEPTH).flat_map(sibling).collect());
    for (j, v) in levels[DEPTH][0].iter().enumerate() {
        inp = inp.set(&format!("root{j}"), *v);
    }
    inp
}

pub fn main() {
    let members: Vec<[u32; MEMBER_LEN]> = (0..5u32).map(|i| std::array::from_fn(|j| 1000 * i + j as u32)).collect();
    let c = allowlist_circuit();
    let compiled = c.compile().expect("compile");
    println!("{}", compiled.report);

    let trace = c.witness(&allowlist_inputs(&members, 3)).expect("witness");
    assert!(c.check(&trace).ok());
    let proof = compiled.prove(&c, &trace).expect("prove");
    assert!(compiled.verify(&proof.publics, &proof.bytes));
    println!("member 3: proof of {} bytes verified", proof.bytes.len());

    // Someone outside the list: the root check fails and the prover refuses.
    let mut outsider = allowlist_inputs(&members, 3);
    outsider.1.insert("member".into(), vec![7; MEMBER_LEN]);
    let bad = c.witness(&outsider).expect("witness");
    let report = c.check(&bad);
    assert!(!report.ok());
    println!("outsider refused: {}", report.failures[0].name);
    assert!(compiled.prove(&c, &bad).is_err());
}
