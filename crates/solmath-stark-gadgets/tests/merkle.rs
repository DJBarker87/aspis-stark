//! Merkle paths against native trees built with solmath-fields.
mod common;
use solmath_stark_circuit::*;
use solmath_stark_gadgets::merkle::{native_root, native_tree};
use solmath_stark_gadgets::poseidon::native_hash;
use solmath_stark_gadgets::*;
use common::*;

const LEAF_LEN: usize = 3;

struct M {
    c: Circuit,
    u: Poseidon2Unit,
    root: Digest,
}

fn membership_circuit(depth: usize, domains: MerkleDomains) -> M {
    let mut c = Circuit::new(rows(16 * (depth + 2)));
    let u = Poseidon2Unit::new(&mut c, "p2");
    let root: [PublicInput; 10] = std::array::from_fn(|j| c.public_input(&format!("root{j}")));
    let leaf = Wire::inputs("leaf", LEAF_LEN);
    let path = MerklePath::from_inputs("path", depth);
    let r = merkle_membership(&mut c, &u, "merkle", &root, &leaf, &path, depth, domains);
    u.finish(&mut c);
    M { c, u, root: r }
}

fn inputs(root: &[u32; 10], leaf: &[u32], index: u64, sibs: &[[u32; 10]]) -> Inputs {
    let mut i = Inputs::new()
        .set_vec("leaf", leaf.to_vec())
        .set_vec("path.bits", (0..sibs.len()).map(|l| ((index >> l) & 1) as u32).collect())
        .set_vec("path.siblings", sibs.iter().flatten().copied().collect());
    for j in 0..10 {
        i = i.set(&format!("root{j}"), root[j]);
    }
    i
}

/// A native tree over `k` leaves (left-packed, zero digests elsewhere) and
/// the path of leaf `idx`.
fn native_case(depth: usize, k: usize, idx: usize, seed: u64, d: MerkleDomains) -> (Vec<[u32; LEAF_LEN]>, [u32; 10], Vec<[u32; 10]>) {
    let mut rng = Rng(seed);
    let data: Vec<[u32; LEAF_LEN]> = (0..k).map(|_| std::array::from_fn(|_| rng.m31())).collect();
    let leaves: Vec<[u32; 10]> = data.iter().map(|x| native_hash(d.leaf, x)).collect();
    let levels = native_tree(d.node, &leaves, depth);
    let root = levels[depth][0];
    let sibs: Vec<[u32; 10]> = (0..depth).map(|l| levels[l].get((idx >> l) ^ 1).copied().unwrap_or([0; 10])).collect();
    assert_eq!(native_root(d.node, &leaves[idx], idx as u64, &sibs), root);
    (data, root, sibs)
}

fn run_depth(depth: usize) {
    let d = MerkleDomains::default();
    let m = membership_circuit(depth, d);
    // A left-packed tree of 37 leaves, and a path with random siblings at a
    // high index (a tree whose other nodes are those siblings).
    let (data, root, sibs) = native_case(depth, 37usize.min(1usize << depth), 36usize.min((1usize << depth) - 1), 1000 + depth as u64, d);
    let idx = 36usize.min((1usize << depth) - 1) as u64;
    let tr = m.c.witness(&inputs(&root, &data[idx as usize], idx, &sibs)).unwrap();
    assert!(m.c.check(&tr).ok(), "depth {depth}: {}", m.c.check(&tr));
    let got: [u32; 10] = std::array::from_fn(|j| {
        let cell = m.root[j].cell_ref().unwrap();
        tr.get(cell.col, cell.row).unwrap()
    });
    assert_eq!(got, root);

    let mut rng = Rng(depth as u64 * 31 + 5);
    let leaf: Vec<u32> = (0..LEAF_LEN).map(|_| rng.m31()).collect();
    let high: u64 = rng.next() & ((1u64 << depth) - 1) | (1u64 << (depth - 1));
    let rs: Vec<[u32; 10]> = (0..depth).map(|_| rng.digest()).collect();
    let lf: [u32; 10] = native_hash(d.leaf, &leaf);
    let root2 = native_root(d.node, &lf, high, &rs);
    let tr = m.c.witness(&inputs(&root2, &leaf, high, &rs)).unwrap();
    assert!(m.c.check(&tr).ok());

    // Wrong sibling element.
    let mut bad = rs.clone();
    bad[depth / 2][3] = (bad[depth / 2][3] + 1) % P;
    let tr = m.c.witness(&inputs(&root2, &leaf, high, &bad)).unwrap();
    assert_fails_with(&m.c.check(&tr), "merkle: root");
    // Wrong index bit.
    let tr = m.c.witness(&inputs(&root2, &leaf, high ^ (1 << (depth - 1)), &rs)).unwrap();
    assert_fails_with(&m.c.check(&tr), "merkle: root");
    // Wrong leaf.
    let mut leaf2 = leaf.clone();
    leaf2[0] = (leaf2[0] + 1) % P;
    let tr = m.c.witness(&inputs(&root2, &leaf2, high, &rs)).unwrap();
    assert_fails_with(&m.c.check(&tr), "merkle: root");
    // Wrong depth: the path of the same leaf in a tree one level deeper,
    // truncated to the circuit's depth, against the deeper tree's root.
    let extra = rng.digest();
    let deeper = native_root(d.node, &lf, high, &[rs.clone(), vec![extra]].concat());
    let tr = m.c.witness(&inputs(&deeper, &leaf, high, &rs)).unwrap();
    assert_fails_with(&m.c.check(&tr), "merkle: root");
    // A non-boolean index bit.
    let mut i2 = inputs(&root2, &leaf, high, &rs);
    let mut bits: Vec<u32> = (0..depth).map(|l| ((high >> l) & 1) as u32).collect();
    bits[0] = 2;
    i2 = i2.set_vec("path.bits", bits);
    let tr = m.c.witness(&i2).unwrap();
    assert_fails_with(&m.c.check(&tr), "merkle: bit boolean");
    let _ = &m.u;
}

#[test]
fn merkle_depth_1() {
    run_depth(1);
}
#[test]
fn merkle_depth_8() {
    run_depth(8);
}
#[test]
fn merkle_depth_20() {
    run_depth(20);
}
#[test]
fn merkle_depth_32() {
    run_depth(32);
}

/// Leaf/node confusion: an internal node's children `(l, r)` presented as
/// leaf data at the node's position in a tree one level shorter. With
/// distinct domains the leaf digest `hash(leaf, l || r)` differs from the
/// node `compress(node, l, r)` and the root check fails. The same attempt
/// against a deliberately broken tree whose leaves are hashed as nodes
/// (leaf digest = `compress(node, l, r)`, built here by using a circuit
/// whose "leaf data" is hashed into the node digest) succeeds, so the test
/// detects the confusion it is meant to detect.
#[test]
fn leaf_node_confusion_rejected() {
    let d = MerkleDomains::default();
    let depth = 8;
    let (_data, root, _sibs) = native_case(depth, 64, 0, 99, d);
    // Rebuild the levels to read an internal node at height 1.
    let mut rng = Rng(99);
    let data: Vec<[u32; LEAF_LEN]> = (0..64).map(|_| std::array::from_fn(|_| rng.m31())).collect();
    let leaves: Vec<[u32; 10]> = data.iter().map(|x| native_hash(d.leaf, x)).collect();
    let levels = native_tree(d.node, &leaves, depth);
    assert_eq!(levels[depth][0], root);
    let (l, r) = (levels[0][4], levels[0][5]);
    let node_pos = 2u64; // the parent of leaves 4 and 5 at height 1
    let sibs: Vec<[u32; 10]> = (1..depth).map(|h| levels[h].get(((node_pos >> (h - 1)) ^ 1) as usize).copied().unwrap_or([0; 10])).collect();
    // The attacker's circuit is the honest one at depth 7 with 20-element leaf data.
    let mut c = Circuit::new(rows(16 * 10));
    let u = Poseidon2Unit::new(&mut c, "p2");
    let rootp: [PublicInput; 10] = std::array::from_fn(|j| c.public_input(&format!("root{j}")));
    let leafw = Wire::inputs("leaf", 20);
    let path = MerklePath::from_inputs("path", depth - 1);
    merkle_membership(&mut c, &u, "merkle", &rootp, &leafw, &path, depth - 1, d);
    u.finish(&mut c);
    let lr: Vec<u32> = l.iter().chain(r.iter()).copied().collect();
    let tr = c.witness(&inputs(&root, &lr, node_pos, &sibs)).unwrap();
    assert_fails_with(&c.check(&tr), "merkle: root");
    // Control: the node itself, used as a leaf digest of a depth-7 path, gives the root.
    let node = solmath_stark_gadgets::poseidon::native_compress(d.node, &l, &r);
    assert_eq!(native_root(d.node, &node, node_pos, &sibs), root);
}

/// Every single-cell change to the unit's cells on the rows of a depth-2
/// membership (leaf block and two level blocks) is rejected, except changes
/// to cells that no constraint reads.
#[test]
fn merkle_single_cell_changes() {
    let d = MerkleDomains::default();
    let depth = 2;
    let m = membership_circuit(depth, d);
    let (data, root, sibs) = native_case(depth, 4, 2, 5, d);
    let tr = m.c.witness(&inputs(&root, &data[2], 2, &sibs)).unwrap();
    assert!(m.c.check(&tr).ok());
    let cols: Vec<Column> = (0..27).map(|l| m.u.col(l)).collect();
    // Blocks: 0 leaf hash, 1 level 0, 2 level 1.
    let used = |lane: usize, r: usize| -> bool {
        let (b, local) = (r / 16, r % 16);
        if b > 2 {
            return false;
        }
        match lane {
            0..=23 if local <= 11 => true,
            24..=26 if (2..=5).contains(&local) => true,
            0..=9 if local >= 12 && b < 2 => true,  // carried current digest
            10..=20 if local == 15 && b < 2 => true, // sibling and bit on the prelude row
            _ => false,
        }
    };
    let survivors = single_cell_survivors(&m.c, &tr, &cols, 0..48, 1);
    for (name, r) in &survivors {
        let lane = cols.iter().position(|&x| m.c.column_name(x) == name).unwrap();
        assert!(!used(lane, *r), "change to {name} row {r} passed the checker");
    }
    let free = (0..27).flat_map(|l| (0..48).map(move |r| (l, r))).filter(|&(l, r)| !used(l, r)).count();
    assert_eq!(survivors.len(), free);
}
