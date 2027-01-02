//! Fixed-depth Merkle paths over the two-to-one compression.

use crate::poseidon::hash;
use crate::unit::Poseidon2Unit;
use crate::val::{fadd, fmul, fsub};
use crate::wire::{Digest, Wire};
use solmath_stark_circuit::{Circuit, PublicInput};

/// Domain constants of a Merkle tree: leaves are `hash(leaf, data)` and
/// internal nodes `compress(node, left, right)`. Both nonzero and distinct.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct MerkleDomains {
    pub leaf: u32,
    pub node: u32,
}

impl Default for MerkleDomains {
    /// `leaf = 0x4d4c4541` ("MLEA"), `node = 0x4d4e4f44` ("MNOD").
    fn default() -> Self {
        MerkleDomains { leaf: 0x4d4c_4541, node: 0x4d4e_4f44 }
    }
}

/// A Merkle path: index bits (least significant first, bit `l` chooses the
/// side at level `l`) and one sibling digest per level.
#[derive(Clone)]
pub struct MerklePath {
    pub index_bits: Vec<Wire>,
    pub siblings: Vec<Digest>,
}

impl MerklePath {
    /// A path read from the inputs: bits from the vector input `{name}.bits`
    /// and siblings from `{name}.siblings` (ten elements per level).
    pub fn from_inputs(name: &str, depth: usize) -> MerklePath {
        MerklePath {
            index_bits: Wire::inputs(&format!("{name}.bits"), depth),
            siblings: (0..depth)
                .map(|l| std::array::from_fn(|j| Wire::input_at(&format!("{name}.siblings"), 10 * l + j)))
                .collect(),
        }
    }
}

/// The root of the tree whose leaf digest is `leaf` and whose path is
/// `path`, for a fixed `depth >= 1` (a circuit parameter).
///
/// Rows: `depth` consecutive blocks of the unit (level `l` is block
/// `b_0 + l`). Columns: none beyond the unit's. Each level's inputs are built
/// on its prelude row `p` (row 15 of the previous block): lanes 0 to 9 hold the
/// current digest `x` (carried from the previous level's output, or, at level
/// 0, the leaf: carried when the leaf is the output of the block just before,
/// otherwise linked or stored), lanes 10 to 19 the sibling `s` and lane 20 the
/// index bit `t` (both stored or linked). Constraints, each merged over the
/// levels:
///
/// * `"{name}: bit boolean"`: `t (t - 1) = 0` on `p`;
/// * `"{name}: left j"`: `in_j = x_j + t (s_j - x_j)` for `j < 10`;
/// * `"{name}: right j"`: `in_{10+j} = x_j + s_j - in_j`;
/// * input-row constants lanes 20 to 22 = 0, lane 23 = `node`;
/// * `"carry lane j"` for `j < 10` on local rows 11 to 14 of the level blocks
///   (and of the leaf's block when the leaf is carried).
///
/// Degree: 2 (3 with the row-set selector).
///
/// Soundness: by induction on `l`, the output of level `l` is the node at
/// height `l + 1` on the path. With `t` boolean, `(in_0..9, in_10..19)` is
/// `(x, s)` when `t = 0` and `(s, x)` when `t = 1`, since
/// `x + s - (x + t (s - x)) = s + t (x - s)`. The constants fix lanes 20 to 23,
/// so `POS2` makes the output `compress(node, left, right)`; the carry makes
/// the next level's `x` that output. The root is the last level's output
/// lanes 0 to 9. The depth is the number of blocks the circuit allocates,
/// so no witness can shorten or lengthen the path.
#[track_caller]
pub fn merkle_path(c: &mut Circuit, u: &Poseidon2Unit, name: &str, leaf: &Digest, path: &MerklePath, depth: usize, node_domain: u32) -> Digest {
    assert!(depth >= 1, "merkle_path: depth >= 1");
    assert_eq!(path.index_bits.len(), depth, "merkle_path: one index bit per level");
    assert_eq!(path.siblings.len(), depth, "merkle_path: one sibling per level");
    assert!(node_domain != 0);
    let first = u.blocks_used();
    // Level 0's current digest on the prelude row of block `first`.
    let leaf_is_prev_output = first > 0
        && leaf.iter().enumerate().all(|(j, w)| {
            w.cell_ref().is_some_and(|cell| cell.col.index() == u.col(j).index() && cell.row == 16 * (first - 1) + 11)
        });
    if leaf_is_prev_output {
        for j in 0..10 {
            u.carry(first - 1, j);
        }
    }
    let mut out: Option<usize> = None;
    for l in 0..depth {
        if let Some(prev) = out {
            for j in 0..10 {
                u.carry(prev, j);
            }
        }
        let b = u.alloc_block();
        assert_eq!(b, first + l, "merkle_path: level blocks must be consecutive");
        let p = u.prelude_row(b);
        if l == 0 && !leaf_is_prev_output {
            for (j, w) in leaf.iter().enumerate() {
                u.place(c, j, p, w);
            }
        }
        for (j, w) in path.siblings[l].iter().enumerate() {
            u.place(c, 10 + j, p, w);
        }
        u.place(c, 20, p, &path.index_bits[l]);
        let tcol = u.col(20);
        u.constrain_on(&format!("{name}: bit boolean"), || tcol.cur().is_bool(), p);
        for j in 0..10 {
            let (xc, sc, ic) = (u.col(j), u.col(10 + j), u.col(j));
            u.define_input(
                b,
                j,
                &format!("{name}: left {j}"),
                || ic.next().eq(xc.cur() + tcol.cur() * (sc.cur() - xc.cur())),
                move |get, p, _| {
                    let (x, s, t) = (get(j, p), get(10 + j, p), get(20, p));
                    fadd(x, fmul(t, fsub(s, x)))
                },
            );
            let rc = u.col(10 + j);
            u.define_input(
                b,
                10 + j,
                &format!("{name}: right {j}"),
                || rc.next().eq(xc.cur() + sc.cur() - ic.next()),
                move |get, p, _| {
                    let (x, s, t) = (get(j, p), get(10 + j, p), get(20, p));
                    let left = fadd(x, fmul(t, fsub(s, x)));
                    fsub(fadd(x, s), left)
                },
            );
        }
        for j in 20..23 {
            u.place(c, j, 16 * b, &Wire::constant(0));
        }
        u.place(c, 23, 16 * b, &Wire::constant(node_domain));
        out = Some(b);
    }
    let last = out.unwrap();
    std::array::from_fn(|j| u.out(last, j))
}

/// Membership: `hash(domains.leaf, leaf_data)` is a leaf of the depth-`depth`
/// tree whose root is the public input `root`.
///
/// Rows: the leaf hash's blocks and `depth` path blocks. Constraints: those of
/// [`hash`] and [`merkle_path`], and `"{name}: root j"`, the root cell `j` on
/// the last level's output row equals `root[j]` (ten constraints on one row).
///
/// Soundness: `hash` forces the leaf digest, `merkle_path` forces the root
/// of the path from it, and the root constraints equate it with the public
/// input. With distinct leaf and node domains an internal node is not a
/// leaf digest unless Poseidon2 has a collision between the two domains.
#[track_caller]
pub fn merkle_membership(
    c: &mut Circuit,
    u: &Poseidon2Unit,
    name: &str,
    root: &[PublicInput; 10],
    leaf_data: &[Wire],
    path: &MerklePath,
    depth: usize,
    domains: MerkleDomains,
) -> Digest {
    assert!(domains.leaf != domains.node && domains.leaf != 0 && domains.node != 0);
    let leaf = hash(c, u, domains.leaf, leaf_data);
    let r = merkle_path(c, u, name, &leaf, path, depth, domains.node);
    for j in 0..10 {
        let cell = r[j].cell_ref().unwrap();
        c.on_row(cell.row, cell.col.eq(root[j])).named(format!("{name}: root {j}"));
    }
    r
}

/// Native reference: the root from a leaf digest and a path, with
/// solmath-fields `compress`.
pub fn native_root(node_domain: u32, leaf: &[u32; 10], index: u64, siblings: &[[u32; 10]]) -> [u32; 10] {
    let mut x = *leaf;
    for (l, s) in siblings.iter().enumerate() {
        x = if (index >> l) & 1 == 0 {
            crate::poseidon::native_compress(node_domain, &x, s)
        } else {
            crate::poseidon::native_compress(node_domain, s, &x)
        };
    }
    x
}

/// A complete native tree of depth `depth` over `leaves` (padded with the
/// zero digest), for tests: returns the levels, level 0 being the leaves.
pub fn native_tree(node_domain: u32, leaves: &[[u32; 10]], depth: usize) -> Vec<Vec<[u32; 10]>> {
    let mut levels = vec![leaves.to_vec()];
    for _ in 0..depth {
        let cur = levels.last().unwrap();
        let mut next = Vec::new();
        let mut i = 0;
        while i < cur.len().max(1) {
            let l = cur.get(i).copied().unwrap_or([0; 10]);
            let r = cur.get(i + 1).copied().unwrap_or([0; 10]);
            next.push(crate::poseidon::native_compress(node_domain, &l, &r));
            i += 2;
        }
        levels.push(next);
    }
    levels
}
