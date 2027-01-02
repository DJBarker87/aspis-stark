//! Merged Merkle multiproofs over the C1/C2 pair and the folded tree (V2
//! `merged_merkle_f5`), generic in the depth, the query count and the leaf sizes.

use crate::config::Config;
use crate::error::Error;
use crate::heap::filled;
use crate::layout::{Layout, FOLDED_LEAF_BYTES};
use alloc::vec::Vec;
use crate::hash::Digest32;

pub const C1_TAG: u8 = 0x71;
pub const C2_TAG: u8 = 0xf1;
pub const FOLDED_TAG: u8 = 0x72;

#[repr(C, align(8))]
#[derive(Clone, Copy)]
pub struct PrefixedNode([u8; 40]);

impl PrefixedNode {
    #[inline(always)]
    const fn new_parent_prefixed() -> Self {
        let mut b = [0u8; 40];
        b[6] = 0x52;
        b[7] = 2;
        Self(b)
    }
    #[inline(always)]
    fn digest_mut(&mut self) -> &mut [u8; 32] {
        (&mut self.0[8..40]).try_into().unwrap()
    }
}

#[inline(always)]
fn batch_leaf_into<H: Digest32>(lay: &Layout, hash: H, tree: usize, q: &[u8], out: &mut [u8; 32]) {
    let c1 = lay.c1_leaf;
    let c2 = lay.c2_leaf;
    match tree {
        0 => {
            let tag: [u8; 2] = [0x10, C1_TAG];
            hash.digest_into(&[&tag, &q[..c1], &q[c1 + c2..c1 + c2 + 32]], out);
        }
        1 => {
            let tag: [u8; 2] = [0x10, C2_TAG];
            hash.digest_into(&[&tag, &q[c1..c1 + c2], &q[c1 + c2 + 32..c1 + c2 + 64]], out);
        }
        _ => {
            let off = c1 + c2 + 64;
            let tag: [u8; 2] = [0x10, FOLDED_TAG];
            hash.digest_into(&[&tag, &q[off..off + FOLDED_LEAF_BYTES + 32]], out);
        }
    }
}

#[inline(always)]
fn strict_order(ix: &[u32], n: usize) -> Result<(), Error> {
    let mut chk = 1usize;
    while chk < n {
        if ix[chk - 1] >= ix[chk] {
            break;
        }
        chk += 1;
    }
    if chk < n {
        Err(Error::Parse)
    } else {
        Ok(())
    }
}

#[inline(never)]
fn padding_check(nodes: &[u8], at: usize) -> Result<(), Error> {
    let mut rem = &nodes[at..];
    let mut bad = 0u64;
    while rem.len() >= 32 {
        let (b, next) = rem.split_at(32);
        rem = next;
        let w0 = u64::from_le_bytes([b[0], b[1], b[2], b[3], b[4], b[5], b[6], b[7]]);
        let w1 = u64::from_le_bytes([b[8], b[9], b[10], b[11], b[12], b[13], b[14], b[15]]);
        let w2 = u64::from_le_bytes([b[16], b[17], b[18], b[19], b[20], b[21], b[22], b[23]]);
        let w3 = u64::from_le_bytes([b[24], b[25], b[26], b[27], b[28], b[29], b[30], b[31]]);
        bad |= w0 | w1 | w2 | w3;
    }
    while rem.len() >= 8 {
        let (b, next) = rem.split_at(8);
        rem = next;
        bad |= u64::from_le_bytes([b[0], b[1], b[2], b[3], b[4], b[5], b[6], b[7]]);
    }
    if bad != 0 {
        return Err(Error::Parse);
    }
    Ok(())
}

#[inline(always)]
fn padding_pair_check(nodes0: &[u8], nodes1: &[u8], at: usize) -> Result<(), Error> {
    padding_check(nodes0, at)?;
    padding_check(nodes1, at)
}

#[inline(never)]
fn parent_level<H: Digest32>(
    hash: H,
    ix: &mut [u32],
    n: usize,
    mut at: usize,
    sib_buf: &mut PrefixedNode,
    src: &[PrefixedNode],
    dst: &mut [PrefixedNode],
    nodes: &[u8],
) -> Option<(usize, usize)> {
    let ix = &mut ix[..n];
    let src = &src[..n];
    let dst = &mut dst[..n];
    let nodes_len = nodes.len();
    let mut i = 0usize;
    let mut w = 0usize;
    while i < n {
        let cur = ix[i];
        let parent = cur >> 1u32;
        let out = dst[w].digest_mut();
        if i + 1 < n && (ix[i + 1] >> 1u32) == parent {
            hash.digest_into(&[&src[i].0[6..40], &src[i + 1].0[8..40]], out);
            ix[w] = parent;
            w += 1;
            i += 2;
        } else {
            let next_at = at + 32;
            if next_at > nodes_len {
                break;
            }
            let sib = &nodes[at..next_at];
            if (cur & 1) == 0 {
                hash.digest_into(&[&src[i].0[6..40], sib], out);
            } else {
                sib_buf.0[8..40].copy_from_slice(sib);
                hash.digest_into(&[&sib_buf.0[6..40], &src[i].0[8..40]], out);
            }
            at = next_at;
            ix[w] = parent;
            w += 1;
            i += 1;
        }
    }
    if i == n {
        Some((w, at))
    } else {
        None
    }
}

#[inline(never)]
fn parent_pair_level<H: Digest32>(
    hash: H,
    ix: &mut [u32],
    n: usize,
    mut at: usize,
    sib_buf: &mut PrefixedNode,
    src0: &[PrefixedNode],
    dst0: &mut [PrefixedNode],
    nodes0: &[u8],
    src1: &[PrefixedNode],
    dst1: &mut [PrefixedNode],
    nodes1: &[u8],
) -> Option<(usize, usize)> {
    let ix = &mut ix[..n];
    let src0 = &src0[..n];
    let dst0 = &mut dst0[..n];
    let src1 = &src1[..n];
    let dst1 = &mut dst1[..n];
    let nodes_len = nodes0.len().min(nodes1.len());
    let nodes0 = &nodes0[..nodes_len];
    let nodes1 = &nodes1[..nodes_len];
    let mut i = 0usize;
    let mut w = 0usize;
    while i < n {
        let cur = ix[i];
        let parent = cur >> 1u32;
        if i + 1 < n && (ix[i + 1] >> 1u32) == parent {
            hash.digest_into(&[&src0[i].0[6..40], &src0[i + 1].0[8..40]], dst0[w].digest_mut());
            hash.digest_into(&[&src1[i].0[6..40], &src1[i + 1].0[8..40]], dst1[w].digest_mut());
            ix[w] = parent;
            w += 1;
            i += 2;
        } else {
            let next_at = at + 32;
            if next_at > nodes_len {
                break;
            }
            let sib0 = &nodes0[at..next_at];
            let sib1 = &nodes1[at..next_at];
            if (cur & 1) == 0 {
                hash.digest_into(&[&src0[i].0[6..40], sib0], dst0[w].digest_mut());
                hash.digest_into(&[&src1[i].0[6..40], sib1], dst1[w].digest_mut());
            } else {
                sib_buf.0[8..40].copy_from_slice(sib0);
                hash.digest_into(&[&sib_buf.0[6..40], &src0[i].0[8..40]], dst0[w].digest_mut());
                sib_buf.0[8..40].copy_from_slice(sib1);
                hash.digest_into(&[&sib_buf.0[6..40], &src1[i].0[8..40]], dst1[w].digest_mut());
            }
            at = next_at;
            ix[w] = parent;
            w += 1;
            i += 1;
        }
    }
    if i == n {
        Some((w, at))
    } else {
        None
    }
}

#[inline(never)]
fn verify_parents_prefixed<H: Digest32>(
    hash: H,
    levels: usize,
    root: &[u8; 32],
    ix: &mut [u32],
    buf_a: &mut [PrefixedNode],
    mut n: usize,
    nodes: &[u8],
) -> Result<(), Error> {
    if n == 0 || n > ix.len() || ix[n - 1] >= (1u32 << (levels as u32)) {
        return Err(Error::Parse);
    }
    strict_order(ix, n)?;
    let mut buf_b = filled(buf_a.len(), PrefixedNode::new_parent_prefixed())?;
    let mut sib_buf = PrefixedNode::new_parent_prefixed();
    let mut at = 0usize;
    let mut level = 0usize;
    while level < levels {
        let step = if level & 1 == 0 {
            parent_level(hash, ix, n, at, &mut sib_buf, buf_a, &mut buf_b, nodes)
        } else {
            parent_level(hash, ix, n, at, &mut sib_buf, &buf_b, buf_a, nodes)
        };
        match step {
            Some((w, end)) => {
                n = w;
                at = end;
            }
            None => break,
        }
        level += 1;
    }
    if level != levels {
        return Err(Error::Parse);
    }
    let got = if levels & 1 == 1 { &buf_b[0].0[8..40] } else { &buf_a[0].0[8..40] };
    if n != 1 || ix[0] != 0 || got != root {
        return Err(Error::Merkle);
    }
    padding_check(nodes, at)
}

#[inline(never)]
fn verify_parents_pair_prefixed<H: Digest32>(
    hash: H,
    levels: usize,
    root0: &[u8; 32],
    root1: &[u8; 32],
    ix: &mut [u32],
    buf_a0: &mut [PrefixedNode],
    buf_a1: &mut [PrefixedNode],
    mut n: usize,
    nodes0: &[u8],
    nodes1: &[u8],
) -> Result<(), Error> {
    if n == 0 || n > ix.len() || ix[n - 1] >= (1u32 << (levels as u32)) || nodes0.len() != nodes1.len() {
        return Err(Error::Parse);
    }
    strict_order(ix, n)?;
    let mut buf_b0 = filled(buf_a0.len(), PrefixedNode::new_parent_prefixed())?;
    let mut buf_b1 = filled(buf_a1.len(), PrefixedNode::new_parent_prefixed())?;
    let mut sib_buf = PrefixedNode::new_parent_prefixed();
    let mut at = 0usize;
    let mut level = 0usize;
    while level < levels {
        let step = if level & 1 == 0 {
            parent_pair_level(hash, ix, n, at, &mut sib_buf, buf_a0, &mut buf_b0, nodes0, buf_a1, &mut buf_b1, nodes1)
        } else {
            parent_pair_level(hash, ix, n, at, &mut sib_buf, &buf_b0, buf_a0, nodes0, &buf_b1, buf_a1, nodes1)
        };
        match step {
            Some((w, end)) => {
                n = w;
                at = end;
            }
            None => break,
        }
        level += 1;
    }
    if level != levels {
        return Err(Error::Parse);
    }
    let (got0, got1) = if levels & 1 == 0 {
        (&buf_a0[0].0[8..40], &buf_a1[0].0[8..40])
    } else {
        (&buf_b0[0].0[8..40], &buf_b1[0].0[8..40])
    };
    if n != 1 || ix[0] != 0 || got0 != root0 || got1 != root1 {
        return Err(Error::Merkle);
    }
    padding_pair_check(nodes0, nodes1, at)
}

#[inline(always)]
fn insert_key(keys: &mut [u64], i: usize, gap: usize) {
    let mut j = i;
    while j >= gap && keys[j - gap] > keys[j] {
        keys.swap(j - gap, j);
        j -= gap;
    }
}

/// Keys `(query << 8) | i`, sorted (Shell sort, gaps 9, 4, 1).
fn merged_keys(queries: &[u32]) -> Result<Vec<u64>, Error> {
    let nq = queries.len();
    let mut keys = filled(nq, 0u64)?;
    let mut i = 0;
    while i < nq {
        keys[i] = (u64::from(queries[i]) << 8u32) | i as u64;
        i += 1;
    }
    let gaps = [9usize, 4, 1];
    let mut pass = 0;
    while pass < 3 {
        let gap = gaps[pass];
        let mut i = gap;
        while i < nq {
            insert_key(&mut keys, i, gap);
            i += 1;
        }
        pass += 1;
    }
    Ok(keys)
}

#[inline(always)]
fn dedup_tree_leaves<H: Digest32>(
    lay: &Layout,
    proof: &[u8],
    keys: &[u64],
    tree: usize,
    hash: H,
    idx: &mut [u32],
    buf_a: &mut [PrefixedNode],
) -> Result<usize, Error> {
    let nq = keys.len();
    let mut dup = [0u8; 32];
    let mut d = 0usize;
    let mut ok = true;
    let mut t = 0usize;
    while t < nq && ok {
        let key = keys[t];
        t += 1;
        let index = (key >> 8u32) as u32;
        let qi = (key & 0xff) as usize;
        let start = lay.off_openings + qi * lay.opening;
        let q = &proof[start..start + lay.opening];
        if d > 0 && idx[d - 1] == index {
            batch_leaf_into(lay, hash, tree, q, &mut dup);
            if &buf_a[d - 1].0[8..40] != &dup {
                ok = false;
            }
        } else {
            batch_leaf_into(lay, hash, tree, q, buf_a[d].digest_mut());
            idx[d] = index;
            d += 1;
        }
    }
    if ok {
        Ok(d)
    } else {
        Err(Error::Merkle)
    }
}

#[inline(never)]
fn merged_tree<H: Digest32>(
    levels: usize,
    lay: &Layout,
    proof: &[u8],
    keys: &[u64],
    root: &[u8; 32],
    tree: usize,
    hash: H,
) -> Result<(), Error> {
    let nq = keys.len();
    let mut idx = filled(nq, 0u32)?;
    let mut buf_a = filled(nq, PrefixedNode::new_parent_prefixed())?;
    let d = dedup_tree_leaves(lay, proof, keys, tree, hash, &mut idx, &mut buf_a)?;
    let nodes = &proof[lay.slot_off[tree]..lay.slot_off[tree + 1]];
    verify_parents_prefixed(hash, levels, root, &mut idx, &mut buf_a, d, nodes)
}

#[inline(always)]
fn dedup_tree_pair_leaves<H: Digest32>(
    lay: &Layout,
    proof: &[u8],
    keys: &[u64],
    hash: H,
    idx: &mut [u32],
    buf_a0: &mut [PrefixedNode],
    buf_a1: &mut [PrefixedNode],
) -> Result<usize, Error> {
    let nq = keys.len();
    let mut dup = [0u8; 32];
    let mut d = 0usize;
    let mut ok = true;
    let mut t = 0usize;
    while t < nq && ok {
        let key = keys[t];
        t += 1;
        let index = (key >> 8u32) as u32;
        let qi = (key & 0xff) as usize;
        let start = lay.off_openings + qi * lay.opening;
        let q = &proof[start..start + lay.opening];
        if d > 0 && idx[d - 1] == index {
            batch_leaf_into(lay, hash, 0, q, &mut dup);
            if &buf_a0[d - 1].0[8..40] != &dup {
                ok = false;
            } else {
                batch_leaf_into(lay, hash, 1, q, &mut dup);
                if &buf_a1[d - 1].0[8..40] != &dup {
                    ok = false;
                }
            }
        } else {
            batch_leaf_into(lay, hash, 0, q, buf_a0[d].digest_mut());
            batch_leaf_into(lay, hash, 1, q, buf_a1[d].digest_mut());
            idx[d] = index;
            d += 1;
        }
    }
    if ok {
        Ok(d)
    } else {
        Err(Error::Merkle)
    }
}

#[inline(never)]
fn merged_tree_pair<H: Digest32>(
    levels: usize,
    lay: &Layout,
    proof: &[u8],
    keys: &[u64],
    root0: &[u8; 32],
    root1: &[u8; 32],
    hash: H,
) -> Result<(), Error> {
    let nq = keys.len();
    let mut idx = filled(nq, 0u32)?;
    let mut buf_a0 = filled(nq, PrefixedNode::new_parent_prefixed())?;
    let mut buf_a1 = filled(nq, PrefixedNode::new_parent_prefixed())?;
    let d = dedup_tree_pair_leaves(lay, proof, keys, hash, &mut idx, &mut buf_a0, &mut buf_a1)?;
    let nodes0 = &proof[lay.slot_off[0]..lay.slot_off[1]];
    let nodes1 = &proof[lay.slot_off[1]..lay.slot_off[2]];
    verify_parents_pair_prefixed(hash, levels, root0, root1, &mut idx, &mut buf_a0, &mut buf_a1, d, nodes0, nodes1)
}

/// Per-tree Merkle verification error returned by [`walk_tree`] (diagnostics only,
/// off the on-chain hot path).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum WalkError {
    /// Two queries at the same position opened different leaves: `(first_query, second_query)`.
    Duplicate { first_query: usize, second_query: usize },
    /// A query position exceeded the tree's leaf count or the query list was empty.
    IndexOutOfRange,
    /// The slot ran out of sibling nodes at `level` while requiring `needed` nodes.
    Exhausted { level: usize, needed: usize },
    /// The recomputed root differed from the committed root.
    Root { got: [u8; 32] },
    /// A non-zero byte appeared in the unused trailing part of the slot, at proof offset `offset`.
    Padding { offset: usize },
    /// Fallible allocation failed.
    Allocation,
}

/// Walks a single Merkle tree (`tree` = 0 for C1, 1 for C2, 2 for folded) using the
/// core's exact leaf tags, key order and parent hashing, returning the recomputed root
/// or a structured [`WalkError`]. Off the on-chain `verify` path.
pub fn walk_tree<H: Digest32>(
    cfg: &Config,
    lay: &Layout,
    proof: &[u8],
    queries: &[u32],
    root: &[u8; 32],
    tree: usize,
    hash: H,
) -> Result<[u8; 32], WalkError> {
    let mut keys = merged_keys(queries).map_err(|_| WalkError::Allocation)?;
    if tree == 2 {
        let mut i = 0;
        while i < keys.len() {
            let k = keys[i];
            keys[i] = ((k >> 10u32) << 8u32) | (k & 255);
            i += 1;
        }
        // Re-sort because shifting by 2 preserves order when queries were sorted.
    }
    let nq = keys.len();
    let mut idx = filled(nq, 0u32).map_err(|_| WalkError::Allocation)?;
    let mut first_q = filled(nq, 0usize).map_err(|_| WalkError::Allocation)?;
    let mut buf_a = filled(nq, PrefixedNode::new_parent_prefixed()).map_err(|_| WalkError::Allocation)?;
    let mut dup = [0u8; 32];
    let mut d = 0usize;
    let mut t = 0usize;
    while t < nq {
        let key = keys[t];
        t += 1;
        let index = (key >> 8u32) as u32;
        let qi = (key & 0xff) as usize;
        let start = lay.off_openings + qi * lay.opening;
        let q = &proof[start..start + lay.opening];
        if d > 0 && idx[d - 1] == index {
            batch_leaf_into(lay, hash, tree, q, &mut dup);
            if &buf_a[d - 1].0[8..40] != &dup {
                return Err(WalkError::Duplicate { first_query: first_q[d - 1], second_query: qi });
            }
            continue;
        }
        batch_leaf_into(lay, hash, tree, q, buf_a[d].digest_mut());
        idx[d] = index;
        first_q[d] = qi;
        d += 1;
    }
    let levels = cfg.tree_levels();
    if d == 0 || d > idx.len() || idx[d - 1] >= (1u32 << (levels as u32)) {
        return Err(WalkError::IndexOutOfRange);
    }
    let nodes = &proof[lay.slot_off[tree]..lay.slot_off[tree + 1]];
    let mut buf_b = filled(buf_a.len(), PrefixedNode::new_parent_prefixed()).map_err(|_| WalkError::Allocation)?;
    let mut sib_buf = PrefixedNode::new_parent_prefixed();
    let mut n = d;
    let mut at = 0usize;
    let mut level = 0usize;
    while level < levels {
        let step = if level & 1 == 0 {
            parent_level(hash, &mut idx, n, at, &mut sib_buf, &buf_a, &mut buf_b, nodes)
        } else {
            parent_level(hash, &mut idx, n, at, &mut sib_buf, &buf_b, &mut buf_a, nodes)
        };
        match step {
            Some((w, end)) => {
                n = w;
                at = end;
            }
            None => {
                return Err(WalkError::Exhausted { level, needed: nodes.len() / 32 + 1 });
            }
        }
        level += 1;
    }
    let got_slice = if levels & 1 == 1 { &buf_b[0].0[8..40] } else { &buf_a[0].0[8..40] };
    let mut got = [0u8; 32];
    got.copy_from_slice(got_slice);
    if n != 1 || idx[0] != 0 || &got != root {
        return Err(WalkError::Root { got });
    }
    let mut p = at;
    while p < nodes.len() {
        if nodes[p] != 0 {
            return Err(WalkError::Padding { offset: lay.slot_off[tree] + p });
        }
        p += 1;
    }
    Ok(got)
}

/// Authenticates every opened leaf: C1 and C2 together, then the folded tree (borrow-free).
#[inline(never)]
pub fn merged_merkle_levels<H: Digest32>(
    levels: usize,
    lay: &Layout,
    proof: &[u8],
    queries: &[u32],
    roots: &[[u8; 32]; 2],
    folded_root: &[u8; 32],
    hash: H,
) -> Result<(), Error> {
    let mut keys = merged_keys(queries)?;
    merged_tree_pair(levels, lay, proof, &keys, &roots[0], &roots[1], hash)?;
    let mut i = 0;
    while i < keys.len() {
        let k = keys[i];
        keys[i] = ((k >> 10u32) << 8u32) | (k & 255);
        i += 1;
    }
    merged_tree(levels, lay, proof, &keys, folded_root, 2, hash)
}

/// Authenticates every opened leaf: C1 and C2 together, then the folded tree.
#[inline(never)]
pub fn merged_merkle<H: Digest32>(
    cfg: &Config,
    lay: &Layout,
    proof: &[u8],
    queries: &[u32],
    roots: &[[u8; 32]; 2],
    folded_root: &[u8; 32],
    hash: H,
) -> Result<(), Error> {
    merged_merkle_levels(cfg.tree_levels(), lay, proof, queries, roots, folded_root, hash)
}
