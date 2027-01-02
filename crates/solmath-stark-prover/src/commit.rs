//! Circle-code commitments: salted leaves, binary SHA-256 Merkle trees and multiproofs,
//! in the byte conventions of `solmath_stark::merkle`.

use crate::poly::{par_ranges, phi_inverse, Domain};
use solmath_stark::Digest32;

pub const C1_TAG: u8 = 0x71;
pub const C2_TAG: u8 = 0xf1;
pub const FOLDED_TAG: u8 = 0x72;
pub const FOLDED_LEAF_BYTES: usize = 160;

/// `salt(u) = H(seed || u32le(u))`.
#[inline(always)]
pub fn salt_at<H: Digest32>(hash: H, seed: &[u8; 32], u: usize) -> [u8; 32] {
    hash.digest(&[seed, &(u as u32).to_le_bytes()])
}

#[inline(always)]
pub fn leaf_hash<H: Digest32>(hash: H, tag: u8, leaf: &[u8], salt: &[u8; 32]) -> [u8; 32] {
    hash.digest(&[&[0x10, tag], leaf, salt])
}

#[inline(always)]
pub fn parent_hash<H: Digest32>(hash: H, l: &[u8; 32], r: &[u8; 32]) -> [u8; 32] {
    hash.digest(&[&[0x52, 0x02], l, r])
}

pub fn hash_parent_range<H: Digest32>(
    hash: H,
    prev: &[[u8; 32]],
    lo: usize,
    hi: usize,
) -> Vec<[u8; 32]> {
    let cap = if hi > lo { hi - lo } else { 0 };
    let mut out = Vec::with_capacity(cap);
    let mut i = lo;
    while i < hi {
        out.push(parent_hash(hash, &prev[2 * i], &prev[2 * i + 1]));
        i += 1;
    }
    out
}

fn append_hashes(dst: &mut Vec<[u8; 32]>, src: &[[u8; 32]]) {
    let mut i = 0usize;
    while i < src.len() {
        dst.push(src[i]);
        i += 1;
    }
}

fn flatten_hashes(parts: &[Vec<[u8; 32]>]) -> Vec<[u8; 32]> {
    let mut total = 0usize;
    let mut p = 0usize;
    while p < parts.len() {
        total += parts[p].len();
        p += 1;
    }
    let mut out = Vec::with_capacity(total);
    let mut q = 0usize;
    while q < parts.len() {
        append_hashes(&mut out, &parts[q]);
        q += 1;
    }
    out
}

fn extend_flattened_hashes(dst: &mut Vec<[u8; 32]>, parts: &[Vec<[u8; 32]>]) {
    let mut q = 0usize;
    while q < parts.len() {
        append_hashes(dst, &parts[q]);
        q += 1;
    }
}

fn multiproof_level(nodes: &[[u8; 32]], ix: &[u32], out: &mut Vec<u8>) -> Vec<u32> {
    let mut next = Vec::with_capacity(ix.len());
    let mut i = 0usize;
    while i < ix.len() {
        let cur = ix[i];
        if i + 1 < ix.len() && (ix[i + 1] >> 1) == (cur >> 1) {
            i += 2;
        } else {
            out.extend_from_slice(&nodes[(cur ^ 1) as usize]);
            i += 1;
        }
        next.push(cur >> 1);
    }
    next
}

/// A complete binary Merkle tree (all levels kept for the multiproofs).
pub struct Tree {
    pub levels: Vec<Vec<[u8; 32]>>,
}

impl Tree {
    pub fn from_leaves<H: Digest32 + Sync>(hash: H, leaves: Vec<[u8; 32]>) -> Tree {
        let mut levels = vec![leaves];
        while levels[levels.len() - 1].len() > 1 {
            let next_level = {
                let prev = &levels[levels.len() - 1];
                let half = prev.len() / 2;
                let parts = par_ranges(half, |lo, hi| hash_parent_range(hash, prev, lo, hi));
                flatten_hashes(&parts)
            };
            levels.push(next_level);
        }
        Tree { levels }
    }

    pub fn root(&self) -> [u8; 32] {
        self.levels[self.levels.len() - 1][0]
    }

    pub fn depth(&self) -> usize {
        self.levels.len() - 1
    }

    /// Sibling nodes for the sorted distinct leaf indices, in the verifier's consumption order.
    pub fn multiproof(&self, indices: &[u32]) -> Vec<u8> {
        let mut ix: Vec<u32> = indices.to_vec();
        let mut out = Vec::new();
        let depth = self.depth();
        let mut level = 0usize;
        while level < depth {
            ix = multiproof_level(&self.levels[level], &ix, &mut out);
            level += 1;
        }
        out
    }
}

fn split_channel_lane(c: &[u32]) -> [Vec<u32>; 4] {
    let q = c.len() / 4;
    let mut c0 = Vec::with_capacity(q);
    let mut c1 = Vec::with_capacity(q);
    let mut c2 = Vec::with_capacity(q);
    let mut c3 = Vec::with_capacity(q);
    let mut j = 0usize;
    while j < q {
        c0.push(c[4 * j]);
        c1.push(c[4 * j + 1]);
        c2.push(c[4 * j + 2]);
        c3.push(c[4 * j + 3]);
        j += 1;
    }
    [c0, c1, c2, c3]
}

/// Coefficient lanes of one tree, split into the four fold channels
/// (`ch[lane][c][j] = coeff[lane][4j + c]`).
pub struct ChannelLanes {
    pub ch: Vec<[Vec<u32>; 4]>,
}

impl ChannelLanes {
    pub fn new(lanes: &[Vec<u32>]) -> ChannelLanes {
        let mut ch = Vec::with_capacity(lanes.len());
        let mut i = 0usize;
        while i < lanes.len() {
            ch.push(split_channel_lane(&lanes[i]));
            i += 1;
        }
        ChannelLanes { ch }
    }
}

fn dot_channel_u32(lane: &[u32], basis: &[u32]) -> u32 {
    let mut acc = 0u64;
    let mut j = 0usize;
    while j < basis.len() {
        acc = (acc + lane[j] as u64 * basis[j] as u64) % crate::poly::P;
        j += 1;
    }
    acc as u32
}

fn write_u32_le(dst: &mut [u8], off: usize, v: u32) {
    let bytes = v.to_le_bytes();
    dst[off] = bytes[0];
    dst[off + 1] = bytes[1];
    dst[off + 2] = bytes[2];
    dst[off + 3] = bytes[3];
}

/// Leaf bytes of fibre `u`: four points, each the lanes' values (`u32le`).
pub fn fibre_leaf(dom: &Domain, lanes: &ChannelLanes, u: usize) -> Vec<u8> {
    let basis = dom.basis_at(u);
    let nl = lanes.ch.len();
    let mut out = vec![0u8; 16 * nl];
    let mut li = 0usize;
    while li < nl {
        let l = &lanes.ch[li];
        let h = [
            dot_channel_u32(&l[0], &basis),
            dot_channel_u32(&l[1], &basis),
            dot_channel_u32(&l[2], &basis),
            dot_channel_u32(&l[3], &basis),
        ];
        let v = phi_inverse(dom.x[u], dom.y[u], h);
        write_u32_le(&mut out, 4 * li, v[0]);
        write_u32_le(&mut out, 4 * nl + 4 * li, v[1]);
        write_u32_le(&mut out, 8 * nl + 4 * li, v[2]);
        write_u32_le(&mut out, 12 * nl + 4 * li, v[3]);
        li += 1;
    }
    out
}

fn scatter_fibre_lane(
    dom: &Domain,
    blk: usize,
    k: usize,
    size: usize,
    nl: usize,
    leaf_bytes: usize,
    li: usize,
    ch0: &[u32],
    ch1: &[u32],
    ch2: &[u32],
    ch3: &[u32],
    leaves: &mut [u8],
) {
    let mut i = 0usize;
    while i < size {
        let u = (blk << k) + i;
        let v = phi_inverse(dom.x[u], dom.y[u], [ch0[i], ch1[i], ch2[i], ch3[i]]);
        let base = i * leaf_bytes + 4 * li;
        write_u32_le(leaves, base, v[0]);
        write_u32_le(leaves, base + 4 * nl, v[1]);
        write_u32_le(leaves, base + 8 * nl, v[2]);
        write_u32_le(leaves, base + 12 * nl, v[3]);
        i += 1;
    }
}

fn eval_fibre_block(
    dom: &Domain,
    lanes: &ChannelLanes,
    blk: usize,
    k: usize,
    size: usize,
    nl: usize,
    leaf_bytes: usize,
    buf: &mut Vec<u32>,
    tmp: &mut Vec<u32>,
    ch0: &mut Vec<u32>,
    ch1: &mut Vec<u32>,
    ch2: &mut Vec<u32>,
    ch3: &mut Vec<u32>,
    leaves: &mut [u8],
) {
    let mut li = 0usize;
    while li < nl {
        let l = &lanes.ch[li];
        dom.eval_block(&l[0], blk, buf, tmp);
        ch0.copy_from_slice(buf);
        dom.eval_block(&l[1], blk, buf, tmp);
        ch1.copy_from_slice(buf);
        dom.eval_block(&l[2], blk, buf, tmp);
        ch2.copy_from_slice(buf);
        dom.eval_block(&l[3], blk, buf, tmp);
        ch3.copy_from_slice(buf);
        scatter_fibre_lane(dom, blk, k, size, nl, leaf_bytes, li, ch0, ch1, ch2, ch3, leaves);
        li += 1;
    }
}

fn hash_fibre_block_leaves<H: Digest32>(
    hash: H,
    tag: u8,
    seed: &[u8; 32],
    blk: usize,
    k: usize,
    size: usize,
    leaf_bytes: usize,
    leaves: &[u8],
    out: &mut Vec<[u8; 32]>,
) {
    let mut i = 0usize;
    while i < size {
        let u = (blk << k) + i;
        let salt = salt_at(hash, seed, u);
        out.push(leaf_hash(
            hash,
            tag,
            &leaves[i * leaf_bytes..(i + 1) * leaf_bytes],
            &salt,
        ));
        i += 1;
    }
}

pub fn commit_fibres_range<H: Digest32>(
    hash: H,
    dom: &Domain,
    lanes: &ChannelLanes,
    tag: u8,
    seed: &[u8; 32],
    lo: usize,
    hi: usize,
) -> Vec<[u8; 32]> {
    let k = dom.k;
    let nl = lanes.ch.len();
    let leaf_bytes = 16 * nl;
    let size = 1usize << k;
    let cap = if hi > lo { (hi - lo) * size } else { 0 };
    let mut out = Vec::with_capacity(cap);
    let mut buf = Vec::with_capacity(size);
    let mut tmp = Vec::with_capacity(size);
    let mut leaves = vec![0u8; size * leaf_bytes];
    let mut ch0 = vec![0u32; size];
    let mut ch1 = vec![0u32; size];
    let mut ch2 = vec![0u32; size];
    let mut ch3 = vec![0u32; size];
    let mut blk = lo;
    while blk < hi {
        eval_fibre_block(
            dom,
            lanes,
            blk,
            k,
            size,
            nl,
            leaf_bytes,
            &mut buf,
            &mut tmp,
            &mut ch0,
            &mut ch1,
            &mut ch2,
            &mut ch3,
            &mut leaves,
        );
        hash_fibre_block_leaves(hash, tag, seed, blk, k, size, leaf_bytes, &leaves, &mut out);
        blk += 1;
    }
    out
}

/// Salted leaf hashes of every fibre of the C1 or C2 codeword.
pub fn commit_fibres<H: Digest32 + Sync>(
    hash: H,
    dom: &Domain,
    lanes: &ChannelLanes,
    tag: u8,
    seed: &[u8; 32],
) -> Tree {
    let blocks = dom.fibres() >> dom.k;
    let parts = par_ranges(blocks, |lo, hi| {
        commit_fibres_range(hash, dom, lanes, tag, seed, lo, hi)
    });
    Tree::from_leaves(hash, flatten_hashes(&parts))
}

/// Folded codeword value (ten M31 lanes of a G) at fibre `u`.
pub fn folded_value(dom: &Domain, lanes: &[Vec<u32>], u: usize) -> [u32; 10] {
    let basis = dom.basis_at(u);
    let mut out = [0u32; 10];
    let mut li = 0usize;
    while li < lanes.len() {
        out[li] = dot_channel_u32(&lanes[li], &basis);
        li += 1;
    }
    out
}

fn write_folded_slot(out: &mut [u8; FOLDED_LEAF_BYTES], s: usize, v: &[u32; 10]) {
    let mut li = 0usize;
    while li < 10 {
        write_u32_le(out, 40 * s + 4 * li, v[li]);
        li += 1;
    }
}

pub fn folded_leaf(dom: &Domain, lanes: &[Vec<u32>], f: usize) -> [u8; FOLDED_LEAF_BYTES] {
    let mut out = [0u8; FOLDED_LEAF_BYTES];
    let mut s = 0usize;
    while s < 4 {
        let v = folded_value(dom, lanes, 4 * f + s);
        write_folded_slot(&mut out, s, &v);
        s += 1;
    }
    out
}

fn scatter_folded_lane(vals: &mut [[u32; 10]], buf: &[u32], li: usize) {
    let mut i = 0usize;
    while i < vals.len() {
        vals[i][li] = buf[i];
        i += 1;
    }
}

fn eval_folded_block(
    dom: &Domain,
    lanes: &[Vec<u32>],
    blk: usize,
    buf: &mut Vec<u32>,
    tmp: &mut Vec<u32>,
    vals: &mut [[u32; 10]],
) {
    let mut li = 0usize;
    while li < lanes.len() {
        dom.eval_block(&lanes[li], blk, buf, tmp);
        scatter_folded_lane(vals, buf, li);
        li += 1;
    }
}

fn hash_folded_block_leaves<H: Digest32>(
    hash: H,
    seed: &[u8; 32],
    blk: usize,
    per: usize,
    vals: &[[u32; 10]],
    out: &mut Vec<[u8; 32]>,
) {
    let mut fl = 0usize;
    while fl < per {
        let f = blk * per + fl;
        let mut leaf = [0u8; FOLDED_LEAF_BYTES];
        write_folded_slot(&mut leaf, 0, &vals[4 * fl]);
        write_folded_slot(&mut leaf, 1, &vals[4 * fl + 1]);
        write_folded_slot(&mut leaf, 2, &vals[4 * fl + 2]);
        write_folded_slot(&mut leaf, 3, &vals[4 * fl + 3]);
        let salt = salt_at(hash, seed, f);
        out.push(leaf_hash(hash, FOLDED_TAG, &leaf, &salt));
        fl += 1;
    }
}

pub fn commit_folded_range<H: Digest32>(
    hash: H,
    dom: &Domain,
    lanes: &[Vec<u32>],
    seed: &[u8; 32],
    lo: usize,
    hi: usize,
) -> Vec<[u8; 32]> {
    let size = 1usize << dom.k;
    let per = size / 4;
    let cap = if hi > lo { (hi - lo) * per } else { 0 };
    let mut out = Vec::with_capacity(cap);
    let mut buf = Vec::with_capacity(size);
    let mut tmp = Vec::with_capacity(size);
    let mut vals = vec![[0u32; 10]; size];
    let mut blk = lo;
    while blk < hi {
        eval_folded_block(dom, lanes, blk, &mut buf, &mut tmp, &mut vals);
        hash_folded_block_leaves(hash, seed, blk, per, &vals, &mut out);
        blk += 1;
    }
    out
}

pub fn commit_folded_zero_range<H: Digest32>(
    hash: H,
    active: usize,
    seed: &[u8; 32],
    lo: usize,
    hi: usize,
) -> Vec<[u8; 32]> {
    let zero = [0u8; FOLDED_LEAF_BYTES];
    let cap = if hi > lo { hi - lo } else { 0 };
    let mut out = Vec::with_capacity(cap);
    let mut i = lo;
    while i < hi {
        let salt = salt_at(hash, seed, active + i);
        out.push(leaf_hash(hash, FOLDED_TAG, &zero, &salt));
        i += 1;
    }
    out
}

/// The folded tree: `2^(L-2)` leaves, of which the first `2^(L-4)` hold four folded values
/// (fibres `4f .. 4f+3`) and the rest are zero leaves.
pub fn commit_folded<H: Digest32 + Sync>(
    hash: H,
    dom: &Domain,
    lanes: &[Vec<u32>],
    seed: &[u8; 32],
) -> Tree {
    let fibres = dom.fibres();
    let blocks = fibres >> dom.k;
    let active = fibres / 4;
    let parts = par_ranges(blocks, |lo, hi| {
        commit_folded_range(hash, dom, lanes, seed, lo, hi)
    });
    let mut leaves = flatten_hashes(&parts);
    debug_assert_eq!(leaves.len(), active);
    let rest = par_ranges(fibres - active, |lo, hi| {
        commit_folded_zero_range(hash, active, seed, lo, hi)
    });
    extend_flattened_hashes(&mut leaves, &rest);
    Tree::from_leaves(hash, leaves)
}
