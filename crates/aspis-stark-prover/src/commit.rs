//! Circle-code commitments: salted leaves, binary SHA-256 Merkle trees and multiproofs,
//! in the byte conventions of `aspis_stark::merkle`.

use crate::poly::{par_ranges, phi_inverse, Domain};
use aspis_stark::Digest32;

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

/// A complete binary Merkle tree (all levels kept for the multiproofs).
pub struct Tree {
    pub levels: Vec<Vec<[u8; 32]>>,
}

impl Tree {
    pub fn from_leaves<H: Digest32 + Sync>(hash: H, leaves: Vec<[u8; 32]>) -> Tree {
        let mut levels = vec![leaves];
        while levels.last().unwrap().len() > 1 {
            let prev = levels.last().unwrap();
            let half = prev.len() / 2;
            let parts = par_ranges(half, |lo, hi| {
                (lo..hi).map(|i| parent_hash(hash, &prev[2 * i], &prev[2 * i + 1])).collect::<Vec<_>>()
            });
            levels.push(parts.into_iter().flatten().collect());
        }
        Tree { levels }
    }

    pub fn root(&self) -> [u8; 32] {
        self.levels.last().unwrap()[0]
    }

    pub fn depth(&self) -> usize {
        self.levels.len() - 1
    }

    /// Sibling nodes for the sorted distinct leaf indices, in the verifier's consumption order.
    pub fn multiproof(&self, indices: &[u32]) -> Vec<u8> {
        let mut ix: Vec<u32> = indices.to_vec();
        let mut out = Vec::new();
        for level in 0..self.depth() {
            let nodes = &self.levels[level];
            let mut next = Vec::with_capacity(ix.len());
            let mut i = 0;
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
            ix = next;
        }
        out
    }
}

/// Coefficient lanes of one tree, split into the four fold channels
/// (`ch[lane][c][j] = coeff[lane][4j + c]`).
pub struct ChannelLanes {
    pub ch: Vec<[Vec<u32>; 4]>,
}

impl ChannelLanes {
    pub fn new(lanes: &[Vec<u32>]) -> ChannelLanes {
        let ch = lanes
            .iter()
            .map(|c| {
                let q = c.len() / 4;
                core::array::from_fn(|s| (0..q).map(|j| c[4 * j + s]).collect())
            })
            .collect();
        ChannelLanes { ch }
    }
}

/// Leaf bytes of fibre `u`: four points, each the lanes' values (`u32le`).
pub fn fibre_leaf(dom: &Domain, lanes: &ChannelLanes, u: usize) -> Vec<u8> {
    let basis = dom.basis_at(u);
    let nl = lanes.ch.len();
    let mut out = vec![0u8; 16 * nl];
    for (li, l) in lanes.ch.iter().enumerate() {
        let mut h = [0u32; 4];
        for c in 0..4 {
            let mut acc = 0u64;
            for (j, b) in basis.iter().enumerate() {
                acc = (acc + l[c][j] as u64 * *b as u64) % crate::poly::P;
            }
            h[c] = acc as u32;
        }
        let v = phi_inverse(dom.x[u], dom.y[u], h);
        for s in 0..4 {
            let off = s * 4 * nl + 4 * li;
            out[off..off + 4].copy_from_slice(&v[s].to_le_bytes());
        }
    }
    out
}

/// Salted leaf hashes of every fibre of the C1 or C2 codeword.
pub fn commit_fibres<H: Digest32 + Sync>(hash: H, dom: &Domain, lanes: &ChannelLanes, tag: u8, seed: &[u8; 32]) -> Tree {
    let k = dom.k;
    let blocks = dom.fibres() >> k;
    let nl = lanes.ch.len();
    let leaf_bytes = 16 * nl;
    let parts = par_ranges(blocks, |lo, hi| {
        let size = 1usize << k;
        let mut out = Vec::with_capacity((hi - lo) * size);
        let mut buf = Vec::with_capacity(size);
        let mut tmp = Vec::with_capacity(size);
        let mut leaves = vec![0u8; size * leaf_bytes];
        let mut chv: [Vec<u32>; 4] = core::array::from_fn(|_| vec![0u32; size]);
        for blk in lo..hi {
            for (li, l) in lanes.ch.iter().enumerate() {
                for c in 0..4 {
                    dom.eval_block(&l[c], blk, &mut buf, &mut tmp);
                    chv[c].copy_from_slice(&buf);
                }
                for i in 0..size {
                    let u = (blk << k) + i;
                    let v = phi_inverse(dom.x[u], dom.y[u], [chv[0][i], chv[1][i], chv[2][i], chv[3][i]]);
                    for s in 0..4 {
                        let off = i * leaf_bytes + s * 4 * nl + 4 * li;
                        leaves[off..off + 4].copy_from_slice(&v[s].to_le_bytes());
                    }
                }
            }
            for i in 0..size {
                let u = (blk << k) + i;
                let salt = salt_at(hash, seed, u);
                out.push(leaf_hash(hash, tag, &leaves[i * leaf_bytes..(i + 1) * leaf_bytes], &salt));
            }
        }
        out
    });
    Tree::from_leaves(hash, parts.into_iter().flatten().collect())
}

/// Folded codeword value (ten M31 lanes of a G) at fibre `u`.
pub fn folded_value(dom: &Domain, lanes: &[Vec<u32>], u: usize) -> [u32; 10] {
    let basis = dom.basis_at(u);
    let mut out = [0u32; 10];
    for (li, l) in lanes.iter().enumerate() {
        let mut acc = 0u64;
        for (j, b) in basis.iter().enumerate() {
            acc = (acc + l[j] as u64 * *b as u64) % crate::poly::P;
        }
        out[li] = acc as u32;
    }
    out
}

pub fn folded_leaf(dom: &Domain, lanes: &[Vec<u32>], f: usize) -> [u8; FOLDED_LEAF_BYTES] {
    let mut out = [0u8; FOLDED_LEAF_BYTES];
    for s in 0..4 {
        let v = folded_value(dom, lanes, 4 * f + s);
        for li in 0..10 {
            out[40 * s + 4 * li..40 * s + 4 * li + 4].copy_from_slice(&v[li].to_le_bytes());
        }
    }
    out
}

/// The folded tree: `2^(L-2)` leaves, of which the first `2^(L-4)` hold four folded values
/// (fibres `4f .. 4f+3`) and the rest are zero leaves.
pub fn commit_folded<H: Digest32 + Sync>(hash: H, dom: &Domain, lanes: &[Vec<u32>], seed: &[u8; 32]) -> Tree {
    let k = dom.k;
    let fibres = dom.fibres();
    let blocks = fibres >> k;
    let active = fibres / 4;
    let parts = par_ranges(blocks, |lo, hi| {
        let size = 1usize << k;
        let per = size / 4;
        let mut out = Vec::with_capacity((hi - lo) * per);
        let mut buf = Vec::with_capacity(size);
        let mut tmp = Vec::with_capacity(size);
        let mut vals = vec![[0u32; 10]; size];
        for blk in lo..hi {
            for (li, l) in lanes.iter().enumerate() {
                dom.eval_block(l, blk, &mut buf, &mut tmp);
                for i in 0..size {
                    vals[i][li] = buf[i];
                }
            }
            for fl in 0..per {
                let f = blk * per + fl;
                let mut leaf = [0u8; FOLDED_LEAF_BYTES];
                for s in 0..4 {
                    for li in 0..10 {
                        let o = 40 * s + 4 * li;
                        leaf[o..o + 4].copy_from_slice(&vals[4 * fl + s][li].to_le_bytes());
                    }
                }
                out.push(leaf_hash(hash, FOLDED_TAG, &leaf, &salt_at(hash, seed, f)));
            }
        }
        out
    });
    let mut leaves: Vec<[u8; 32]> = parts.into_iter().flatten().collect();
    debug_assert_eq!(leaves.len(), active);
    let zero = [0u8; FOLDED_LEAF_BYTES];
    let rest = par_ranges(fibres - active, |lo, hi| {
        (lo..hi).map(|i| leaf_hash(hash, FOLDED_TAG, &zero, &salt_at(hash, seed, active + i))).collect::<Vec<_>>()
    });
    leaves.extend(rest.into_iter().flatten());
    Tree::from_leaves(hash, leaves)
}
