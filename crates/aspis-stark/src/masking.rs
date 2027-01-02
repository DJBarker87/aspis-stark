//! Mask functional for gated and author-declared AIRs. See OWN-MASK.md.
use crate::{
    config::ConfigMeta,
    evaluator::ZkWeightsMeta,
    field::{red_u64, Prepared, F},
    Config, ZkWeights,
};

/// The disabled variant has the same zero functional as NoZk.
#[derive(Clone, Copy)]
pub enum AirWeights<'a> {
    Disabled,
    Prefix,
    /// Validated Shape suffix, borrowed from the registered AIR.
    Declared(&'a [u8]),
}

#[inline(always)]
fn add_raw(dst: &mut [u64; 5], v: F) {
    dst[0] += v.0[0] as u64;
    dst[1] += v.0[1] as u64;
    dst[2] += v.0[2] as u64;
    dst[3] += v.0[3] as u64;
    dst[4] += v.0[4] as u64;
}

#[inline(never)]
fn run_block(acc: &mut [[u64; 5]; 16], slot: usize, take: usize, px: &Prepared, mut term: F) {
    let slice = &mut acc[slot..slot + take];
    let mut t = 0usize;
    while t < take {
        add_raw(&mut slice[t], term);
        t += 1;
        if t < take {
            term = px.mul(term);
        }
    }
}

#[inline(never)]
fn prefix_accumulate(log_rows: u32, width: usize, m: &mut [[F; 4]; 4], alpha: &[F], eq: &[F], k_mask: F) {
    if width == 0 || alpha.is_empty() {
        return;
    }
    let mut acc = [[0u64; 5]; 16];
    let mut j = (1usize << log_rows) - width * alpha.len();
    let limit = width.min(16);
    let cut_c = if width > 16 { width & 15 } else { 0 };
    let mut ai = 0usize;
    while ai < alpha.len() {
        let x = alpha[ai];
        let px = Prepared::new(x);
        let x2 = x.square();
        let x4 = x2.square();
        let x8 = x4.square();
        let x16 = if width > 16 { x8.square() } else { F::ZERO };
        let s0 = j & 15;
        let b0 = j >> 4;
        let cut_b = (16 - s0).min(limit);
        let (c1, c2) = if cut_b <= cut_c { (cut_b, cut_c) } else { (cut_c, cut_b) };
        let bounds = [0, c1, c2, limit];
        let mut seg = 0usize;
        while seg < 3 {
            let lo = bounds[seg];
            let hi = bounds[seg + 1];
            seg += 1;
            if lo == hi {
                continue;
            }
            let blk = b0 + usize::from(lo >= 16 - s0);
            let cnt = (width - 1 - lo) / 16 + 1;
            let mut w = eq[blk + cnt - 1];
            let mut r = cnt - 1;
            while r > 0 {
                r -= 1;
                w = w.mul_add(x16, eq[blk + r]);
            }
            if lo & 1 != 0 { w = px.mul(w); }
            if lo & 2 != 0 { w = w.mul(x2); }
            if lo & 4 != 0 { w = w.mul(x4); }
            if lo & 8 != 0 { w = w.mul(x8); }
            run_block(&mut acc, (s0 + lo) & 15, hi - lo, &px, w);
        }
        j += width;
        ai += 1;
    }
    let pk = Prepared::new(k_mask);
    let mut s = 0usize;
    while s < 16 {
        let a = acc[s];
        let sum = F([red_u64(a[0]), red_u64(a[1]), red_u64(a[2]), red_u64(a[3]), red_u64(a[4])]);
        let dest = &mut m[s & 3][s >> 2];
        *dest = pk.mul_add(sum, *dest);
        s += 1;
    }
}

impl ZkWeights for AirWeights<'_> {
    #[inline(never)]
    fn accumulate(&self, cfg: &Config, m: &mut [[F; 4]; 4], alpha: &[F], eq: &[F], k_mask: F) {
        let log_rows = cfg.log_rows;
        let width = cfg.sumcheck_degree + 1;
        match self {
            Self::Disabled => {}
            Self::Declared(bytes) => declared(bytes, width, m, alpha, eq, k_mask),
            // The active gate makes the boundary functional zero. Coefficients
            // of p_i are contiguous at the end of D in coefficient order.
            Self::Prefix => prefix_accumulate(log_rows, width, m, alpha, eq, k_mask),
        }
    }
}

impl ZkWeightsMeta for AirWeights<'_> {
    #[inline(never)]
    fn accumulate_meta(&self, meta: &ConfigMeta, m: &mut [[F; 4]; 4], alpha: &[F], eq: &[F], k_mask: F) {
        let log_rows = meta.log_rows;
        let width = meta.sumcheck_degree + 1;
        match self {
            Self::Disabled => {}
            Self::Declared(bytes) => declared(bytes, width, m, alpha, eq, k_mask),
            Self::Prefix => prefix_accumulate(log_rows, width, m, alpha, eq, k_mask),
        }
    }
}

/// Multilinear extension of [row < end], most significant coordinate first.
#[inline(never)]
pub fn below(mut end: u32, x: &[F]) -> F {
    let mut v = F::ZERO;
    let mut i = x.len();
    while i > 0 {
        i -= 1;
        let z = x[i];
        v = if end & 1 == 0 {
            F::ONE.sub(z).mul(v)
        } else {
            F::ONE.sub(z.mul(F::ONE.sub(v)))
        };
        end >>= 1;
    }
    if end == 0 {
        v
    } else {
        F::ONE
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn all_cuts_match_equality_sum() {
        let x = core::array::from_fn::<_, 8, _>(|i| F([2 + i as u32, 3, 5, 7, 11]));
        let mut sum = F::ZERO;
        for row in 0..256 {
            assert_eq!(below(row, &x), sum);
            let mut term = F::ONE;
            for (i, &z) in x.iter().enumerate() {
                term = term.mul(if row & (128 >> i) == 0 {
                    F::ONE.sub(z)
                } else {
                    z
                });
            }
            sum = sum.add(term);
        }
        assert_eq!(below(256, &x), sum);
        assert_eq!(below(128, &x), F::ONE.sub(x[0]));
    }

    #[test]
    fn prefix_accumulate_matches_naive() {
        let eq: alloc::vec::Vec<F> = (0..64)
            .map(|i| F([3 + i * 7, 11 + i * 5, 17 + i * 3, 23 + i, 29 + i * 2]))
            .collect();
        let k_mask = F([101, 202, 303, 404, 505]);
        for width in [1usize, 2, 5, 10, 16, 17, 29, 32, 35] {
            let alpha: alloc::vec::Vec<F> = (0..10)
                .map(|i| F([7 + i * 13, 19 + i * 17, 31 + i, 43 + i * 3, 59 + i * 7]))
                .collect();
            let mut got = [[F::ZERO; 4]; 4];
            let mut want = [[F::ZERO; 4]; 4];
            prefix_accumulate(10, width, &mut got, &alpha, &eq, k_mask);
            let mut j = (1usize << 10) - width * alpha.len();
            for &x in &alpha {
                let mut power = k_mask;
                for _ in 0..width {
                    let slot = &mut want[j & 3][(j >> 2) & 3];
                    *slot = power.mul_add(eq[j >> 4], *slot);
                    power = power.mul(x);
                    j += 1;
                }
            }
            assert_eq!(got, want, "width={width}");
        }
    }
}

#[inline(always)]
fn word_at(b: &[u8], at: usize) -> usize {
    u16::from_le_bytes([b[at], b[at + 1]]) as usize
}

// One high equality weight per block. Group blocks that contribute to
// exactly the same low slots, independently of the coefficient positions.
#[inline(never)]
fn declared(bytes: &[u8], width: usize, m: &mut [[F; 4]; 4], alpha: &[F], eq: &[F], k: F) {
    let mut sums = [[0u64; 5]; 16];
    let count = bytes[1] as usize;
    let at = 2 + 2 * count;
    let n_eq = eq.len();
    let indices = &bytes[at..at + n_eq];
    let positions = &bytes[at + n_eq..];
    let mut idx = 0usize;
    while idx < n_eq {
        add_raw(&mut sums[indices[idx] as usize], eq[idx]);
        idx += 1;
    }
    let mut acc = [[0u64; 5]; 16];
    let mut i = 0usize;
    while i < count {
        let sum = sums[i];
        let bits = word_at(bytes, 2 + 2 * i);
        let mut s = 0usize;
        while s < 16 {
            if (bits >> (s as u32)) & 1 != 0 {
                let dst = &mut acc[s];
                dst[0] += sum[0];
                dst[1] += sum[1];
                dst[2] += sum[2];
                dst[3] += sum[3];
                dst[4] += sum[4];
            }
            s += 1;
        }
        i += 1;
    }
    if bytes[0] == 0 {
        paired(positions, width / 2, &mut acc, alpha, eq, k);
    } else {
        let mut pos = 0usize;
        let mut ai = 0usize;
        while ai < alpha.len() {
            let px = Prepared::new(alpha[ai]);
            let mut power = k;
            let mut t = 0usize;
            while t < width {
                let j = word_at(positions, pos);
                pos += 2;
                add_raw(&mut acc[j & 15], power.mul(eq[j >> 4]));
                t += 1;
                if t < width {
                    power = px.mul(power);
                }
            }
            ai += 1;
        }
    }
    let mut s = 0usize;
    while s < 16 {
        let a = acc[s];
        let dest = &mut m[s & 3][s >> 2];
        *dest = dest.add(F([red_u64(a[0]), red_u64(a[1]), red_u64(a[2]), red_u64(a[3]), red_u64(a[4])]));
        s += 1;
    }
}

#[inline(never)]
fn pow_small(mut base: F, mut e: usize) -> F {
    let mut r = F::ONE;
    let mut has = false;
    while e != 0 {
        if e & 1 != 0 {
            r = if has { r.mul(base) } else { has = true; base };
        }
        e >>= 1;
        if e != 0 {
            base = base.square();
        }
    }
    r
}

#[inline(never)]
fn paired(positions: &[u8], w: usize, acc: &mut [[u64; 5]; 16], alpha: &[F], eq: &[F], k: F) {
    let pk = Prepared::new(k);
    let mut i = 0usize;
    let mut pos = 0usize;
    let plen = positions.len();
    while pos + 5 <= plen {
        let mut b = word_at(positions, pos);
        let stride = word_at(positions, pos + 2);
        let cnt = positions[pos + 4] as usize;
        let mut t = 0usize;
        while t < cnt {
            let x = alpha[i];
            let px = Prepared::new(x);
            let p = pk.mul(pow_small(x, w).mul_add(eq[b + 1], eq[b]));
            run_block(acc, 0, w, &px, p);
            b += stride;
            i += 1;
            t += 1;
        }
        pos += 5;
    }
}
