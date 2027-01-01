//! Polynomial helpers: the coefficient/row permutation, multilinear evaluations, the
//! circle-code evaluation on the committed domain, OOD evaluations and interpolation.

use crate::{F, G, M31};
use aspis_stark::domain::{correction, doublem, fibre_point};
use aspis_stark::Config;

pub const P: u64 = 0x7fff_ffff;

#[inline(always)]
pub fn m31(x: u32) -> M31 {
    M31::new(x).expect("canonical M31")
}

#[inline(always)]
pub fn mulm(a: u32, b: u32) -> u32 {
    ((a as u64 * b as u64) % P) as u32
}

/// Row index of coefficient `j`: `row = OR_d digit_d(j) << 2 tau[d]`.
#[inline(always)]
pub fn row_of(cfg: &Config, j: usize) -> usize {
    let mut out = 0usize;
    for d in 0..cfg.digits() {
        out |= ((j >> (2 * d)) & 3) << (2 * cfg.tau[d] as usize);
    }
    out
}

/// `coeff[j] = rows[row_of(j)]`.
pub fn to_coeffs<T: Copy>(cfg: &Config, rows: &[T]) -> Vec<T> {
    (0..rows.len()).map(|j| rows[row_of(cfg, j)]).collect()
}

/// `E[r] = eq_row(x, r)`, `x[0]` the most significant row bit.
pub fn eq_table(x: &[F]) -> Vec<F> {
    let mut e = vec![F::ONE];
    for &xj in x {
        let mut next = Vec::with_capacity(2 * e.len());
        for &v in &e {
            let hi = v.mul(xj);
            next.push(v.sub(hi));
            next.push(hi);
        }
        e = next;
    }
    e
}

/// Multilinear extension of the row values at the table `eq` (`eq_table(x)`).
pub fn mle_at(rows: &[F], eq: &[F]) -> F {
    let mut acc = F::ZERO;
    for (v, e) in rows.iter().zip(eq) {
        acc = acc.add(v.mul(*e));
    }
    acc
}

/// OOD evaluation of a column from its coefficients:
/// `sum_k basis_k(x) coeff[2k] + y sum_k basis_k(x) coeff[2k+1]`, basis over the
/// factors `x, 2x^2-1, ...` (`n - 1` of them).
pub fn ood_basis(x: F, n: usize) -> Vec<F> {
    let half = 1usize << (n - 1);
    let mut basis = vec![F::ONE; half];
    let mut width = 1usize;
    let mut factor = x;
    while width < half {
        for j in 0..width {
            basis[width + j] = basis[j].mul(factor);
        }
        width *= 2;
        let sq = factor.mul(factor);
        factor = sq.add(sq).sub(F::ONE);
    }
    basis
}

pub fn ood_eval(coeffs: &[F], basis: &[F], y: F) -> F {
    let mut p0 = F::ZERO;
    let mut p1 = F::ZERO;
    for k in 0..basis.len() {
        p0 = p0.add(basis[k].mul(coeffs[2 * k]));
        p1 = p1.add(basis[k].mul(coeffs[2 * k + 1]));
    }
    p0.add(y.mul(p1))
}

/// Interpolates the polynomial of degree `< values.len()` through `(t, values[t])`, `t = 0, 1, ...`.
pub fn interpolate(values: &[F]) -> Vec<F> {
    let m = values.len();
    let mut poly = vec![F::ZERO; m];
    for i in 0..m {
        let mut basis = vec![F::ZERO; m];
        basis[0] = F::ONE;
        let mut denom = M31::ONE;
        let mut deg = 0usize;
        for j in 0..m {
            if i == j {
                continue;
            }
            let diff = if i > j { m31((i - j) as u32) } else { m31((P as usize - (j - i)) as u32) };
            denom = denom.mul(diff);
            let neg_j = if j == 0 { M31::ZERO } else { m31((P as usize - j) as u32) };
            for r in 0..deg + 1 {
                let d = deg - r;
                let c = basis[d];
                basis[d + 1] = basis[d + 1].add(c);
                basis[d] = c.mul_m31(neg_j);
            }
            deg += 1;
        }
        let w = values[i].mul_m31(denom.try_inv().expect("nonzero"));
        for d in 0..m {
            poly[d] = poly[d].add(basis[d].mul(w));
        }
    }
    poly
}

pub fn eval_poly(poly: &[F], x: F) -> F {
    let mut acc = F::ZERO;
    for c in poly.iter().rev() {
        acc = acc.mul_add(x, *c);
    }
    acc
}

/// The committed circle domain: `2^(L-2)` fibres, `L = n + b`, and the doubling tables.
pub struct Domain {
    pub n: usize,
    pub l: usize,
    /// `k = n - 2` basis factors per fold channel.
    pub k: usize,
    pub x: Vec<u32>,
    pub y: Vec<u32>,
    /// `lv[d][u >> d] = v_d(u)`, the `(d+1)`-fold doubling of the fibre point's `x`.
    pub lv: Vec<Vec<u32>>,
}

impl Domain {
    pub fn new(cfg: &Config) -> Domain {
        let n = cfg.log_rows as usize;
        let l = n + cfg.log_blowup as usize;
        let k = n - 2;
        let fibres = 1usize << (l - 2);
        let corr = correction(l as u32);
        let mut x = vec![0u32; fibres];
        let mut y = vec![0u32; fibres];
        for u in 0..fibres {
            let (a, b) = fibre_point(u, corr);
            x[u] = a;
            y[u] = b;
        }
        let mut lv: Vec<Vec<u32>> = Vec::with_capacity(k);
        lv.push(x.iter().map(|&a| doublem(a)).collect());
        for d in 1..k {
            let prev = &lv[d - 1];
            let len = fibres >> d;
            let cur: Vec<u32> = (0..len).map(|u| doublem(prev[u << 1])).collect();
            lv.push(cur);
        }
        Domain { n, l, k, x, y, lv }
    }

    pub fn fibres(&self) -> usize {
        1usize << (self.l - 2)
    }

    /// `basis_j(u) = prod_d v_d(u)^{j_d}` for `j < 2^k` (fold-channel basis at fibre `u`).
    pub fn basis_at(&self, u: usize) -> Vec<u32> {
        let mut basis = vec![1u32; 1usize << self.k];
        for d in 0..self.k {
            let v = self.lv[d][u >> d];
            let w = 1usize << d;
            for j in 0..w {
                basis[w + j] = mulm(basis[j], v);
            }
        }
        basis
    }

    /// Evaluates `p(u) = sum_j c[j] basis_j(u)` for every `u` of the block
    /// `[blk << k, (blk + 1) << k)` (`c.len() == 2^k`). `buf` and `tmp` have length `2^k`;
    /// the result is in `buf`.
    pub fn eval_block(&self, c: &[u32], blk: usize, buf: &mut Vec<u32>, tmp: &mut Vec<u32>) {
        let k = self.k;
        let size = 1usize << k;
        debug_assert_eq!(c.len(), size);
        buf.clear();
        buf.extend_from_slice(c);
        tmp.resize(size, 0);
        // depth k: 2^k sub-polynomials, length 1; depth d: 2^d of length 2^(k-d).
        let base = blk << k;
        let mut d = k;
        while d > 0 {
            d -= 1;
            let cnt = 1usize << d;
            let len = 1usize << (k - d);
            let len_child = len >> 1;
            let start = base >> d;
            let v = &self.lv[d][start..start + len];
            for s in 0..cnt {
                let lo = &buf[s * len_child..(s + 1) * len_child];
                let hi = &buf[(s + cnt) * len_child..(s + cnt + 1) * len_child];
                let out = &mut tmp[s * len..(s + 1) * len];
                for i in 0..len {
                    let a = lo[i >> 1] as u64;
                    let b = hi[i >> 1] as u64;
                    out[i] = ((a + b * v[i] as u64) % P) as u32;
                }
            }
            core::mem::swap(buf, tmp);
        }
    }
}

/// Values at the four fibre points from the four fold channels (`aspis_core` `phi_inverse`).
#[inline(always)]
pub fn phi_inverse(x: u32, y: u32, h: [u32; 4]) -> [u32; 4] {
    let a = mulm(y, h[1]) as u64;
    let b = mulm(x, h[2]) as u64;
    let c = mulm(mulm(x, y), h[3]) as u64;
    let h0 = h[0] as u64;
    [
        ((h0 + a + b + c) % P) as u32,
        ((h0 + 2 * P - a + b - c + P) % P) as u32,
        ((h0 + 2 * P - a - b + c) % P) as u32,
        ((h0 + a + 2 * P - b - c) % P) as u32,
    ]
}

/// Splits `0..count` over the available cores and runs `f(lo, hi)` on each part.
pub fn par_ranges<R: Send, Fun: Fn(usize, usize) -> R + Sync>(count: usize, f: Fun) -> Vec<R> {
    let threads = std::thread::available_parallelism().map(|v| v.get()).unwrap_or(1).min(16).max(1);
    let parts = threads.min(count.max(1));
    let chunk = (count + parts - 1) / parts.max(1);
    std::thread::scope(|s| {
        let mut handles = Vec::new();
        for p in 0..parts {
            let lo = p * chunk;
            let hi = ((p + 1) * chunk).min(count);
            let f = &f;
            handles.push(s.spawn(move || f(lo, hi)));
        }
        handles.into_iter().map(|h| h.join().expect("worker")).collect()
    })
}

#[inline(always)]
pub fn lift(v: u32) -> F {
    F([v, 0, 0, 0, 0])
}

#[inline(always)]
pub fn g_of(f: F) -> G {
    G::new(f, F::ZERO)
}
