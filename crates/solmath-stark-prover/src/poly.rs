//! Polynomial helpers: the coefficient/row permutation, multilinear evaluations, the
//! circle-code evaluation on the committed domain, OOD evaluations and interpolation.

use crate::{F, G, M31};
use solmath_stark::config::MAX_DIGITS;
use solmath_stark::domain::{correction, doublem, fibre_point};
use solmath_stark::Config;

pub const P: u64 = 0x7fff_ffff;

#[inline(always)]
pub fn m31(x: u32) -> M31 {
    M31::new(x).expect("canonical M31")
}

#[inline(always)]
pub fn mulm(a: u32, b: u32) -> u32 {
    ((a as u64 * b as u64) % P) as u32
}

#[inline(always)]
pub(crate) fn row_of_raw(digits: usize, tau: &[u8; MAX_DIGITS], j: usize) -> usize {
    let mut out = 0usize;
    let mut d = 0usize;
    while d < digits {
        out |= ((j >> (2 * d)) & 3) << (2 * tau[d] as usize);
        d += 1;
    }
    out
}

/// Row index of coefficient `j`: `row = OR_d digit_d(j) << 2 tau[d]`.
#[inline(always)]
pub fn row_of(cfg: &Config, j: usize) -> usize {
    let digits = cfg.digits();
    let tau = cfg.tau;
    row_of_raw(digits, &tau, j)
}

pub(crate) fn to_coeffs_raw<T: Copy>(digits: usize, tau: &[u8; MAX_DIGITS], rows: &[T]) -> Vec<T> {
    let n = rows.len();
    let mut out = Vec::with_capacity(n);
    let mut j = 0usize;
    while j < n {
        out.push(rows[row_of_raw(digits, tau, j)]);
        j += 1;
    }
    out
}

/// `coeff[j] = rows[row_of(j)]`.
pub fn to_coeffs<T: Copy>(cfg: &Config, rows: &[T]) -> Vec<T> {
    let digits = cfg.digits();
    let tau = cfg.tau;
    to_coeffs_raw(digits, &tau, rows)
}

fn eq_table_step(e: &[F], xj: F) -> Vec<F> {
    let n = e.len();
    let mut next = Vec::with_capacity(2 * n);
    let mut i = 0usize;
    while i < n {
        let v = e[i];
        let hi = v.mul(xj);
        next.push(v.sub(hi));
        next.push(hi);
        i += 1;
    }
    next
}

/// `E[r] = eq_row(x, r)`, `x[0]` the most significant row bit.
pub fn eq_table(x: &[F]) -> Vec<F> {
    let mut e = vec![F::ONE];
    let mut i = 0usize;
    while i < x.len() {
        e = eq_table_step(&e, x[i]);
        i += 1;
    }
    e
}

/// Multilinear extension of the row values at the table `eq` (`eq_table(x)`).
pub fn mle_at(rows: &[F], eq: &[F]) -> F {
    let n = if rows.len() < eq.len() { rows.len() } else { eq.len() };
    let mut acc = F::ZERO;
    let mut i = 0usize;
    while i < n {
        acc = acc.add(rows[i].mul(eq[i]));
        i += 1;
    }
    acc
}

fn ood_basis_step(basis: &mut [F], width: usize, factor: F) {
    let mut j = 0usize;
    while j < width {
        basis[width + j] = basis[j].mul(factor);
        j += 1;
    }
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
        ood_basis_step(&mut basis, width, factor);
        width *= 2;
        let sq = factor.mul(factor);
        factor = sq.add(sq).sub(F::ONE);
    }
    basis
}

pub fn ood_eval(coeffs: &[F], basis: &[F], y: F) -> F {
    let mut p0 = F::ZERO;
    let mut p1 = F::ZERO;
    let mut k = 0usize;
    while k < basis.len() {
        p0 = p0.add(basis[k].mul(coeffs[2 * k]));
        p1 = p1.add(basis[k].mul(coeffs[2 * k + 1]));
        k += 1;
    }
    p0.add(y.mul(p1))
}

fn lagrange_mul_factor(basis: &mut [F], deg: usize, neg_j: M31) {
    let mut r = 0usize;
    while r <= deg {
        let d = deg - r;
        let c = basis[d];
        basis[d + 1] = basis[d + 1].add(c);
        basis[d] = c.mul_m31(neg_j);
        r += 1;
    }
}

fn lagrange_basis_i(m: usize, i: usize) -> (Vec<F>, M31) {
    let mut basis = vec![F::ZERO; m];
    basis[0] = F::ONE;
    let mut denom = M31::ONE;
    let mut deg = 0usize;
    let mut j = 0usize;
    while j < m {
        if i != j {
            let diff = if i > j {
                m31((i - j) as u32)
            } else {
                m31((P as usize - (j - i)) as u32)
            };
            denom = denom.mul(diff);
            let neg_j = if j == 0 {
                M31::ZERO
            } else {
                m31((P as usize - j) as u32)
            };
            lagrange_mul_factor(&mut basis, deg, neg_j);
            deg += 1;
        }
        j += 1;
    }
    (basis, denom)
}

fn add_scaled_poly(poly: &mut [F], basis: &[F], w: F) {
    let mut d = 0usize;
    while d < poly.len() {
        poly[d] = poly[d].add(basis[d].mul(w));
        d += 1;
    }
}

/// Interpolates the polynomial of degree `< values.len()` through `(t, values[t])`, `t = 0, 1, ...`.
pub fn interpolate(values: &[F]) -> Vec<F> {
    let m = values.len();
    let mut poly = vec![F::ZERO; m];
    let mut i = 0usize;
    while i < m {
        let (basis, denom) = lagrange_basis_i(m, i);
        let w = values[i].mul_m31(denom.try_inv().expect("nonzero"));
        add_scaled_poly(&mut poly, &basis, w);
        i += 1;
    }
    poly
}

pub fn eval_poly(poly: &[F], x: F) -> F {
    let mut acc = F::ZERO;
    let mut i = poly.len();
    while i > 0 {
        i -= 1;
        acc = acc.mul_add(x, poly[i]);
    }
    acc
}

fn double_slice(src: &[u32]) -> Vec<u32> {
    let n = src.len();
    let mut out = Vec::with_capacity(n);
    let mut i = 0usize;
    while i < n {
        out.push(doublem(src[i]));
        i += 1;
    }
    out
}

fn double_even_slice(src: &[u32], len: usize) -> Vec<u32> {
    let mut out = Vec::with_capacity(len);
    let mut u = 0usize;
    while u < len {
        out.push(doublem(src[u << 1]));
        u += 1;
    }
    out
}

fn basis_at_step(basis: &mut [u32], w: usize, v: u32) {
    let mut j = 0usize;
    while j < w {
        basis[w + j] = mulm(basis[j], v);
        j += 1;
    }
}

fn eval_block_sub(
    buf: &[u32],
    tmp: &mut [u32],
    v: &[u32],
    s: usize,
    cnt: usize,
    len_child: usize,
    len: usize,
) {
    let lo_off = s * len_child;
    let hi_off = (s + cnt) * len_child;
    let out_off = s * len;
    let mut i = 0usize;
    while i < len {
        let a = buf[lo_off + (i >> 1)] as u64;
        let b = buf[hi_off + (i >> 1)] as u64;
        tmp[out_off + i] = ((a + b * v[i] as u64) % P) as u32;
        i += 1;
    }
}

fn eval_block_layer(
    buf: &[u32],
    tmp: &mut [u32],
    v: &[u32],
    cnt: usize,
    len_child: usize,
    len: usize,
) {
    let mut s = 0usize;
    while s < cnt {
        eval_block_sub(buf, tmp, v, s, cnt, len_child, len);
        s += 1;
    }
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

fn domain_new_raw(n: usize, log_blowup: usize) -> Domain {
    let l = n + log_blowup;
    let k = n - 2;
    let fibres = 1usize << (l - 2);
    let corr = correction(l as u32);
    let mut x = vec![0u32; fibres];
    let mut y = vec![0u32; fibres];
    let mut u = 0usize;
    while u < fibres {
        let (a, b) = fibre_point(u, corr);
        x[u] = a;
        y[u] = b;
        u += 1;
    }
    let mut lv: Vec<Vec<u32>> = Vec::with_capacity(k);
    lv.push(double_slice(&x));
    let mut d = 1usize;
    while d < k {
        let len = fibres >> d;
        let cur = double_even_slice(&lv[d - 1], len);
        lv.push(cur);
        d += 1;
    }
    Domain { n, l, k, x, y, lv }
}

impl Domain {
    pub fn new(cfg: &Config) -> Domain {
        domain_new_raw(cfg.log_rows as usize, cfg.log_blowup as usize)
    }

    pub fn fibres(&self) -> usize {
        1usize << (self.l - 2)
    }

    /// `basis_j(u) = prod_d v_d(u)^{j_d}` for `j < 2^k` (fold-channel basis at fibre `u`).
    pub fn basis_at(&self, u: usize) -> Vec<u32> {
        let mut basis = vec![1u32; 1usize << self.k];
        let mut d = 0usize;
        while d < self.k {
            let v = self.lv[d][u >> d];
            let w = 1usize << d;
            basis_at_step(&mut basis, w, v);
            d += 1;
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
            eval_block_layer(buf, tmp, v, cnt, len_child, len);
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
    crate::portable::par_ranges(count, f)
}

#[inline(always)]
pub fn lift(v: u32) -> F {
    F([v, 0, 0, 0, 0])
}

#[inline(always)]
pub fn g_of(f: F) -> G {
    G::new(f, F::ZERO)
}
