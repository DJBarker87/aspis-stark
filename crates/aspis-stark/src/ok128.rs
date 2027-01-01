//! The registration predicate `Config.ok128` of the Lean soundness model
//! (moved here unchanged from `aspis-stark-air`, which re-exports it as
//! `aspis_stark_air::ok128`, so that the core and the AIR crate share one copy)
//! (`proofs/v2/starkgen/StarkGen/Registration.lean`), computed exactly in
//! integers: no floating point and no rounding.
//!
//! [`derive`] builds the model configuration from the circuit counts and the
//! two geometry parameters as `AIR-LEAN-INTERFACE.md` section 4 states;
//! [`ok`] decides `WFc`, the three side conditions of the symbolic query
//! bound, and `upper cfg <= 2^-128` with the M31 atoms of `Config.withM31`.
//!
//! The atoms are `a = A / 2^256` with `A = ceil(2^256 / p^5)`,
//! `b = a^2`, and `c = a / (1 - p a) = A / (2^256 - p A)`
//! (`Sound/Numbers.lean`: `atom`, `atom^2`, `accepted`).
//! With `D = 2^256`, `E = D - p A` and `N₁ = 2^s` (`s = n + log_blowup - 2`),
//! the fifteen charges of `Config.rowCost` (query charge replaced by
//! `((T₁ - 1)/N₁)^q`) are
//!
//! ```text
//!   S_a · A / D            (theta, equality, mu, eta, masked, kappa, residual, finalBatch, finalRounds)
//! + S_b · A² / D²          (copy, affineBatch, fold₀, fold₁)
//! + C(L,2) · dO^k · A^k / E^k      (ood)
//! + (T₁ - 1)^q / 2^(s q)           (queries)
//! ```
//!
//! and `upper <= 2^-e` is decided after multiplying both sides by
//! `E^k · 2^M`, `M = max(512, s q, e)`, which makes every term an integer.

/// `p = 2^31 - 1`.
pub const P: u128 = 0x7fff_ffff;
/// `A = ceil(2^256 / p^5)`, the numerator of the M31 atom over `2^256`
/// (checked by [`atom_numerator_ok`]).
pub const ATOM_NUM: u128 = 0x2000_0001_4000_0007_8000_0023_01;

/// The fields of `StarkGen.Config` other than the three atoms.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ModelConfig {
    pub n: u128,
    pub d_r: u128,
    pub l: u128,
    pub cols: u128,
    pub base: u128,
    pub lanes: u128,
    pub helpers: u128,
    pub links: u128,
    pub d_link: u128,
    pub openings: u128,
    pub k: u128,
    pub d_o: u128,
    pub n0: u128,
    pub n1: u128,
    pub n2: u128,
    pub d1: u128,
    pub d2: u128,
    pub t0: u128,
    pub t1: u128,
    pub t2: u128,
    pub k0: u128,
    pub k1: u128,
    pub k2: u128,
    pub d_f: u128,
    pub q: u128,
    pub f: u128,
    /// `log2 N₁`.
    pub log_n1: u32,
}

/// Inputs of [`derive`]: the geometry and the circuit counts.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Params {
    pub n: u32,
    pub log_blowup: u32,
    pub queries: u32,
    pub sumcheck_degree: u32,
    pub cols: u32,
    pub base: u32,
    pub lanes: u32,
    pub helpers: u32,
    pub links: u32,
    pub link_degree: u32,
    /// Semantic opening points plus the mask claim set.
    pub openings: u32,
    pub ood_points: u32,
}

#[inline(always)]
fn ceil_div(a: u128, b: u128) -> u128 {
    if b == 0 {
        0
    } else {
        a / b + if a % b == 0 { 0 } else { 1 }
    }
}

fn isqrt(x: u128) -> u128 {
    if x < 2 {
        return x;
    }
    // Newton from above.
    let mut r = 1u128 << ((128 - x.leading_zeros()) / 2 + 1);
    loop {
        let y = (r + x / r) / 2;
        if y >= r {
            return r;
        }
        r = y;
    }
}

/// The least `T` with `lhs <= 100 T^2`.
fn least_threshold(lhs: u128) -> u128 {
    let mut t = isqrt(ceil_div(lhs, 100));
    while 100 * t * t < lhs {
        t += 1;
    }
    while t > 0 && 100 * (t - 1) * (t - 1) >= lhs {
        t -= 1;
    }
    t
}

/// The model configuration of `AIR-LEAN-INTERFACE.md` section 4:
/// `dO = 2^n`, `N₀ = 2^(n+b)`, `N₁ = N₀/4`, `N₂ = N₁/4`, `d₁ = 2^n/4 - 1`,
/// `d₂ = 2^n/16 - 1`, `dF = 6`, `f = n - 4`; `T₀` least with
/// `121 dO N₀ <= 100 T₀²`, `T₂ = ceil(T₀/16)`, `T₁ = 4 T₂`;
/// `Kᵢ = ceil(1331 Dᵢ Nᵢ² / (3 dᵢ))` with `D₀ = 1`, `D₁ = D₂ = 3`, `d₀ = dO`;
/// `L = floor(N₀ (T₀ - dO) / (T₀² - N₀ dO))`.
/// `None` when `n < 4`, `n + b > 60`, or the list-bound denominator is not positive.
pub fn derive(p: &Params) -> Option<ModelConfig> {
    let n = p.n as u128;
    let lb = p.n + p.log_blowup;
    if p.n < 4 || lb > 60 || lb < 4 {
        return None;
    }
    let d_o = 1u128 << p.n;
    let n0 = 1u128 << lb;
    let n1 = n0 / 4;
    let n2 = n1 / 4;
    let d1 = d_o / 4 - 1;
    let d2 = d_o / 16 - 1;
    let t0 = least_threshold(121 * d_o * n0);
    let t2 = ceil_div(t0, 16);
    let t1 = 4 * t2;
    let k0 = ceil_div(1331 * n0 * n0, 3 * d_o);
    let k1 = ceil_div(1331 * 3 * n1 * n1, 3 * d1);
    let k2 = ceil_div(1331 * 3 * n2 * n2, 3 * d2);
    if t0 * t0 <= n0 * d_o {
        return None;
    }
    let l = n0 * t0.saturating_sub(d_o) / (t0 * t0 - n0 * d_o);
    Some(ModelConfig {
        n,
        d_r: p.sumcheck_degree as u128,
        l,
        cols: p.cols as u128,
        base: p.base as u128,
        lanes: p.lanes as u128,
        helpers: p.helpers as u128,
        links: p.links as u128,
        d_link: p.link_degree as u128,
        openings: p.openings as u128,
        k: p.ood_points as u128,
        d_o,
        n0,
        n1,
        n2,
        d1,
        d2,
        t0,
        t1,
        t2,
        k0,
        k1,
        k2,
        d_f: 6,
        q: p.queries as u128,
        f: n - 4,
        log_n1: lb - 2,
    })
}

/// `Config.WFc` without the three atom conditions (the M31 atoms are
/// positive). Natural-number subtraction truncates as in Lean.
pub fn wf(c: &ModelConfig) -> bool {
    let s = |a: u128, b: u128| a.saturating_sub(b);
    let pow_n = if c.n < 128 { 1u128 << c.n } else { 0 };
    c.lanes >= 1
        && c.cols >= 1
        && c.q >= 1
        && c.d_o == pow_n
        && c.n0 == 4 * c.n1
        && c.d_o == 4 * (c.d1 + 1)
        && c.n1 == 4 * c.n2
        && c.d1 + 1 == 4 * (c.d2 + 1)
        && 4 * c.t2 <= c.t1
        && c.t0 <= 4 * c.t1
        && 1 <= c.d_o
        && c.d_o <= s(c.n0, 2)
        && 121 * c.d_o * c.n0 <= 100 * c.t0 * c.t0
        && 1331 * c.n0 * c.n0 <= 3 * c.d_o * c.k0
        && 1 <= c.d1
        && c.d1 <= s(c.n1, 2)
        && 121 * c.d1 * c.n1 <= 100 * c.t1 * c.t1
        && 1331 * 3 * c.n1 * c.n1 <= 3 * c.d1 * c.k1
        && 1 <= c.d2
        && c.d2 <= s(c.n2, 2)
        && 121 * c.d2 * c.n2 <= 100 * c.t2 * c.t2
        && 1331 * 3 * c.n2 * c.n2 <= 3 * c.d2 * c.k2
        && 4 <= c.n
        && c.base + 2 <= c.cols
        && c.d_o <= c.t0
        && c.n0 * c.d_o < c.t0 * c.t0
        && c.n0 * s(c.t0, c.d_o) / (c.t0 * c.t0 - c.n0 * c.d_o) <= c.l
}

/// The side conditions `T₁ - 1 <= N₁`, `q <= T₁ - 1`, `0 < N₁` of `queryCharge_le`.
pub fn side(c: &ModelConfig) -> bool {
    let t = c.t1.saturating_sub(1);
    t <= c.n1 && c.q <= t && 0 < c.n1
}

// ---------------------------------------------------------------------------
// Fixed-width unsigned integers, little-endian 64-bit limbs. Every operation
// reports overflow; an overflow makes the predicate false.

const LIMBS: usize = 48;

#[derive(Clone, Copy)]
struct Big([u64; LIMBS]);

impl Big {
    const ZERO: Big = Big([0; LIMBS]);

    fn from(x: u128) -> Big {
        let mut b = Big::ZERO;
        b.0[0] = x as u64;
        b.0[1] = (x >> 64) as u64;
        b
    }
}

/// Number of significant limbs.
fn used(a: &Big) -> usize {
    let mut n = LIMBS;
    while n > 0 && a.0[n - 1] == 0 {
        n -= 1;
    }
    n
}

#[inline(never)]
fn mul(a: &Big, b: &Big, out: &mut Big) -> bool {
    *out = Big::ZERO;
    let (la, lb) = (used(a), used(b));
    if la == 0 || lb == 0 {
        return true;
    }
    if la + lb - 1 > LIMBS {
        return false;
    }
    let mut i = 0usize;
    while i < la {
        let mut carry = 0u128;
        let mut j = 0usize;
        while j < lb {
            let t = a.0[i] as u128 * b.0[j] as u128 + out.0[i + j] as u128 + carry;
            out.0[i + j] = t as u64;
            carry = t >> 64;
            j += 1;
        }
        if carry != 0 {
            if i + lb >= LIMBS {
                return false;
            }
            out.0[i + lb] = carry as u64;
        }
        i += 1;
    }
    true
}

#[inline(never)]
fn mul_assign(a: &mut Big, b: &Big) -> bool {
    let mut t = Big::ZERO;
    if !mul(a, b, &mut t) {
        return false;
    }
    *a = t;
    true
}

#[inline(never)]
fn add_assign(a: &mut Big, b: &Big) -> bool {
    let mut carry = 0u128;
    let mut i = 0usize;
    while i < LIMBS {
        let t = a.0[i] as u128 + b.0[i] as u128 + carry;
        a.0[i] = t as u64;
        carry = t >> 64;
        i += 1;
    }
    carry == 0
}

#[inline(never)]
fn shl_assign(a: &mut Big, s: u32) -> bool {
    let w = (s / 64) as usize;
    let r = s % 64;
    if w >= LIMBS {
        return a.0.iter().all(|&x| x == 0);
    }
    let mut i = LIMBS - w;
    while i < LIMBS {
        if a.0[i] != 0 {
            return false;
        }
        i += 1;
    }
    if r != 0 && a.0[LIMBS - w - 1] >> (64 - r) != 0 {
        return false;
    }
    let mut out = Big::ZERO;
    let mut i = LIMBS;
    while i > w {
        i -= 1;
        let src = i - w;
        let mut v = a.0[src] << r;
        if r != 0 && src > 0 {
            v |= a.0[src - 1] >> (64 - r);
        }
        out.0[i] = v;
    }
    *a = out;
    true
}

fn pow_assign(out: &mut Big, base: &Big, e: u128) -> bool {
    *out = Big::from(1);
    let mut i = 0u128;
    while i < e {
        if !mul_assign(out, base) {
            return false;
        }
        i += 1;
    }
    true
}

fn le(a: &Big, b: &Big) -> bool {
    let mut i = LIMBS;
    while i > 0 {
        i -= 1;
        if a.0[i] != b.0[i] {
            return a.0[i] < b.0[i];
        }
    }
    true
}

/// `A p^5 >= 2^256 > (A - 1) p^5`: [`ATOM_NUM`] is the ceiling of `2^256 / p^5`.
pub fn atom_numerator_ok() -> bool {
    let mut p5 = Big::ZERO;
    if !pow_assign(&mut p5, &Big::from(P), 5) {
        return false;
    }
    let mut hi = Big::ZERO;
    let mut lo = Big::ZERO;
    let mut d = Big::from(1);
    if !mul(&Big::from(ATOM_NUM), &p5, &mut hi) || !mul(&Big::from(ATOM_NUM - 1), &p5, &mut lo) || !shl_assign(&mut d, 256) {
        return false;
    }
    le(&d, &hi) && !le(&d, &lo)
}

/// `upper cfg <= 2^-e` for the M31 atoms (`Config.upper` of `Registration.lean`
/// with `Config.withM31`). False if an intermediate exceeds 3072 bits.
pub fn upper_le_pow2(c: &ModelConfig, e: u32) -> bool {
    let s = |a: u128, b: u128| a.saturating_sub(b);
    let l = c.l;
    // Coefficient of a = A/D.
    let claims = c.openings + c.k;
    let s_a = l * (s(c.lanes, 1) + c.n + c.helpers + 1 + c.n * c.d_r + claims) + 2 * s(c.q, 1) + 1 + 2 * c.f;
    // Coefficient of a² = b = A²/D².
    let copy_deg = c.links * c.d_link + 4 * c.links;
    let s_b = l * copy_deg * copy_deg
        + (s(c.cols, 1) * c.k0 + 2 * l)
        + (c.k1 + c.d_f * l)
        + (c.k2 + c.d_f * l);
    let sq = c.log_n1 as u128 * c.q;
    if sq > 4096 {
        return false;
    }
    let sq = sq as u32;
    let m = if sq > 512 { sq } else { 512 };
    let m = if e > m { e } else { m };
    // E = 2^256 - p A.
    let mut big_e = Big::from(1);
    if !shl_assign(&mut big_e, 256) {
        return false;
    }
    let mut pa = Big::ZERO;
    if !mul(&Big::from(P), &Big::from(ATOM_NUM), &mut pa) {
        return false;
    }
    let mut neg = Big::ZERO;
    // big_e - pa, computed as big_e + (2^3072 - pa) mod 2^3072.
    let mut i = 0usize;
    while i < LIMBS {
        neg.0[i] = !pa.0[i];
        i += 1;
    }
    let _ = add_assign(&mut neg, &Big::from(1));
    let _ = add_assign(&mut big_e, &neg); // wraps to 2^256 - pA
    let mut ek = Big::ZERO;
    if !pow_assign(&mut ek, &big_e, c.k) {
        return false;
    }
    let atom = Big::from(ATOM_NUM);
    let mut lhs = Big::ZERO;
    let mut t = Big::ZERO;
    // S_a A E^k 2^(M-256).
    if !mul(&Big::from(s_a), &atom, &mut t) || !mul_assign(&mut t, &ek) || !shl_assign(&mut t, m - 256) || !add_assign(&mut lhs, &t) {
        return false;
    }
    // S_b A² E^k 2^(M-512).
    if !mul(&Big::from(s_b), &atom, &mut t) || !mul_assign(&mut t, &atom) || !mul_assign(&mut t, &ek) || !shl_assign(&mut t, m - 512) || !add_assign(&mut lhs, &t) {
        return false;
    }
    // C(L,2) dO^k A^k 2^M.
    let mut ak = Big::ZERO;
    let mut dk = Big::ZERO;
    if !pow_assign(&mut ak, &atom, c.k) || !pow_assign(&mut dk, &Big::from(c.d_o), c.k) {
        return false;
    }
    let pairs = if l >= 1 { l * (l - 1) / 2 } else { 0 };
    if !mul(&Big::from(pairs), &dk, &mut t) || !mul_assign(&mut t, &ak) || !shl_assign(&mut t, m) || !add_assign(&mut lhs, &t) {
        return false;
    }
    // (T₁ - 1)^q E^k 2^(M - s q).
    if !pow_assign(&mut t, &Big::from(s(c.t1, 1)), c.q) || !mul_assign(&mut t, &ek) || !shl_assign(&mut t, m - sq) || !add_assign(&mut lhs, &t) {
        return false;
    }
    // Right side E^k 2^(M - e).
    let mut rhs = ek;
    if !shl_assign(&mut rhs, m - e) {
        return false;
    }
    le(&lhs, &rhs)
}

/// `Config.ok128 (Config.withM31 cfg)`: `WFc`, the side conditions and
/// `upper <= 2^-128`.
pub fn ok(c: &ModelConfig) -> bool {
    wf(c) && side(c) && upper_le_pow2(c, 128)
}

/// Largest `e` in `0..=512` with `upper cfg <= 2^-e` (0 if `upper > 1`).
pub fn bits(c: &ModelConfig) -> u32 {
    if !upper_le_pow2(c, 0) {
        return 0;
    }
    let (mut lo, mut hi) = (0u32, 512u32);
    while lo < hi {
        let mid = (lo + hi + 1) / 2;
        if upper_le_pow2(c, mid) {
            lo = mid;
        } else {
            hi = mid - 1;
        }
    }
    lo
}
