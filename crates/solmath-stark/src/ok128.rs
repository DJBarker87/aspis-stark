//! The registration predicate `Config.ok128` of the Lean soundness model
//! (moved here unchanged from `solmath-stark-air`, which re-exports it as
//! `solmath_stark_air::ok128`, so that the core and the AIR crate share one copy)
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
    let mut r = 1u128 << ((128u32 - x.leading_zeros()) / 2 + 1);
    loop {
        let y = (r + x / r) / 2;
        if y >= r {
            return r;
        }
        r = y;
    }
}

/// The least `T` with `lhs <= 100 T^2`, or `None` if `100 T^2` overflows `u128`.
fn least_threshold(lhs: u128) -> Option<u128> {
    let mut t = isqrt(ceil_div(lhs, 100));
    let mut ok = true;
    let mut done = false;
    while ok && !done {
        let rhs_opt = match 100u128.checked_mul(t) {
            Some(v) => v.checked_mul(t),
            None => None,
        };
        match rhs_opt {
            Some(rhs) => {
                if rhs >= lhs {
                    done = true;
                } else {
                    match t.checked_add(1) {
                        Some(next) => t = next,
                        None => ok = false,
                    }
                }
            }
            None => ok = false,
        }
    }
    done = false;
    while ok && t > 0 && !done {
        let prev = t - 1;
        let rhs_opt = match 100u128.checked_mul(prev) {
            Some(v) => v.checked_mul(prev),
            None => None,
        };
        match rhs_opt {
            Some(rhs) => {
                if rhs < lhs {
                    done = true;
                } else {
                    t = prev;
                }
            }
            None => ok = false,
        }
    }
    if ok {
        Some(t)
    } else {
        None
    }
}

/// The model configuration of `AIR-LEAN-INTERFACE.md` section 4:
/// `dO = 2^n`, `N₀ = 2^(n+b)`, `N₁ = N₀/4`, `N₂ = N₁/4`, `d₁ = 2^n/4 - 1`,
/// `d₂ = 2^n/16 - 1`, `dF = 6`, `f = n - 4`; `T₀` least with
/// `121 dO N₀ <= 100 T₀²`, `T₂ = ceil(T₀/16)`, `T₁ = 4 T₂`;
/// `Kᵢ = ceil(1331 Dᵢ Nᵢ² / (3 dᵢ))` with `D₀ = 1`, `D₁ = D₂ = 3`, `d₀ = dO`;
/// `L = floor(N₀ (T₀ - dO) / (T₀² - N₀ dO))`.
/// `None` when `n < 4`, `n + b > 60`, any intermediate overflows `u128`
/// (which occurs at `n + b >= 59`), or the list-bound denominator is not positive.
pub fn derive(p: &Params) -> Option<ModelConfig> {
    let n = p.n as u128;
    let lb = p.n.checked_add(p.log_blowup)?;
    if p.n < 4 || lb > 60 || lb < 4 {
        return None;
    }
    let d_o = 1u128.checked_shl(p.n)?;
    let n0 = 1u128.checked_shl(lb)?;
    let n1 = n0 / 4;
    let n2 = n1 / 4;
    let d1 = d_o / 4 - 1;
    let d2 = d_o / 16 - 1;
    let rhs0 = 121u128.checked_mul(d_o)?.checked_mul(n0)?;
    let t0 = least_threshold(rhs0)?;
    let t2 = ceil_div(t0, 16);
    let t1 = 4u128.checked_mul(t2)?;
    let k0_num = 1331u128.checked_mul(n0)?.checked_mul(n0)?;
    let k0_den = 3u128.checked_mul(d_o)?;
    let k0 = ceil_div(k0_num, k0_den);
    let k1_num = (1331u128 * 3).checked_mul(n1)?.checked_mul(n1)?;
    let k1_den = 3u128.checked_mul(d1)?;
    let k1 = ceil_div(k1_num, k1_den);
    let k2_num = (1331u128 * 3).checked_mul(n2)?.checked_mul(n2)?;
    let k2_den = 3u128.checked_mul(d2)?;
    let k2 = ceil_div(k2_num, k2_den);
    let t0_sq = t0.checked_mul(t0)?;
    let n0_do = n0.checked_mul(d_o)?;
    if t0_sq <= n0_do {
        return None;
    }
    let l_num = n0.checked_mul(t0.saturating_sub(d_o))?;
    let l = l_num / (t0_sq - n0_do);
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
/// Returns `false` if any intermediate overflows `u128`.
pub fn wf(c: &ModelConfig) -> bool {
    wf_checked(c).unwrap_or(false)
}

fn wf_checked(c: &ModelConfig) -> Option<bool> {
    let pow_n = if c.n < 128 { 1u128 << (c.n as u32) } else { return Some(false); };
    let t0_sq = c.t0.checked_mul(c.t0)?;
    let n0_do = c.n0.checked_mul(c.d_o)?;
    let ok = c.lanes >= 1
        && c.cols >= 1
        && c.q >= 1
        && c.d_o == pow_n
        && c.n0 == 4u128.checked_mul(c.n1)?
        && c.d_o == 4u128.checked_mul(c.d1.checked_add(1)?)?
        && c.n1 == 4u128.checked_mul(c.n2)?
        && c.d1.checked_add(1)? == 4u128.checked_mul(c.d2.checked_add(1)?)?
        && 4u128.checked_mul(c.t2)? <= c.t1
        && c.t0 <= 4u128.checked_mul(c.t1)?
        && 1 <= c.d_o
        && c.d_o <= c.n0.saturating_sub(2)
        && 121u128.checked_mul(c.d_o)?.checked_mul(c.n0)? <= 100u128.checked_mul(t0_sq)?
        && 1331u128.checked_mul(c.n0)?.checked_mul(c.n0)? <= 3u128.checked_mul(c.d_o)?.checked_mul(c.k0)?
        && 1 <= c.d1
        && c.d1 <= c.n1.saturating_sub(2)
        && 121u128.checked_mul(c.d1)?.checked_mul(c.n1)? <= 100u128.checked_mul(c.t1)?.checked_mul(c.t1)?
        && (1331u128 * 3).checked_mul(c.n1)?.checked_mul(c.n1)? <= 3u128.checked_mul(c.d1)?.checked_mul(c.k1)?
        && 1 <= c.d2
        && c.d2 <= c.n2.saturating_sub(2)
        && 121u128.checked_mul(c.d2)?.checked_mul(c.n2)? <= 100u128.checked_mul(c.t2)?.checked_mul(c.t2)?
        && (1331u128 * 3).checked_mul(c.n2)?.checked_mul(c.n2)? <= 3u128.checked_mul(c.d2)?.checked_mul(c.k2)?
        && 4 <= c.n
        && c.base.checked_add(2)? <= c.cols
        && c.d_o <= c.t0
        && n0_do < t0_sq
        && c.n0.checked_mul(c.t0.saturating_sub(c.d_o))? / (t0_sq - n0_do) <= c.l;
    Some(ok)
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
        b.0[1] = (x >> 64u32) as u64;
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
            carry = t >> 64u32;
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
        carry = t >> 64u32;
        i += 1;
    }
    carry == 0
}

fn shl_fits(a: &Big, s: u32) -> bool {
    let w = (s / 64) as usize;
    let r = s % 64;
    if w >= LIMBS {
        let mut zero = true;
        let mut i = 0usize;
        while i < LIMBS {
            if a.0[i] != 0 {
                zero = false;
            }
            i += 1;
        }
        return zero;
    }
    let mut ok = true;
    let mut i = LIMBS - w;
    while i < LIMBS {
        if a.0[i] != 0 {
            ok = false;
        }
        i += 1;
    }
    if !ok {
        return false;
    }
    if r != 0 && a.0[LIMBS - w - 1] >> (64u32 - r) != 0 {
        return false;
    }
    true
}

#[inline(never)]
fn shl_assign(a: &mut Big, s: u32) -> bool {
    let w = (s / 64) as usize;
    let r = s % 64;
    if w >= LIMBS {
        return shl_fits(a, s);
    }
    if !shl_fits(a, s) {
        return false;
    }
    let mut out = Big::ZERO;
    let mut i = LIMBS;
    while i > w {
        i -= 1;
        let src = i - w;
        let mut v = a.0[src] << r;
        if r != 0 && src > 0 {
            v |= a.0[src - 1] >> (64u32 - r);
        }
        out.0[i] = v;
    }
    *a = out;
    true
}

#[inline(never)]
fn mul_u128_assign(a: &mut Big, x: u128) -> bool {
    let b = Big::from(x);
    mul_assign(a, &b)
}

#[inline(never)]
fn pow_u128_assign(out: &mut Big, base: u128, e: u128) -> bool {
    let b = Big::from(base);
    pow_assign(out, &b, e)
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
/// with `Config.withM31`). False if any `u128` coefficient or 3072-bit
/// intermediate overflows.
pub fn upper_le_pow2(c: &ModelConfig, e: u32) -> bool {
    upper_le_pow2_checked(c, e).unwrap_or(false)
}

fn upper_le_pow2_checked(c: &ModelConfig, e: u32) -> Option<bool> {
    let l = c.l;
    // Coefficient of a = A/D.
    let claims = c.openings.checked_add(c.k)?;
    let s_a_inner = c.lanes.saturating_sub(1)
        .checked_add(c.n)?
        .checked_add(c.helpers)?
        .checked_add(1)?
        .checked_add(c.n.checked_mul(c.d_r)?)?
        .checked_add(claims)?;
    let s_a = l
        .checked_mul(s_a_inner)?
        .checked_add(2u128.checked_mul(c.q.saturating_sub(1))?)?
        .checked_add(1)?
        .checked_add(2u128.checked_mul(c.f)?)?;
    // Coefficient of a² = b = A²/D².
    let copy_deg = c
        .links
        .checked_mul(c.d_link)?
        .checked_add(4u128.checked_mul(c.links)?)?;
    let copy_term = l.checked_mul(copy_deg)?.checked_mul(copy_deg)?;
    let c0_term = c.cols.saturating_sub(1)
        .checked_mul(c.k0)?
        .checked_add(2u128.checked_mul(l)?)?;
    let df_l = c.d_f.checked_mul(l)?;
    let c1_term = c.k1.checked_add(df_l)?;
    let c2_term = c.k2.checked_add(df_l)?;
    let s_b = copy_term
        .checked_add(c0_term)?
        .checked_add(c1_term)?
        .checked_add(c2_term)?;
    let sq = (c.log_n1 as u128).checked_mul(c.q)?;
    if sq > 4096 {
        return Some(false);
    }
    let sq = sq as u32;
    let m = if sq > 512 { sq } else { 512 };
    let m = if e > m { e } else { m };
    // E = 2^256 - p A.
    let mut big_e = Big::from(1);
    if !shl_assign(&mut big_e, 256) {
        return Some(false);
    }
    let mut pa = Big::ZERO;
    if !mul(&Big::from(P), &Big::from(ATOM_NUM), &mut pa) {
        return Some(false);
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
        return Some(false);
    }
    let atom = Big::from(ATOM_NUM);
    let mut lhs = Big::ZERO;
    let mut t = Big::ZERO;
    // S_a A E^k 2^(M-256).
    if !mul(&Big::from(s_a), &atom, &mut t) || !mul_assign(&mut t, &ek) || !shl_assign(&mut t, m - 256) || !add_assign(&mut lhs, &t) {
        return Some(false);
    }
    // S_b A² E^k 2^(M-512).
    if !mul(&Big::from(s_b), &atom, &mut t) || !mul_assign(&mut t, &atom) || !mul_assign(&mut t, &ek) || !shl_assign(&mut t, m - 512) || !add_assign(&mut lhs, &t) {
        return Some(false);
    }
    // C(L,2) dO^k A^k 2^M.
    let mut ak = Big::ZERO;
    let mut dk = Big::ZERO;
    if !pow_assign(&mut ak, &atom, c.k) || !pow_assign(&mut dk, &Big::from(c.d_o), c.k) {
        return Some(false);
    }
    let pairs = if l >= 2 {
        if l % 2 == 0 {
            (l / 2).checked_mul(l - 1)?
        } else {
            l.checked_mul((l - 1) / 2)?
        }
    } else {
        0
    };
    if !mul(&Big::from(pairs), &dk, &mut t) || !mul_assign(&mut t, &ak) || !shl_assign(&mut t, m) || !add_assign(&mut lhs, &t) {
        return Some(false);
    }
    // (T₁ - 1)^q E^k 2^(M - s q).
    if !pow_assign(&mut t, &Big::from(c.t1.saturating_sub(1)), c.q) || !mul_assign(&mut t, &ek) || !shl_assign(&mut t, m - sq) || !add_assign(&mut lhs, &t) {
        return Some(false);
    }
    // Right side E^k 2^(M - e).
    let mut rhs = ek;
    if !shl_assign(&mut rhs, m - e) {
        return Some(false);
    }
    Some(le(&lhs, &rhs))
}

/// `Config.ok128 (Config.withM31 cfg)`: `WFc`, the side conditions and
/// `upper <= 2^-128` (legacy diagnostic predicate). Named `ok128_ok` so the
/// Aeneas Lean translation does not shadow `Result.ok`; re-exported as [`ok`]
/// for Rust callers.
pub fn ok128_ok(c: &ModelConfig) -> bool {
    wf(c) && side(c) && upper_le_pow2(c, 128)
}

/// Rust-side alias for [`ok128_ok`].
pub use ok128_ok as ok;

#[derive(Clone, Copy)]
struct FitsCoeffs {
    big_s_a: u128,
    big_s_b: u128,
    pairs: u128,
    j: u128,
    sq: u32,
    m: u32,
}

#[inline(never)]
fn fits128_coeffs(
    c: &ModelConfig,
    ood_max_attempts: u32,
    query_blocks: u32,
    slot_nodes: [u32; 3],
) -> Option<FitsCoeffs> {
    let l = c.l;
    let transcript = 9u128
        .checked_mul(c.n)?
        .checked_add(2u128.checked_mul(c.cols)?)?
        .checked_add(c.k.checked_mul(ood_max_attempts as u128)?)?
        .checked_add(2u128.checked_mul(query_blocks as u128)?)?
        .checked_add(31)?;
    let merkle = (slot_nodes[0] as u128)
        .checked_add(slot_nodes[1] as u128)?
        .checked_add(slot_nodes[2] as u128)?
        .checked_add(3u128.checked_mul(c.q)?)?
        .checked_add(3u128.checked_mul(c.q.saturating_sub(1))?)?;
    let v = transcript.checked_add(merkle)?;
    let j_left = v.checked_mul(v.saturating_sub(1))? / 2;
    let j_right = v.checked_mul(v.checked_add(1)?)?;
    let j = j_left.checked_add(j_right)?;

    let claims = c.openings.checked_add(c.k)?;
    let inner = c
        .lanes
        .saturating_sub(1)
        .checked_add(c.n)?
        .checked_add(c.helpers)?
        .checked_add(1)?
        .checked_add(c.n.checked_mul(c.d_r)?)?
        .checked_add(claims)?;
    let s_a = l
        .checked_mul(inner)?
        .checked_add(2u128.checked_mul(c.q.saturating_sub(1))?)?
        .checked_add(1)?
        .checked_add(2u128.checked_mul(c.f)?)?;

    let copy_deg = c.links.checked_mul(c.d_link.checked_add(4)?)?;
    let copy_deg_sq = copy_deg.checked_mul(copy_deg)?;
    let copy_term = l.checked_mul(copy_deg_sq)?;
    let c0_term = c
        .cols
        .saturating_sub(1)
        .checked_mul(c.k0)?
        .checked_add(2u128.checked_mul(l)?)?;
    let df_l = c.d_f.checked_mul(l)?;
    let c1_term = c.k1.checked_add(df_l)?;
    let c2_term = c.k2.checked_add(df_l)?;
    let s_b = copy_term
        .checked_add(c0_term)?
        .checked_add(c1_term)?
        .checked_add(c2_term)?;

    let da_left = c
        .n
        .saturating_sub(1)
        .checked_mul(c.n)?
        .checked_mul(1u128.checked_add(c.d_r)?)?
        .checked_mul(l)?;
    let da_right = 2u128.checked_mul(c.f.saturating_sub(1))?.checked_mul(c.f)?;
    let delta_s_a = da_left.checked_add(da_right)?;
    let delta_s_b = v.checked_mul(copy_term)?;
    let big_s_a = s_a.checked_add(delta_s_a)?;
    let big_s_b = s_b.checked_add(delta_s_b)?;

    let pairs = l.checked_mul(l.saturating_sub(1))? / 2;

    let sq_u128 = (c.log_n1 as u128).checked_mul(c.q)?;
    if sq_u128 > 4096 {
        return None;
    }
    let sq = sq_u128 as u32;
    let m = if sq > 512 { sq } else { 512 };

    Some(FitsCoeffs {
        big_s_a,
        big_s_b,
        pairs,
        j,
        sq,
        m,
    })
}

#[inline(never)]
fn make_e(out: &mut Big) -> bool {
    *out = Big::from(1);
    if !shl_assign(out, 256) {
        return false;
    }
    let mut pa = Big::from(P);
    if !mul_u128_assign(&mut pa, ATOM_NUM) {
        return false;
    }
    let mut i = 0usize;
    while i < LIMBS {
        pa.0[i] = !pa.0[i];
        i += 1;
    }
    let one = Big::from(1);
    let _ = add_assign(&mut pa, &one);
    let _ = add_assign(out, &pa); // wraps to 2^256 - pA
    true
}

#[inline(never)]
fn compute_ek(k: u128, ek: &mut Big) -> bool {
    let mut big_e = Big::ZERO;
    if !make_e(&mut big_e) {
        return false;
    }
    pow_assign(ek, &big_e, k)
}

#[inline(never)]
fn add_u_a(u: &mut Big, ek: &Big, big_s_a: u128, m: u32) -> bool {
    let mut t = Big::from(big_s_a);
    if !mul_u128_assign(&mut t, ATOM_NUM)
        || !mul_assign(&mut t, ek)
        || !shl_assign(&mut t, m - 256)
        || !add_assign(u, &t)
    {
        return false;
    }
    true
}

#[inline(never)]
fn add_u_b(u: &mut Big, ek: &Big, big_s_b: u128, m: u32) -> bool {
    let mut t = Big::from(big_s_b);
    if !mul_u128_assign(&mut t, ATOM_NUM)
        || !mul_u128_assign(&mut t, ATOM_NUM)
        || !mul_assign(&mut t, ek)
        || !shl_assign(&mut t, m - 512)
        || !add_assign(u, &t)
    {
        return false;
    }
    true
}

#[inline(never)]
fn add_u_o(u: &mut Big, pairs: u128, d_o: u128, k: u128, m: u32) -> bool {
    let mut t = Big::from(pairs);
    let mut pk = Big::ZERO;
    if !pow_u128_assign(&mut pk, d_o, k)
        || !mul_assign(&mut t, &pk)
        || !pow_u128_assign(&mut pk, ATOM_NUM, k)
        || !mul_assign(&mut t, &pk)
        || !shl_assign(&mut t, m)
        || !add_assign(u, &t)
    {
        return false;
    }
    true
}

#[inline(never)]
fn add_u_q(u: &mut Big, ek: &Big, t1: u128, q: u128, m: u32, sq: u32) -> bool {
    let mut t = Big::ZERO;
    if !pow_u128_assign(&mut t, t1.saturating_sub(1), q)
        || !mul_assign(&mut t, ek)
        || !shl_assign(&mut t, m - sq)
        || !add_assign(u, &t)
    {
        return false;
    }
    true
}

#[inline(never)]
fn finish_fits128(u: &mut Big, ek: &Big, j: u128, m: u32) -> bool {
    let factor = (1u128 << 92u32) + 1;
    if !mul_u128_assign(u, factor) {
        return false;
    }
    let mut t = Big::from(j);
    if !mul_assign(&mut t, ek) || !shl_assign(&mut t, m - 164) || !add_assign(u, &t) {
        return false;
    }
    t = *ek;
    if !shl_assign(&mut t, m - 36) {
        return false;
    }
    le(u, &t)
}

#[inline(never)]
fn fits128_inner(c: &ModelConfig, coeffs: &FitsCoeffs) -> bool {
    let mut ek = Big::ZERO;
    if !compute_ek(c.k, &mut ek) || !shl_fits(&ek, coeffs.m) {
        return false;
    }
    let mut u = Big::ZERO;
    if !add_u_a(&mut u, &ek, coeffs.big_s_a, coeffs.m)
        || !add_u_b(&mut u, &ek, coeffs.big_s_b, coeffs.m)
        || !add_u_o(&mut u, coeffs.pairs, c.d_o, c.k, coeffs.m)
        || !add_u_q(&mut u, &ek, c.t1, c.q, coeffs.m, coeffs.sq)
    {
        return false;
    }
    finish_fits128(&mut u, &ek, coeffs.j, coeffs.m)
}

/// Exact integer registration inequality for one submission (`fits128Int` of
/// `StarkGen/FiatShamir/Discharge/FitsInteger.lean`):
/// `(2^92 + 1) * U + j * (W >> 164) <= W >> 36`, charging every masked-round
/// repetition and every transcript/Merkle hash call `V`.
/// Returns `false` if any `u128` coefficient, shift, or 3072-bit intermediate
/// overflows.
pub fn fits128(
    c: &ModelConfig,
    ood_max_attempts: u32,
    query_blocks: u32,
    slot_nodes: [u32; 3],
) -> bool {
    match fits128_coeffs(c, ood_max_attempts, query_blocks, slot_nodes) {
        Some(coeffs) => fits128_inner(c, &coeffs),
        None => false,
    }
}

/// Full registration predicate on a derived [`ModelConfig`]: `WF`, `side`, and
/// [`fits128`].
pub fn fits128_ok(
    c: &ModelConfig,
    ood_max_attempts: u32,
    query_blocks: u32,
    slot_nodes: [u32; 3],
) -> bool {
    wf(c)
        && 6 <= c.d_f
        && c.n >= 4
        && c.f == c.n - 4
        && side(c)
        && fits128(c, ood_max_attempts, query_blocks, slot_nodes)
}

/// Largest `e` in `0..=512` with `upper cfg <= 2^-e` (0 if `upper > 1`;
/// legacy diagnostic over `upper_le_pow2`).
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

#[cfg(test)]
mod tests {
    use super::*;

    fn big_max() -> Big {
        Big([u64::MAX; LIMBS])
    }

    fn big_sub_u64(a: Big, sub: u64) -> Big {
        let mut out = a;
        let mut borrow = sub as u128;
        let mut i = 0usize;
        while i < LIMBS && borrow != 0 {
            let v = out.0[i] as u128;
            if v >= borrow {
                out.0[i] = (v - borrow) as u64;
                borrow = 0;
            } else {
                out.0[i] = ((1u128 << 64) + v - borrow) as u64;
                borrow = 1;
            }
            i += 1;
        }
        assert_eq!(borrow, 0);
        out
    }

    fn big_add_u64_exact(a: Big, add: u64) -> Big {
        let mut out = a;
        assert!(add_assign(&mut out, &Big::from(add as u128)));
        out
    }

    fn big_div_u64(a: Big, d: u64) -> Big {
        let mut out = Big::ZERO;
        let mut rem = 0u128;
        let mut i = LIMBS;
        while i > 0 {
            i -= 1;
            let cur = (rem << 64) | (a.0[i] as u128);
            out.0[i] = (cur / (d as u128)) as u64;
            rem = cur % (d as u128);
        }
        out
    }

    fn big_shr(a: Big, s: u32) -> Big {
        let w = (s / 64) as usize;
        let r = s % 64;
        let mut out = Big::ZERO;
        let mut i = 0usize;
        while i + w < LIMBS {
            let mut v = a.0[i + w] >> r;
            if r != 0 && i + w + 1 < LIMBS {
                v |= a.0[i + w + 1] << (64u32 - r);
            }
            out.0[i] = v;
            i += 1;
        }
        out
    }

    /// Exact integer square root of `2^3072 - 1` = `2^1536 - 1` (24 limbs of `u64::MAX`).
    fn big_isqrt_max() -> Big {
        let mut out = Big::ZERO;
        let mut i = 0usize;
        while i < LIMBS / 2 {
            out.0[i] = u64::MAX;
            i += 1;
        }
        out
    }

    #[test]
    fn big_3072_overflow_guards_exact_boundaries() {
        let max = big_max();
        let one = Big::from(1);
        let three = Big::from(3);

        // Addition: last fitting `(2^3072 - 2) + 1`, first overflowing `(2^3072 - 1) + 1`.
        let mut last_add = big_sub_u64(max, 1);
        assert!(add_assign(&mut last_add, &one));
        assert_eq!(last_add.0, max.0);
        let mut ovf_add = max;
        assert!(!add_assign(&mut ovf_add, &one));

        // Multiplication by 3: last fitting `floor((2^3072 - 1)/3)`, first overflowing `+ 1`.
        let last_mul = big_div_u64(max, 3);
        let mut prod = Big::ZERO;
        assert!(mul(&last_mul, &three, &mut prod));
        let ovf_mul = big_add_u64_exact(last_mul, 1);
        assert!(!mul(&ovf_mul, &three, &mut prod));

        // Left shift by 7: last fitting `(2^3072 >> 7) - 1`, first overflowing `+ 1`.
        let last_shl = big_shr(max, 7);
        assert!(shl_fits(&last_shl, 7));
        let mut shl_ok = last_shl;
        assert!(shl_assign(&mut shl_ok, 7));
        let ovf_shl = big_add_u64_exact(last_shl, 1);
        assert!(!shl_fits(&ovf_shl, 7));
        let mut shl_bad = ovf_shl;
        assert!(!shl_assign(&mut shl_bad, 7));

        // Left shift by >= 3072: zero succeeds, nonzero rejects.
        let mut z = Big::ZERO;
        assert!(shl_fits(&z, 3072));
        assert!(shl_assign(&mut z, 3072));
        let mut nz = Big::from(1);
        assert!(!shl_fits(&nz, 3072));
        assert!(!shl_assign(&mut nz, 3072));

        // Squaring: last fitting `2^1536 - 1`, first overflowing `2^1536`.
        let last_sq = big_isqrt_max();
        let mut sq = Big::ZERO;
        assert!(mul(&last_sq, &last_sq, &mut sq));
        let ovf_sq = big_add_u64_exact(last_sq, 1);
        assert!(!mul(&ovf_sq, &ovf_sq, &mut sq));

        // Exponentiation: `2^3071` fits, `2^3072` overflows.
        let mut pow_out = Big::ZERO;
        assert!(pow_assign(&mut pow_out, &Big::from(2), 3071));
        assert!(!pow_assign(&mut pow_out, &Big::from(2), 3072));
    }
}
