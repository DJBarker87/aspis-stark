//! Independent pre-release review A, Step 2:
//! Exhaustive edge search and independent exact-rational verification of `ok128`,
//! plus integer-arithmetic boundary tests for `ok128::{derive, wf, side, upper_le_pow2, ok}`.

use solmath_stark::ok128::{self, ModelConfig, Params, ATOM_NUM, P};
use std::panic::catch_unwind;

/// Minimal independent arbitrary-precision unsigned integer (base 2^32 limbs, little-endian)
/// so the independent check shares no code with `ok128::Big`.
#[derive(Clone, Debug, PartialEq, Eq)]
struct BigUint(Vec<u32>);

impl BigUint {
    fn zero() -> Self {
        Self(Vec::new())
    }
    fn from_u128(mut v: u128) -> Self {
        let mut d = Vec::new();
        while v > 0 {
            d.push(v as u32);
            v >>= 32;
        }
        Self(d)
    }
    fn trim(&mut self) {
        while self.0.last() == Some(&0) {
            self.0.pop();
        }
    }
    fn is_zero(&self) -> bool {
        self.0.is_empty()
    }
    fn add(&self, rhs: &Self) -> Self {
        let n = self.0.len().max(rhs.0.len());
        let mut out = Vec::with_capacity(n + 1);
        let mut carry = 0u64;
        for i in 0..n {
            let a = *self.0.get(i).unwrap_or(&0) as u64;
            let b = *rhs.0.get(i).unwrap_or(&0) as u64;
            let s = a + b + carry;
            out.push(s as u32);
            carry = s >> 32;
        }
        if carry > 0 {
            out.push(carry as u32);
        }
        Self(out)
    }
    fn sub(&self, rhs: &Self) -> Self {
        assert!(self.cmp_val(rhs) != core::cmp::Ordering::Less);
        let mut out = Vec::with_capacity(self.0.len());
        let mut borrow = 0i64;
        for i in 0..self.0.len() {
            let a = self.0[i] as i64;
            let b = *rhs.0.get(i).unwrap_or(&0) as i64;
            let mut d = a - b - borrow;
            if d < 0 {
                d += 1i64 << 32;
                borrow = 1;
            } else {
                borrow = 0;
            }
            out.push(d as u32);
        }
        assert_eq!(borrow, 0);
        let mut r = Self(out);
        r.trim();
        r
    }
    fn mul(&self, rhs: &Self) -> Self {
        if self.is_zero() || rhs.is_zero() {
            return Self::zero();
        }
        let mut out = vec![0u32; self.0.len() + rhs.0.len()];
        for (i, &a) in self.0.iter().enumerate() {
            let mut carry = 0u64;
            for (j, &b) in rhs.0.iter().enumerate() {
                let prod = a as u64 * b as u64 + out[i + j] as u64 + carry;
                out[i + j] = prod as u32;
                carry = prod >> 32;
            }
            out[i + rhs.0.len()] = carry as u32;
        }
        let mut r = Self(out);
        r.trim();
        r
    }
    fn pow(&self, mut exp: u32) -> Self {
        let mut base = self.clone();
        let mut acc = Self::from_u128(1);
        while exp > 0 {
            if exp & 1 == 1 {
                acc = acc.mul(&base);
            }
            exp >>= 1;
            if exp > 0 {
                base = base.mul(&base);
            }
        }
        acc
    }
    fn shl(&self, bits: u32) -> Self {
        if self.is_zero() || bits == 0 {
            return self.clone();
        }
        let words = (bits / 32) as usize;
        let rem = bits % 32;
        let mut out = vec![0u32; words + self.0.len() + 1];
        let mut carry = 0u64;
        for (i, &w) in self.0.iter().enumerate() {
            let v = ((w as u64) << rem) | carry;
            out[words + i] = v as u32;
            carry = v >> 32;
        }
        if carry > 0 {
            out[words + self.0.len()] = carry as u32;
        }
        let mut r = Self(out);
        r.trim();
        r
    }
    fn cmp_val(&self, rhs: &Self) -> core::cmp::Ordering {
        if self.0.len() != rhs.0.len() {
            return self.0.len().cmp(&rhs.0.len());
        }
        for i in (0..self.0.len()).rev() {
            if self.0[i] != rhs.0[i] {
                return self.0[i].cmp(&rhs.0[i]);
            }
        }
        core::cmp::Ordering::Equal
    }
}

/// Independent exact evaluation of Lean `Config.Ok128 (Config.withM31 cfg)`
/// using unbounded `BigUint` rational arithmetic (no 3072-bit cap, no u128 overflow).
///
/// Checks `upper <= 2^-128` where `upper` is the sum of the 15 `rowUpper` charges
/// in `proofs/v2/starkgen/StarkGen/Registration.lean` with:
/// - `a = ceil(2^256 / p^5) / 2^256`
/// - `b = a^2`
/// - `c = a / (1 - p * a)`
fn independent_ok128(c: &ModelConfig) -> bool {
    // 1. Check exact WFc conditions (including dF >= 6 and f == n - 4).
    if c.lanes < 1 || c.cols < 1 || c.q < 1 || c.n < 4 || c.n >= 64 {
        return false;
    }
    if c.d_o != (1u128 << c.n) {
        return false;
    }
    if c.n0 != 4 * c.n1 || c.d_o != 4 * (c.d1 + 1) {
        return false;
    }
    if c.n1 != 4 * c.n2 || c.d1 + 1 != 4 * (c.d2 + 1) {
        return false;
    }
    if 4 * c.t2 > c.t1 || c.t0 > 4 * c.t1 {
        return false;
    }
    if c.d_o < 1 || c.d_o > c.n0.saturating_sub(2) {
        return false;
    }
    if c.d1 < 1 || c.d1 > c.n1.saturating_sub(2) {
        return false;
    }
    if c.d2 < 1 || c.d2 > c.n2.saturating_sub(2) {
        return false;
    }
    let bu = BigUint::from_u128;
    let le = |a: &BigUint, b: &BigUint| a.cmp_val(b) != core::cmp::Ordering::Greater;
    if !le(&bu(121).mul(&bu(c.d_o)).mul(&bu(c.n0)), &bu(100).mul(&bu(c.t0)).mul(&bu(c.t0))) {
        return false;
    }
    if !le(&bu(1331).mul(&bu(c.n0)).mul(&bu(c.n0)), &bu(3).mul(&bu(c.d_o)).mul(&bu(c.k0))) {
        return false;
    }
    if !le(&bu(121).mul(&bu(c.d1)).mul(&bu(c.n1)), &bu(100).mul(&bu(c.t1)).mul(&bu(c.t1))) {
        return false;
    }
    if !le(&bu(1331 * 3).mul(&bu(c.n1)).mul(&bu(c.n1)), &bu(3).mul(&bu(c.d1)).mul(&bu(c.k1))) {
        return false;
    }
    if !le(&bu(121).mul(&bu(c.d2)).mul(&bu(c.n2)), &bu(100).mul(&bu(c.t2)).mul(&bu(c.t2))) {
        return false;
    }
    if !le(&bu(1331 * 3).mul(&bu(c.n2)).mul(&bu(c.n2)), &bu(3).mul(&bu(c.d2)).mul(&bu(c.k2))) {
        return false;
    }
    if c.base + 2 > c.cols || c.d_f < 6 || c.f != c.n - 4 {
        return false;
    }
    if c.d_o > c.t0 {
        return false;
    }
    let t0_sq = bu(c.t0).mul(&bu(c.t0));
    let n0_do = bu(c.n0).mul(&bu(c.d_o));
    if t0_sq.cmp_val(&n0_do) != core::cmp::Ordering::Greater {
        return false;
    }
    let denom = t0_sq.sub(&n0_do);
    let numer = bu(c.n0).mul(&bu(c.t0 - c.d_o));
    // floor(numer / denom) <= L  <=>  numer < (L + 1) * denom
    if !(numer.cmp_val(&bu(c.l + 1).mul(&denom)) == core::cmp::Ordering::Less) {
        return false;
    }

    // 2. Side conditions of queryCharge_le.
    let tm1 = c.t1.saturating_sub(1);
    if tm1 > c.n1 || c.q > tm1 || c.n1 == 0 {
        return false;
    }

    // 3. Verify ATOM_NUM = ceil(2^256 / p^5) independently.
    let p5 = bu(P).pow(5);
    let two256 = bu(1).shl(256);
    assert!(le(&two256, &bu(ATOM_NUM).mul(&p5)));
    assert!(!le(&two256, &bu(ATOM_NUM - 1).mul(&p5)));

    // 4. Exact rational comparison of upper <= 2^-128 using common denominator
    //    D_common = 2^M * E^k where E = 2^256 - p * A, M = max(512, log_n1 * q, 128).
    let a_num = bu(ATOM_NUM);
    let e_den = two256.sub(&bu(P).mul(&a_num));
    let ek = e_den.pow(c.k as u32);
    let sq = c.log_n1 * c.q as u32;
    let m = 512u32.max(sq).max(128);

    // Sum each of the 15 charges separately (mirroring Config.lean term by term).
    let copy_deg = bu(c.links).mul(&bu(c.d_link)).add(&bu(4).mul(&bu(c.links)));
    let claims = c.openings + c.k;

    // Group A (factor A / 2^256):
    let term_theta = bu(c.lanes - 1).mul(&bu(c.l));
    let term_eq = bu(c.n).mul(&bu(c.l));
    let term_mu = bu(c.helpers).mul(&bu(c.l));
    let term_eta = bu(c.l);
    let term_masked = bu(c.n).mul(&bu(c.d_r)).mul(&bu(c.l));
    let term_kappa = bu(claims).mul(&bu(c.l));
    let term_res = bu(2).mul(&bu(c.q - 1));
    let term_fbatch = bu(1);
    let term_frounds = bu(2).mul(&bu(c.f));
    let s_a = term_theta
        .add(&term_eq)
        .add(&term_mu)
        .add(&term_eta)
        .add(&term_masked)
        .add(&term_kappa)
        .add(&term_res)
        .add(&term_fbatch)
        .add(&term_frounds);
    let lhs_a = s_a.mul(&a_num).mul(&ek).shl(m - 256);

    // Group B (factor A^2 / 2^512):
    let term_copy = bu(c.l).mul(&copy_deg).mul(&copy_deg);
    let term_abatch = bu(c.cols - 1).mul(&bu(c.k0)).add(&bu(2).mul(&bu(c.l)));
    let term_fold0 = bu(c.k1).add(&bu(c.d_f).mul(&bu(c.l)));
    let term_fold1 = bu(c.k2).add(&bu(c.d_f).mul(&bu(c.l)));
    let s_b = term_copy.add(&term_abatch).add(&term_fold0).add(&term_fold1);
    let lhs_b = s_b.mul(&a_num).mul(&a_num).mul(&ek).shl(m - 512);

    // Group OOD: C(L, 2) * dO^k * A^k / E^k
    let pairs = if c.l >= 2 { c.l * (c.l - 1) / 2 } else { 0 };
    let lhs_ood = bu(pairs)
        .mul(&bu(c.d_o).pow(c.k as u32))
        .mul(&a_num.pow(c.k as u32))
        .shl(m);

    // Group Queries: (T1 - 1)^q / N1^q
    assert_eq!(c.n1, 1u128 << c.log_n1);
    let lhs_q = bu(tm1).pow(c.q as u32).mul(&ek).shl(m - sq);

    let lhs = lhs_a.add(&lhs_b).add(&lhs_ood).add(&lhs_q);
    let rhs = ek.shl(m - 128);
    le(&lhs, &rhs)
}

#[test]
fn exhaustive_valid_air_parameter_space_matches_independent_rational() {
    let mut checked = 0usize;
    let mut passed = 0usize;

    // Sweep every legal (n, log_blowup) in the AIR format (n even in 8..=20, b >= 1, n + b <= 28).
    for n in (8u32..=20).step_by(2) {
        for b in 1u32..=(28 - n) {
            // Test both minimal circuit counts and maximal AIR format limits across OOD counts 1..=4.
            let count_profiles = [
                // (d_r, cols, base, lanes, helpers, links, link_degree, openings)
                (2u32, 3u32, 1u32, 1u32, 0u32, 0u32, 0u32, 2u32),
                (27, 30, 27, 33, 4, 139, 24, 4),
                (255, 255, 253, 1024, 64, 4096, 64, 5),
                (255, 255, 253, 1024, 64, 16384, 64, 5),
            ];
            for &(d_r, cols, base, lanes, helpers, links, link_degree, openings) in &count_profiles {
                for ood_points in 1u32..=4 {
                    // Binary search for the transition query count q* in 1..=64.
                    let make = |q: u32| Params {
                        n,
                        log_blowup: b,
                        queries: q,
                        sumcheck_degree: d_r,
                        cols,
                        base,
                        lanes,
                        helpers,
                        links,
                        link_degree,
                        openings,
                        ood_points,
                    };
                    let mut lo = 1u32;
                    let mut hi = 64u32;
                    while lo < hi {
                        let mid = (lo + hi) / 2;
                        let c = ok128::derive(&make(mid)).expect("valid AIR geometry derives");
                        if ok128::ok(&c) {
                            hi = mid;
                        } else {
                            lo = mid + 1;
                        }
                    }
                    // Check edge queries: 1, lo-1, lo, lo+1, 64.
                    let mut qs = vec![1, lo, 64];
                    if lo > 1 {
                        qs.push(lo - 1);
                    }
                    if lo < 64 {
                        qs.push(lo + 1);
                    }
                    qs.sort_unstable();
                    qs.dedup();
                    for q in qs {
                        let p = make(q);
                        let c = ok128::derive(&p).expect("derive");
                        let rust_ok = ok128::ok(&c);
                        let indep_ok = independent_ok128(&c);
                        assert_eq!(
                            rust_ok, indep_ok,
                            "DISAGREEMENT at n={n} b={b} q={q} ood={ood_points} d_r={d_r} cols={cols} links={links}: rust={rust_ok} indep={indep_ok}"
                        );
                        checked += 1;
                        if rust_ok {
                            passed += 1;
                        }
                    }
                }
            }
        }
    }
    assert!(checked > 5000, "checked {checked} parameter edge points");
    assert!(passed > 0);
}

#[test]
fn ood_one_point_tight_boundary() {
    // At ood_points = 1, OOD charge is C(L, 2) * 2^n * c.
    // For n = 8, b = 15: L = 943, C(943,2) = 444153, dO = 256, C(L,2)*dO ~ 1.137e8 ~ 2^26.76.
    // c ~ 2^-155, so OOD charge alone is ~ 2^-128.24 (just under 2^-128!).
    // For n = 8, b = 16: L = 1336, C(1336,2)*256 ~ 2^27.77 -> OOD charge alone exceeds 2^-128!
    let mut p = Params {
        n: 8,
        log_blowup: 15,
        queries: 64,
        sumcheck_degree: 2,
        cols: 3,
        base: 1,
        lanes: 1,
        helpers: 0,
        links: 0,
        link_degree: 0,
        openings: 2,
        ood_points: 1,
    };
    let c15 = ok128::derive(&p).unwrap();
    assert!(ok128::ok(&c15));
    assert!(independent_ok128(&c15));

    p.log_blowup = 16;
    let c16 = ok128::derive(&p).unwrap();
    assert!(!ok128::ok(&c16), "n=8, b=16, ood=1 must exceed 2^-128");
    assert!(!independent_ok128(&c16));

    // For n = 10, b = 14: L = 667, C(667,2)*1024 ~ 2^27.75 -> OOD charge alone exceeds 2^-128!
    p.n = 10;
    p.log_blowup = 14;
    let c10_14 = ok128::derive(&p).unwrap();
    assert!(!ok128::ok(&c10_14));
    assert!(!independent_ok128(&c10_14));
}

#[test]
fn finding_ok128_integer_overflow_within_documented_derive_domain() {
    // Regression test for A1: `ok128::derive` and `ok128::upper_le_pow2` use checked
    // arithmetic and return `None` / `false` rather than panicking or wrapping.
    let p_lb59 = Params {
        n: 10,
        log_blowup: 49, // lb = 59: 1331 * n0 * n0 > u128::MAX
        queries: 21,
        sumcheck_degree: 27,
        cols: 30,
        base: 27,
        lanes: 33,
        helpers: 4,
        links: 133,
        link_degree: 24,
        openings: 4,
        ood_points: 3,
    };
    let res59 = catch_unwind(|| ok128::derive(&p_lb59));
    assert_eq!(res59.expect("no panic at lb=59"), None);

    let p_lb60 = Params { log_blowup: 50, ..p_lb59 };
    assert_eq!(ok128::derive(&p_lb60), None);

    // Checked `p.n + p.log_blowup` in `u32`.
    let p_u32_ovf = Params { log_blowup: u32::MAX, ..p_lb59 };
    let res_u32 = catch_unwind(|| ok128::derive(&p_u32_ovf));
    assert_eq!(res_u32.expect("no panic on u32 overflow"), None);

    // At `lb = 58` (`n = 4, b = 54`), `ok128::derive` succeeds, producing
    // `k0 = ceil(1331 * 2^116 / 48) > 2^120`, and `(cols - 1) * k0` overflows `u128`
    // for `cols = 255`: `upper_le_pow2` and `ok` must return `false` without panicking.
    let p_lb58 = Params {
        n: 4,
        log_blowup: 54, // lb = 58
        cols: 255,
        base: 253,
        ..p_lb59
    };
    let c58 = ok128::derive(&p_lb58).expect("lb=58 derives without overflow");
    let res_sb = catch_unwind(|| ok128::upper_le_pow2(&c58, 128));
    assert_eq!(res_sb.expect("no panic in upper_le_pow2 at lb=58"), false);
    assert!(!ok128::ok(&c58));
    let res_fits = catch_unwind(|| ok128::fits128(&c58, 16, 8, [347, 347, 347]));
    assert_eq!(res_fits.expect("no panic in fits128 at lb=58"), false);
    assert!(!ok128::fits128_ok(&c58, 16, 8, [347, 347, 347]));
}

fn independent_fits128(
    c: &ModelConfig,
    ood_max_attempts: u32,
    query_blocks: u32,
    slot_nodes: [u32; 3],
) -> bool {
    if !ok128::wf(c) || c.d_f < 6 || c.n < 4 || c.f != c.n - 4 || !ok128::side(c) {
        return false;
    }
    let transcript = 9 * c.n
        + 2 * c.cols
        + c.k * (ood_max_attempts as u128)
        + 2 * (query_blocks as u128)
        + 31;
    let merkle = (slot_nodes[0] as u128)
        + (slot_nodes[1] as u128)
        + (slot_nodes[2] as u128)
        + 3 * c.q
        + 3 * c.q.saturating_sub(1);
    let v = transcript + merkle;
    let j = v * v.saturating_sub(1) / 2 + v * (v + 1);
    let l = c.l;
    let claims = c.openings + c.k;
    let inner = c.lanes.saturating_sub(1) + c.n + c.helpers + 1 + c.n * c.d_r + claims;
    let s_a = l * inner + 2 * c.q.saturating_sub(1) + 1 + 2 * c.f;
    let copy_deg = c.links * (c.d_link + 4);
    let copy_term = l * copy_deg * copy_deg;
    let df_l = c.d_f * l;
    let s_b = copy_term
        + c.cols.saturating_sub(1) * c.k0
        + 2 * l
        + (c.k1 + df_l)
        + (c.k2 + df_l);
    let delta_s_a = c.n.saturating_sub(1) * c.n * (1 + c.d_r) * l + 2 * c.f.saturating_sub(1) * c.f;
    let delta_s_b = v * copy_term;
    let big_s_a = s_a + delta_s_a;
    let big_s_b = s_b + delta_s_b;
    let pairs = l * l.saturating_sub(1) / 2;
    let sq = (c.log_n1 as u128) * c.q;
    if sq > 4096 {
        return false;
    }
    let sq = sq as u32;
    let m = sq.max(512);

    let d = BigUint::from_u128(1).shl(256);
    let pa = BigUint::from_u128(P).mul(&BigUint::from_u128(ATOM_NUM));
    let big_e = d.sub(&pa);
    let ek = big_e.pow(c.k as u32);
    let a = BigUint::from_u128(ATOM_NUM);

    let u_a = BigUint::from_u128(big_s_a).mul(&a).mul(&ek).shl(m - 256);
    let u_b = BigUint::from_u128(big_s_b).mul(&a).mul(&a).mul(&ek).shl(m - 512);
    let u_o = BigUint::from_u128(pairs)
        .mul(&BigUint::from_u128(c.d_o).pow(c.k as u32))
        .mul(&a.pow(c.k as u32))
        .shl(m);
    let u_q = BigUint::from_u128(c.t1.saturating_sub(1))
        .pow(c.q as u32)
        .mul(&ek)
        .shl(m - sq);
    let u = u_a.add(&u_b).add(&u_o).add(&u_q);
    let factor = BigUint::from_u128((1u128 << 92) + 1);
    let first = factor.mul(&u);
    let second = BigUint::from_u128(j).mul(&ek).shl(m - 164);
    let lhs = first.add(&second);
    let rhs = ek.shl(m - 36);
    lhs.cmp_val(&rhs) != core::cmp::Ordering::Greater
}

#[test]
fn fits128_matches_independent_bigint_across_geometries() {
    let cases: [(u32, u32, u32, u32, u32, u32, u32, [u32; 3]); 10] = [
        (10, 13, 21, 27, 3, 16, 8, [347, 347, 347]),
        (8, 15, 18, 9, 1, 16, 8, [250, 250, 250]),
        (8, 20, 15, 52, 2, 1, 8, [400, 400, 400]),
        (8, 20, 15, 53, 2, 1, 8, [400, 400, 400]),
        (8, 20, 15, 255, 2, 16, 8, [400, 400, 400]),
        (10, 14, 19, 16, 2, 16, 8, [350, 350, 350]),
        (12, 13, 21, 27, 2, 16, 8, [380, 380, 380]),
        (14, 10, 27, 27, 3, 16, 8, [450, 450, 450]),
        (16, 8, 34, 60, 4, 255, 255, [65535, 65535, 65535]),
        (20, 8, 34, 255, 4, 255, 255, [65535, 65535, 65535]),
    ];
    for (n, b, q, deg, k, att, blk, slots) in cases {
        let p = Params {
            n,
            log_blowup: b,
            queries: q,
            sumcheck_degree: deg,
            cols: 30,
            base: 27,
            lanes: 33,
            helpers: 4,
            links: 139,
            link_degree: 24,
            openings: 4,
            ood_points: k,
        };
        let c = ok128::derive(&p).expect("derive");
        let got = ok128::fits128_ok(&c, att, blk, slots);
        let want = independent_fits128(&c, att, blk, slots);
        assert_eq!(got, want, "mismatch for n={n} b={b} q={q} deg={deg} k={k}");
    }
}

#[test]
fn fits128_overflow_guards_all_named_boundaries() {
    // 1. 128-bit checked arithmetic boundaries (matches `fits128_ref.py::guard_tests`).
    let max128 = u128::MAX;
    assert_eq!((max128 - 1).checked_add(1), Some(max128));
    assert_eq!(max128.checked_add(1), None);
    let last_mul3 = max128 / 3;
    assert!(last_mul3.checked_mul(3).is_some());
    assert!((last_mul3 + 1).checked_mul(3).is_none());
    let last_shl7 = max128 >> 7;
    assert!((last_shl7 << 7) <= max128);
    assert!((last_shl7 + 1).checked_mul(1u128 << 7).is_none());
    let last_sq = u64::MAX as u128; // isqrt(2^128 - 1) = 2^64 - 1
    assert!(last_sq.checked_mul(last_sq).is_some());
    assert!((last_sq + 1).checked_mul(last_sq + 1).is_none());

    // Base passing V2 configuration.
    let base_p = Params {
        n: 10,
        log_blowup: 13,
        queries: 21,
        sumcheck_degree: 27,
        cols: 30,
        base: 27,
        lanes: 33,
        helpers: 4,
        links: 139,
        link_degree: 24,
        openings: 4,
        ood_points: 3,
    };
    let good = ok128::derive(&base_p).unwrap();
    assert!(ok128::fits128(&good, 16, 8, [347, 347, 347]));
    assert!(ok128::fits128_ok(&good, 16, 8, [347, 347, 347]));

    // 2. Coefficient u128 overflow guards in `fits128`: every one returns false without panic.
    let coeff_overflow_cases: [(&str, ModelConfig, u32, u32, [u32; 3]); 17] = [
        ("transcript: 9*n", ModelConfig { n: u128::MAX / 9 + 1, ..good }, 16, 8, [0, 0, 0]),
        ("transcript: 2*cols", ModelConfig { cols: u128::MAX / 2 + 1, ..good }, 16, 8, [0, 0, 0]),
        ("transcript: k*a", ModelConfig { k: u128::MAX / 2 + 1, ..good }, 2, 8, [0, 0, 0]),
        ("merkle: 3*q", ModelConfig { q: u128::MAX / 3 + 1, ..good }, 16, 8, [0, 0, 0]),
        ("j: V*(V+1)", ModelConfig { cols: 1u128 << 64, ..good }, 16, 8, [0, 0, 0]),
        ("claims: openings+k", ModelConfig { openings: u128::MAX, k: 1, ..good }, 16, 8, [0, 0, 0]),
        ("inner: n*d_r", ModelConfig { d_r: u128::MAX / 10 + 1, ..good }, 16, 8, [0, 0, 0]),
        ("s_a: l*inner", ModelConfig { l: u128::MAX / 10 + 1, ..good }, 16, 8, [0, 0, 0]),
        ("copy_deg: d_link+4", ModelConfig { d_link: u128::MAX - 3, ..good }, 16, 8, [0, 0, 0]),
        ("copy_deg^2", ModelConfig { links: 1u128 << 64, d_link: 0, ..good }, 16, 8, [0, 0, 0]),
        ("copy_term: l*copy_deg^2", ModelConfig { l: 1u128 << 100, links: 1u128 << 16, d_link: 0, ..good }, 16, 8, [0, 0, 0]),
        ("c0_term: (cols-1)*k0", ModelConfig { cols: 2, k0: u128::MAX, ..good }, 16, 8, [0, 0, 0]),
        ("c1_term: k1+df_l", ModelConfig { k1: u128::MAX, ..good }, 16, 8, [0, 0, 0]),
        ("c2_term: k2+df_l", ModelConfig { k2: u128::MAX, ..good }, 16, 8, [0, 0, 0]),
        ("delta_s_a", ModelConfig { d_r: u128::MAX, ..good }, 16, 8, [0, 0, 0]),
        ("delta_s_b: V*copy_term", ModelConfig { l: 1, links: 1u128 << 56, d_link: 0, cols: 1u128 << 20, ..good }, 16, 8, [0, 0, 0]),
        ("pairs: l*(l-1)", ModelConfig { l: (1u128 << 64) + 1, links: 0, cols: 1, k0: 0, k1: 0, k2: 0, d_f: 0, d_r: 0, lanes: 1, helpers: 0, openings: 0, n: 1, f: 1, ..good }, 1, 1, [0, 0, 0]),
    ];
    for (name, cfg, att, blk, slots) in coeff_overflow_cases {
        let res = catch_unwind(|| ok128::fits128(&cfg, att, blk, slots));
        assert_eq!(res.expect(name), false, "overflow guard failed for {name}");
    }

    // 3. `sq > 4096` guard and `log_n1 * q` u128 overflow.
    let sq_4097 = ModelConfig { log_n1: 64, q: 65, ..good }; // 64*65 = 4160 > 4096
    assert!(!ok128::fits128(&sq_4097, 16, 8, [347, 347, 347]));
    let sq_exact_4097 = ModelConfig { log_n1: 4097, q: 1, ..good };
    assert!(!ok128::fits128(&sq_exact_4097, 16, 8, [347, 347, 347]));
    let sq_ovf = ModelConfig { log_n1: u32::MAX, q: u128::MAX, ..good };
    assert!(!ok128::fits128(&sq_ovf, 16, 8, [347, 347, 347]));

    // 4. 3072-bit overflow inside `fits128`: `W = E^k << M` overflows at k=12, M=512 (12*256+512 > 3072).
    let w_ovf = ModelConfig { k: 12, ..good };
    assert!(!ok128::fits128(&w_ovf, 16, 8, [347, 347, 347]));
    // `M = 2050` with `k = 4`: `E^4` is 1024 bits, `1024 + 2050 = 3074 > 3072` (even though `M - 36` fits).
    let w_shift_ovf = ModelConfig { k: 4, log_n1: 2050, q: 1, ..good };
    assert!(!ok128::fits128(&w_shift_ovf, 16, 8, [347, 347, 347]));
    // `U_q` 3072-bit overflow: `(t1 - 1)^q` overflows 3072 bits.
    let uq_ovf = ModelConfig { log_n1: 1, q: 200, t1: 1 << 20, ..good };
    assert!(!ok128::fits128(&uq_ovf, 16, 8, [347, 347, 347]));

    // 5. Nonpositive list denominator (`t0^2 <= n0 * d_o`) rejected by `wf` and `fits128_ok`.
    let nonpos_den = ModelConfig { t0: good.d_o, ..good };
    assert!(!ok128::wf(&nonpos_den));
    assert!(!ok128::fits128_ok(&nonpos_den, 16, 8, [347, 347, 347]));

    // 6. Narrowing conversions (`usize -> u32`) and checked `cols` / `openings` addition in `config_meta_ok128`.
    #[cfg(target_pointer_width = "64")]
    {
        use solmath_stark::{AirBinding, CircuitCounts, ConfigMeta, RowOffset, ZkLayout};
        let meta = ConfigMeta {
            log_rows: 10,
            base_cols: 27,
            c2_ext_cols: 2,
            c1_ext_cols: 1,
            p0: RowOffset::Current,
            p1: RowOffset::Next,
            p2: RowOffset::Current,
            p3: RowOffset::Current,
            num_points: 3,
            tau: [0, 1, 2, 3, 4, 0, 0, 0, 0, 0],
            pre_c2_challenges: 4,
            post_c2_challenges: 12,
            zk: Some(ZkLayout { mask_col: 29 }),
            sumcheck_degree: 27,
            log_blowup: 13,
            queries: 21,
            query_blocks: 8,
            query_draws: 64,
            ood_points: 3,
            ood_max_attempts: 16,
            slot_nodes: [347, 347, 347],
            fold_log_arity: [2, 2],
            magic: *b"ASPISAIR",
            variant: 1,
            air_binding: AirBinding::Hash([0u8; 32]),
        };
        let counts = CircuitCounts {
            lanes: 33,
            helpers: 4,
            links: 139,
            link_degree: 24,
        };
        assert!(solmath_stark::config_meta_ok128(&meta, &counts));

        let big_u = (u32::MAX as usize) + 1;
        let bad_metas = [
            ConfigMeta { queries: big_u, ..meta },
            ConfigMeta { sumcheck_degree: big_u, ..meta },
            ConfigMeta { base_cols: big_u, ..meta },
            ConfigMeta { c2_ext_cols: usize::MAX, ..meta },
            ConfigMeta { num_points: usize::MAX, ..meta },
            ConfigMeta { ood_points: big_u, ..meta },
            ConfigMeta { query_blocks: big_u, ..meta },
            ConfigMeta { slot_nodes: [big_u, 0, 0], ..meta },
            ConfigMeta { slot_nodes: [0, big_u, 0], ..meta },
            ConfigMeta { slot_nodes: [0, 0, big_u], ..meta },
        ];
        for (i, m) in bad_metas.iter().enumerate() {
            assert!(
                !solmath_stark::config_meta_ok128(m, &counts),
                "narrowing guard {i} did not reject"
            );
        }
    }
}
