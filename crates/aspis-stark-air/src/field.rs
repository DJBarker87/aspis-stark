//! Small helpers over `solmath_fields::Quintic` used by the interpreter.

pub use solmath_fields::quintic::{
    fold_m31, pack_base4, red1, red_u64, DenseDot, Prepared, Quintic, P_U32, P_U64,
};

pub type F = Quintic;

/// `k` in `M` lifted to `F`; `k < P`.
#[inline(always)]
pub fn lift(k: u32) -> F {
    Quintic([k, 0, 0, 0, 0])
}

/// `k * a` for `k < P`.
#[inline(always)]
pub fn mul_scalar(a: F, k: u32) -> F {
    let s = k as u64;
    Quintic([
        red1((a.0[0] as u64) * s),
        red1((a.0[1] as u64) * s),
        red1((a.0[2] as u64) * s),
        red1((a.0[3] as u64) * s),
        red1((a.0[4] as u64) * s),
    ])
}

/// `a + k` for `k < P`.
#[inline(always)]
pub fn add_scalar(a: F, k: u32) -> F {
    a.add_m31(k)
}

/// Reduce five raw `u64` limbs to a canonical element.
#[inline(always)]
pub fn reduce5(r: &[u64; 5]) -> F {
    Quintic([red_u64(r[0]), red_u64(r[1]), red_u64(r[2]), red_u64(r[3]), red_u64(r[4])])
}

/// Add the limbs of a canonical element into raw accumulators.
#[inline(always)]
pub fn acc_add(acc: &mut [u64; 5], x: F) {
    acc[0] += x.0[0] as u64;
    acc[1] += x.0[1] as u64;
    acc[2] += x.0[2] as u64;
    acc[3] += x.0[3] as u64;
    acc[4] += x.0[4] as u64;
}

/// Add raw product limbs into raw accumulators.
#[inline(always)]
pub fn acc_add_raw(acc: &mut [u64; 5], r: &[u64; 5]) {
    acc[0] += r[0];
    acc[1] += r[1];
    acc[2] += r[2];
    acc[3] += r[3];
    acc[4] += r[4];
}

/// `eq(z, a) = prod_j (1 - z_j - a_j + 2 z_j a_j)` over the first `n` coordinates.
pub fn eq_poly(z: &[F], a: &[F], n: usize) -> F {
    let mut acc = F::ONE;
    let mut i = 0usize;
    while i < n {
        let p = z[i].mul(a[i]);
        let term = F::ONE.sub(z[i]).sub(a[i]).add(p.add(p));
        acc = acc.mul(term);
        i += 1;
    }
    acc
}
