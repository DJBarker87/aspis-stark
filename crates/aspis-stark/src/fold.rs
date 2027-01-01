//! Query geometry, the two folds and the final sumcheck (V2 `f5w24_one_tx`),
//! generic in the column split, the query count and `log_rows`.

use crate::config::Config;
use crate::domain::{correction, doublem, fibre_point, line_node, mulm, subm, P32};
use crate::error::Error;
use crate::field::{fold_m31, red1, red_u64, DenseDot, Prepared, F, G, P_U64};
use crate::heap::filled;
use crate::layout::{Layout, FOLDED_LEAF_BYTES};
use crate::semantic::field_f;
use crate::transcript::Transcript;
use crate::weights::QUARTER;
use alloc::vec::Vec;
use crate::hash::Digest32;

pub const ROW_CLAIMS: u8 = 49;
pub const ROW_ROUND: u8 = 50;

#[inline(always)]
pub fn field_g(bytes: &[u8], i: usize) -> G {
    let b = &bytes[40 * i..40 * i + 40];
    G { lo: field_f(&b[..20], 0), hi: field_f(&b[20..40], 0) }
}

/// `f * s` for a canonical M31 scalar `s`.
#[inline(always)]
pub fn mul_u32(f: F, s: u32) -> F {
    let s = s as u64;
    F([
        red_u64(f.0[0] as u64 * s),
        red_u64(f.0[1] as u64 * s),
        red_u64(f.0[2] as u64 * s),
        red_u64(f.0[3] as u64 * s),
        red_u64(f.0[4] as u64 * s),
    ])
}

/// Checked geometry hints: per query the inverses of the fibre point coordinates, of the
/// two line nodes and of `z = 2 line_x^2 - 1`; and `z` itself.
pub struct Geometry {
    pub inverses: Vec<[u32; 5]>,
    pub line_z: Vec<u32>,
}

#[inline(never)]
pub fn checked_geometry(cfg: &Config, queries: &[u32], hints: &[u8]) -> Result<Geometry, Error> {
    let nq = cfg.queries;
    if hints.len() != nq * 20 {
        return Err(Error::Parse);
    }
    let corr = correction(cfg.log_rows + cfg.log_blowup);
    let mut inverses = filled(nq, [0u32; 5])?;
    let mut line_z = filled(nq, 0u32)?;
    let limit = 1usize << cfg.tree_levels();
    let mut index = 0;
    while index < nq {
        let row = &hints[index * 20..index * 20 + 20];
        let u = queries[index] as usize;
        if u >= limit {
            return Err(Error::Query);
        }
        let (cx, cy) = fibre_point(u, corr);
        let lx = line_node(u / 4 * 4, corr);
        let ly = line_node(u / 4 * 4 + 3, corr);
        let z = doublem(lx);
        let ds = [cx, cy, lx, ly, z];
        let mut out = [0u32; 5];
        let mut k = 0;
        while k < 5 {
            let x = u32::from_le_bytes([row[4 * k], row[4 * k + 1], row[4 * k + 2], row[4 * k + 3]]);
            if x >= P32 || mulm(x, ds[k]) != 1 {
                return Err(Error::Query);
            }
            out[k] = x;
            k += 1;
        }
        inverses[index] = out;
        line_z[index] = z;
        index += 1;
    }
    Ok(Geometry { inverses, line_z })
}

/// First-fold projections: `circle[k * nq + i]` and `line[i] = [r, r * z^-1]` with `r = w_i / 4`.
pub struct Projected {
    pub circle: Vec<F>,
    pub line: Vec<[F; 2]>,
}

#[inline(never)]
pub fn projected(w: &[F], geo: &Geometry) -> Result<Projected, Error> {
    let nq = w.len();
    let mut circle = filled(4 * nq, F::ZERO)?;
    let mut line = filled(nq, [F::ZERO; 2])?;
    let mut i = 0;
    while i < nq {
        let [ix, iy, _, _, lz] = geo.inverses[i];
        let r = mul_u32(w[i], QUARTER);
        let ixiy = mulm(ix, iy);
        circle[i] = r;
        circle[nq + i] = mul_u32(r, iy);
        circle[2 * nq + i] = mul_u32(r, ix);
        circle[3 * nq + i] = mul_u32(r, ixiy);
        line[i] = [r, mul_u32(r, lz)];
        i += 1;
    }
    Ok(Projected { circle, line })
}

#[inline(always)]
fn read_u32(b: &[u8], at: usize) -> u64 {
    let w: &[u8; 4] = b[at..at + 4].try_into().unwrap();
    u32::from_le_bytes(*w) as u64
}

/// Scratch of [`lane_vals`]: the four butterfly outputs per query (allocated once per proof).
pub type LaneScratch = [[u32; crate::config::MAX_QUERIES]; 4];

#[inline(always)]
fn mac4(s: &mut [u64; 5], c: &[F], m: &[u32]) {
    let c: &[F; 4] = c.try_into().unwrap();
    let m: &[u32; 4] = m.try_into().unwrap();
    let mut t = 0;
    while t < 4 {
        let l = c[t].0;
        let x = m[t] as u64;
        s[0] += l[0] as u64 * x;
        s[1] += l[1] as u64 * x;
        s[2] += l[2] as u64 * x;
        s[3] += l[3] as u64 * x;
        s[4] += l[4] as u64 * x;
        t += 1;
    }
}

/// One M31 lane across all queries: the four first-fold butterflies per query, contracted
/// with the projections. Products are summed four at a time before each fold
/// (`4 (P-1)^2 + (P-1) < 2^64`).
#[inline(never)]
fn lane_vals(openings: &[u8], opening: usize, nq: usize, at: usize, stride: usize, circle: &[F], ms: &mut LaneScratch) -> [F; 4] {
    let nq = if nq > crate::config::MAX_QUERIES { crate::config::MAX_QUERIES } else { nq };
    let [m0, m1, m2, m3] = ms;
    let mut i = 0;
    while i < nq {
        let base = i * opening + at;
        let q = &openings[base..base + 3 * stride + 4];
        let v0 = read_u32(q, 0);
        let v1 = read_u32(q, stride);
        let v2 = read_u32(q, 2 * stride);
        let v3 = read_u32(q, 3 * stride);
        let u = v0 + v1;
        let w = v2 + v3;
        let x = v0 + P_U64 - v1;
        let y = v3 + P_U64 - v2;
        m0[i] = fold_m31(u + w) as u32;
        m1[i] = fold_m31(x + y) as u32;
        m2[i] = fold_m31(u + 2 * P_U64 - w) as u32;
        m3[i] = fold_m31(x + 2 * P_U64 - y) as u32;
        i += 1;
    }
    let mut out = [F::ZERO; 4];
    let mut k = 0;
    while k < 4 {
        let ck = &circle[k * nq..k * nq + nq];
        let mk = &ms[k][..nq];
        let mut s = [0u64; 5];
        let mut i = 0;
        while i + 4 <= nq {
            mac4(&mut s, &ck[i..i + 4], &mk[i..i + 4]);
            s[0] = fold_m31(s[0]);
            s[1] = fold_m31(s[1]);
            s[2] = fold_m31(s[2]);
            s[3] = fold_m31(s[3]);
            s[4] = fold_m31(s[4]);
            i += 4;
        }
        while i < nq {
            let c = ck[i].0;
            let m = mk[i] as u64;
            s[0] += c[0] as u64 * m;
            s[1] += c[1] as u64 * m;
            s[2] += c[2] as u64 * m;
            s[3] += c[3] as u64 * m;
            s[4] += c[4] as u64 * m;
            i += 1;
        }
        out[k] = F([red_u64(s[0]), red_u64(s[1]), red_u64(s[2]), red_u64(s[3]), red_u64(s[4])]);
        k += 1;
    }
    out
}

/// One quintic column (five lanes) across all queries.
#[inline(never)]
fn ext_col_vals(openings: &[u8], opening: usize, nq: usize, base_at: usize, stride: usize, circle: &[F], ms: &mut LaneScratch) -> [F; 4] {
    let mut c = [[0u64; 9]; 4];
    let mut m = 0usize;
    while m < 5 {
        let v = lane_vals(openings, opening, nq, base_at + 4 * m, stride, circle, ms);
        let mut k = 0usize;
        while k < 4 {
            let limbs = v[k].0;
            c[k][m] += limbs[0] as u64;
            c[k][m + 1] += limbs[1] as u64;
            c[k][m + 2] += limbs[2] as u64;
            c[k][m + 3] += limbs[3] as u64;
            c[k][m + 4] += limbs[4] as u64;
            k += 1;
        }
        m += 1;
    }
    let mut out = [F::ZERO; 4];
    let mut k = 0usize;
    while k < 4 {
        let ck = &c[k];
        out[k] = F([
            red1(ck[0] + 6 * ck[5]),
            red1(ck[1] + ck[5] + 6 * ck[6]),
            red1(ck[2] + ck[6] + 6 * ck[7]),
            red1(ck[3] + ck[7] + 6 * ck[8]),
            red1(ck[4] + ck[8]),
        ]);
        k += 1;
    }
    out
}

/// First fold of every column, batched with `g` (claim column order).
#[inline(never)]
pub fn joint_base_g(cfg: &Config, lay: &Layout, openings: &[u8], g: &[G], circle: &[F]) -> Result<[G; 4], Error> {
    let nq = cfg.queries;
    let op = lay.opening;
    let mut ms: LaneScratch = [[0u32; crate::config::MAX_QUERIES]; 4];
    let col0 = lane_vals(openings, op, nq, 0, lay.c1_point, circle, &mut ms);
    let mut dots_lo = [DenseDot::new(), DenseDot::new(), DenseDot::new(), DenseDot::new()];
    let mut dots_hi = [DenseDot::new(), DenseDot::new(), DenseDot::new(), DenseDot::new()];
    let mut j = 1usize;
    while j < cfg.base_cols {
        let v = lane_vals(openings, op, nq, 4 * j, lay.c1_point, circle, &mut ms);
        let gj = g[j];
        let mut k = 0usize;
        while k < 4 {
            dots_lo[k].push(gj.lo, v[k]);
            dots_hi[k].push(gj.hi, v[k]);
            k += 1;
        }
        j += 1;
    }
    // C1 extension columns (claim columns after the C2 columns).
    let mut e = 0usize;
    while e < cfg.c1_ext_cols {
        let v = ext_col_vals(openings, op, nq, 4 * cfg.base_cols + 20 * e, lay.c1_point, circle, &mut ms);
        let gj = g[cfg.base_cols + cfg.c2_ext_cols + e];
        let mut k = 0usize;
        while k < 4 {
            dots_lo[k].push(gj.lo, v[k]);
            dots_hi[k].push(gj.hi, v[k]);
            k += 1;
        }
        e += 1;
    }
    // C2 extension columns.
    let mut e = 0usize;
    while e < cfg.c2_ext_cols {
        let v = ext_col_vals(openings, op, nq, lay.c1_leaf + 20 * e, lay.c2_point, circle, &mut ms);
        let gj = g[cfg.base_cols + e];
        let mut k = 0usize;
        while k < 4 {
            dots_lo[k].push(gj.lo, v[k]);
            dots_hi[k].push(gj.hi, v[k]);
            k += 1;
        }
        e += 1;
    }
    let mut result = [G::ZERO; 4];
    let mut k = 0;
    while k < 4 {
        result[k] = G::new(dots_lo[k].finish().add(col0[k]), dots_hi[k].finish());
        k += 1;
    }
    Ok(result)
}

#[inline(always)]
fn cubic_g(alpha: G, h: [G; 4]) -> G {
    h[3].mul_add(alpha, h[2]).mul_add(alpha, h[1]).mul_add(alpha, h[0])
}

/// Second fold over the folded leaves, one half (`lo`/`hi` of G) at a time.
#[inline(never)]
fn line_sums_half_g(lay: &Layout, openings: &[u8], queries: &[u32], geo: &Geometry, w: &[F], line: &[[F; 2]], half: usize, terms: &mut [F]) -> [F; 5] {
    let folded_off = lay.c1_leaf + lay.c2_leaf + 64;
    let nq = queries.len();
    let (t0, rest) = terms.split_at_mut(nq);
    let (t1, rest) = rest.split_at_mut(nq);
    let (t2, rest) = rest.split_at_mut(nq);
    let (t3, t4) = rest.split_at_mut(nq);
    let t4 = &mut t4[..nq];
    let mut i = 0usize;
    while i < nq {
        let start = i * lay.opening + folded_off;
        let q = &openings[start..start + FOLDED_LEAF_BYTES];
        let v0 = field_f(q, half);
        let v1 = field_f(q, 2 + half);
        let v2 = field_f(q, 4 + half);
        let v3 = field_f(q, 6 + half);
        let [_, _, lx, ly, _] = geo.inverses[i];
        let lxu = lx as u64;
        let lyu = ly as u64;
        let (mut o0, mut o1, mut o2, mut o3) = ([0u32; 5], [0u32; 5], [0u32; 5], [0u32; 5]);
        let mut l = 0usize;
        while l < 5 {
            let a0 = v0.0[l] as u64;
            let a1 = v1.0[l] as u64;
            let a2 = v2.0[l] as u64;
            let a3 = v3.0[l] as u64;
            let u = a0 + a1;
            let t = a2 + a3;
            let a = fold_m31((a0 + P_U64 - a1) * lxu);
            let b = fold_m31((a3 + P_U64 - a2) * lyu);
            o0[l] = red1(u + t);
            o1[l] = red1(a + b);
            o2[l] = red1(u + 2 * P_U64 - t);
            o3[l] = red1(a + 4 * P_U64 - b);
            l += 1;
        }
        t0[i] = F(o0);
        t1[i] = F(o1);
        t2[i] = F(o2);
        t3[i] = F(o3);
        t4[i] = match (queries[i] as usize) & 3 {
            0 => v0,
            1 => v1,
            2 => v2,
            _ => v3,
        };
        i += 1;
    }
    let line = &line[..nq];
    let w = &w[..nq];
    let mut out = [F::ZERO; 5];
    let mut d = DenseDot::new();
    let mut i = 0;
    while i < nq {
        d.push(t0[i], line[i][0]);
        i += 1;
    }
    out[0] = d.finish();
    let mut d = DenseDot::new();
    let mut i = 0;
    while i < nq {
        d.push(t1[i], line[i][0]);
        i += 1;
    }
    out[1] = d.finish();
    let mut d = DenseDot::new();
    let mut i = 0;
    while i < nq {
        d.push(t2[i], line[i][1]);
        i += 1;
    }
    out[2] = d.finish();
    let mut d = DenseDot::new();
    let mut i = 0;
    while i < nq {
        d.push(t3[i], line[i][1]);
        i += 1;
    }
    out[3] = d.finish();
    let mut d = DenseDot::new();
    let mut i = 0;
    while i < nq {
        d.push(t4[i], w[i]);
        i += 1;
    }
    out[4] = d.finish();
    out
}

#[inline(never)]
pub fn line_sums_and_cubic_g(
    lay: &Layout,
    openings: &[u8],
    queries: &[u32],
    geo: &Geometry,
    w: &[F],
    line: &[[F; 2]],
    alpha: [G; 2],
    merged: [G; 4],
) -> Result<(G, G, G), Error> {
    let lhs1 = cubic_g(alpha[0], merged);
    let mut terms = filled(5 * queries.len(), F::ZERO)?;
    let lo = line_sums_half_g(lay, openings, queries, geo, w, line, 0, &mut terms);
    let hi = line_sums_half_g(lay, openings, queries, geo, w, line, 1, &mut terms);
    let out = [G::new(lo[0], hi[0]), G::new(lo[1], hi[1]), G::new(lo[2], hi[2]), G::new(lo[3], hi[3])];
    Ok((lhs1, G::new(lo[4], hi[4]), cubic_g(alpha[1], out)))
}

/// One fold-relation round: `c0, c1, c2, c3, c5, c6` on the wire, `c4 = claim/4 - c0`.
#[inline(never)]
pub fn finish_relation_round_g(round_bytes: &[u8], alpha: G, claim: G) -> G {
    let q = crate::weights::m31(QUARTER);
    let c0 = field_g(round_bytes, 0);
    let c1 = field_g(round_bytes, 1);
    let c2 = field_g(round_bytes, 2);
    let c3 = field_g(round_bytes, 3);
    let c4 = claim.mul_m31(q).sub(c0);
    let c5 = field_g(round_bytes, 4);
    let c6 = field_g(round_bytes, 5);
    c6.mul_add(alpha, c5)
        .mul_add(alpha, c4)
        .mul_add(alpha, c3)
        .mul_add(alpha, c2)
        .mul_add(alpha, c1)
        .mul_add(alpha, c0)
}

/// Final sumcheck rounds over the certificate (`c0 ‖ c2` per round).
#[inline(never)]
pub fn final_rounds_g<H: Digest32>(t: &mut Transcript<H>, certificate: &[u8], start: G, r: &mut [F]) -> Result<G, Error> {
    let mut current = start;
    let mut b = 0;
    while b < r.len() {
        let bytes = &certificate[80 * b..80 * b + 80];
        let c0 = match G::from_le_bytes(&bytes[..40]) {
            Some(v) => v,
            None => return Err(Error::Parse),
        };
        let c2 = match G::from_le_bytes(&bytes[40..80]) {
            Some(v) => v,
            None => return Err(Error::Parse),
        };
        r[b] = t.scalar_f(ROW_ROUND + b as u8, bytes, false);
        let c1 = current.sub(c0).sub(c0).sub(c2);
        current = c2.mul_f_add(r[b], c1).mul_f_add(r[b], c0);
        b += 1;
    }
    Ok(current)
}

/// Equality table over the `n - 4` final variables and the digit tables of its pairs.
#[inline(never)]
pub fn equality_tables(r: &[F]) -> Result<(Vec<F>, Vec<[F; 4]>), Error> {
    let nr = r.len();
    let pairs = nr / 2;
    let mut eq = filled(1usize << nr, F::ZERO)?;
    let mut digits = filled(pairs, [F::ZERO; 4])?;
    let mut d = 0;
    while d < pairs {
        let (a, b) = (r[2 * d], r[2 * d + 1]);
        let ab = a.mul(b);
        digits[d] = [F::ONE.sub(a).sub(b).add(ab), a.sub(ab), b.sub(ab), ab];
        d += 1;
    }
    eq[..4].copy_from_slice(&digits[0]);
    let mut n = 4;
    let mut b = 2;
    while b < nr {
        let pr = Prepared::new(r[b]);
        let mut j = 0;
        while j < n {
            let high = pr.mul(eq[j]);
            eq[j + n] = high;
            eq[j] = eq[j].sub(high);
            j += 1;
        }
        n *= 2;
        b += 1;
    }
    Ok((eq, digits))
}

#[inline(never)]
pub fn final_message_at_g(final_message: &[u8], eq: &[F]) -> G {
    let len = eq.len();
    let mut dot_lo = DenseDot::new();
    let mut j = 0usize;
    while j < len {
        dot_lo.push(field_f(final_message, 2 * j), eq[j]);
        j += 1;
    }
    let lo = dot_lo.finish();
    let mut dot_hi = DenseDot::new();
    let mut j = 0usize;
    while j < len {
        dot_hi.push(field_f(final_message, 2 * j + 1), eq[j]);
        j += 1;
    }
    G::new(lo, dot_hi.finish())
}

/// Query-weight multilinear extension at the final point.
#[inline(never)]
pub fn query_weight_mle_pairs(geo: &Geometry, r: &[F], digits: &[[F; 4]], powers: &[F]) -> F {
    let pairs = digits.len();
    let mut dot = DenseDot::new();
    let mut i = 0;
    while i < powers.len() {
        let z = geo.line_z[i];
        let mut node = doublem(z);
        let mut product = F::ONE;
        let mut q = 0;
        while q < pairs {
            let a0 = subm(node, 1);
            node = doublem(node);
            let a1 = subm(node, 1);
            if q + 1 < pairs {
                node = doublem(node);
            }
            let (x0, x1, x01) = (a0 as u64, a1 as u64, mulm(a0, a1) as u64);
            let p0 = r[2 * q].0;
            let p1 = r[2 * q + 1].0;
            let p01 = digits[q][3].0;
            let factor = F([
                red_u64(1 + p0[0] as u64 * x0 + p1[0] as u64 * x1 + p01[0] as u64 * x01),
                red_u64(p0[1] as u64 * x0 + p1[1] as u64 * x1 + p01[1] as u64 * x01),
                red_u64(p0[2] as u64 * x0 + p1[2] as u64 * x1 + p01[2] as u64 * x01),
                red_u64(p0[3] as u64 * x0 + p1[3] as u64 * x1 + p01[3] as u64 * x01),
                red_u64(p0[4] as u64 * x0 + p1[4] as u64 * x1 + p01[4] as u64 * x01),
            ]);
            product = if q == 0 { factor } else { product.mul(factor) };
            q += 1;
        }
        dot.push(product, powers[i]);
        i += 1;
    }
    dot.finish()
}
