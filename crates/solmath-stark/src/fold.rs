//! Query geometry, the two folds and the final sumcheck (V2 `f5w24_one_tx`),
//! generic in the column split, the query count and `log_rows`.

use crate::config::{Config, ConfigMeta};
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

#[inline(always)]
fn check_query_inverses(row: &[u8], ds: [u32; 5]) -> Option<[u32; 5]> {
    let mut out = [0u32; 5];
    let mut ok = true;
    let mut k = 0usize;
    while k < 5 && ok {
        let x = u32::from_le_bytes([row[4 * k], row[4 * k + 1], row[4 * k + 2], row[4 * k + 3]]);
        if x >= P32 || mulm(x, ds[k]) != 1 {
            ok = false;
        } else {
            out[k] = x;
        }
        k += 1;
    }
    if ok {
        Some(out)
    } else {
        None
    }
}

#[inline(never)]
pub fn checked_geometry_raw(
    nq: usize,
    log_domain: u32,
    tree_levels: usize,
    queries: &[u32],
    hints: &[u8],
) -> Result<Geometry, Error> {
    if hints.len() != nq * 20 {
        return Err(Error::Parse);
    }
    let corr = correction(log_domain);
    let mut inverses = filled(nq, [0u32; 5])?;
    let mut line_z = filled(nq, 0u32)?;
    let limit = 1usize << tree_levels;
    let mut ok = true;
    let mut index = 0usize;
    while index < nq && ok {
        let row = &hints[index * 20..index * 20 + 20];
        let u = queries[index] as usize;
        if u >= limit {
            ok = false;
        } else {
            let (cx, cy) = fibre_point(u, corr);
            let lx = line_node(u / 4 * 4, corr);
            let ly = line_node(u / 4 * 4 + 3, corr);
            let z = doublem(lx);
            let ds = [cx, cy, lx, ly, z];
            match check_query_inverses(row, ds) {
                Some(out) => {
                    inverses[index] = out;
                    line_z[index] = z;
                }
                None => {
                    ok = false;
                }
            }
        }
        index += 1;
    }
    if !ok {
        return Err(Error::Query);
    }
    Ok(Geometry { inverses, line_z })
}

#[inline(never)]
pub fn checked_geometry(cfg: &Config, queries: &[u32], hints: &[u8]) -> Result<Geometry, Error> {
    checked_geometry_raw(cfg.queries, cfg.log_rows + cfg.log_blowup, cfg.tree_levels(), queries, hints)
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

#[inline(never)]
fn dot3_u32(mut ck: &[F], mut mk: &[u32]) -> [u32; 3] {
    let n = ck.len().min(mk.len());
    ck = &ck[..n];
    mk = &mk[..n];
    let (mut s0, mut s1, mut s2) = (0u64, 0u64, 0u64);
    while ck.len() >= 4 && mk.len() >= 4 {
        let mut t = 0usize;
        while t < 4 {
            let x = mk[t] as u64;
            let l = ck[t].0;
            s0 += (l[0] as u64) * x;
            s1 += (l[1] as u64) * x;
            s2 += (l[2] as u64) * x;
            t += 1;
        }
        s0 = fold_m31(s0);
        s1 = fold_m31(s1);
        s2 = fold_m31(s2);
        ck = &ck[4..];
        mk = &mk[4..];
    }
    let mut t = 0usize;
    while t < ck.len() && t < mk.len() {
        let x = mk[t] as u64;
        let l = ck[t].0;
        s0 += (l[0] as u64) * x;
        s1 += (l[1] as u64) * x;
        s2 += (l[2] as u64) * x;
        t += 1;
    }
    [red_u64(s0), red_u64(s1), red_u64(s2)]
}

#[inline(never)]
fn dot2_u32(mut ck: &[F], mut mk: &[u32]) -> [u32; 2] {
    let n = ck.len().min(mk.len());
    ck = &ck[..n];
    mk = &mk[..n];
    let (mut s3, mut s4) = (0u64, 0u64);
    while ck.len() >= 4 && mk.len() >= 4 {
        let mut t = 0usize;
        while t < 4 {
            let x = mk[t] as u64;
            let l = ck[t].0;
            s3 += (l[3] as u64) * x;
            s4 += (l[4] as u64) * x;
            t += 1;
        }
        s3 = fold_m31(s3);
        s4 = fold_m31(s4);
        ck = &ck[4..];
        mk = &mk[4..];
    }
    let mut t = 0usize;
    while t < ck.len() && t < mk.len() {
        let x = mk[t] as u64;
        let l = ck[t].0;
        s3 += (l[3] as u64) * x;
        s4 += (l[4] as u64) * x;
        t += 1;
    }
    [red_u64(s3), red_u64(s4)]
}

#[inline(never)]
fn butterfly_lane(openings: &[u8], opening: usize, nq: usize, at: usize, stride: usize, ms: &mut LaneScratch) {
    let nq = if nq > crate::config::MAX_QUERIES { crate::config::MAX_QUERIES } else { nq };
    let s1 = stride & 0x00ff_ffff;
    let at0 = at & 0x00ff_ffff;
    let s2 = 2 * s1;
    let s3 = 3 * s1;
    let need = s3 + 4;
    assert!(s1 == stride && at0 == at && opening > 0 && at0 + need <= opening && nq * opening <= openings.len());
    let mut rest = &openings[..nq * opening];
    let mut i = 0usize;
    while rest.len() >= opening && i < nq {
        let (chunk, next) = rest.split_at(opening);
        rest = next;
        let q = &chunk[at0..at0 + need];
        let v0 = read_u32(q, 0);
        let v1 = read_u32(q, s1);
        let v2 = read_u32(q, s2);
        let v3 = read_u32(q, s3);
        let u = v0 + v1;
        let w = v2 + v3;
        let x = v0 + P_U64 - v1;
        let y = v3 + P_U64 - v2;
        ms[0][i] = fold_m31(u + w) as u32;
        ms[1][i] = fold_m31(x + y) as u32;
        ms[2][i] = fold_m31(u + 2 * P_U64 - w) as u32;
        ms[3][i] = fold_m31(x + 2 * P_U64 - y) as u32;
        i += 1;
    }
}

/// One M31 lane across all queries: the four first-fold butterflies per query, contracted
/// with the projections. Products are summed four at a time before each fold
/// (`4 (P-1)^2 + (P-1) < 2^64`).
#[inline(never)]
fn lane_vals(openings: &[u8], opening: usize, nq: usize, at: usize, stride: usize, circle: &[F], ms: &mut LaneScratch) -> [F; 4] {
    let nq = nq.min(crate::config::MAX_QUERIES);
    if nq == 0 {
        return [F::ZERO; 4];
    }
    butterfly_lane(openings, opening, nq, at, stride, ms);
    let mut out = [F::ZERO; 4];
    let mut k = 0usize;
    while k < 4 {
        let ck = &circle[k * nq..k * nq + nq];
        let mk = &ms[k][..nq];
        let a = dot3_u32(ck, mk);
        let b = dot2_u32(ck, mk);
        out[k] = F([a[0], a[1], a[2], b[0], b[1]]);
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

#[inline(always)]
fn reduce_conv9(c: [u64; 9]) -> F {
    F([
        red1(c[0] + 6 * c[5]),
        red1(c[1] + c[5] + 6 * c[6]),
        red1(c[2] + c[6] + 6 * c[7]),
        red1(c[3] + c[7] + 6 * c[8]),
        red1(c[4] + c[8]),
    ])
}

#[inline(never)]
fn dot_f_c012(a: &[F], b: &[F]) -> [u64; 3] {
    let n = a.len().min(b.len());
    let (a, b) = (&a[..n], &b[..n]);
    let (mut c0, mut c1, mut c2) = (0u64, 0u64, 0u64);
    let mut i = 0usize;
    while i + 1 < n {
        let al = a[i].0;
        let bl = b[i].0;
        let (a0, a1, a2) = (al[0] as u64, al[1] as u64, al[2] as u64);
        let (b0, b1, b2) = (bl[0] as u64, bl[1] as u64, bl[2] as u64);
        c0 += a0 * b0;
        c1 += a0 * b1 + a1 * b0;
        c2 = fold_m31(c2 + a0 * b2 + a1 * b1 + a2 * b0);
        let al = a[i + 1].0;
        let bl = b[i + 1].0;
        let (a0, a1, a2) = (al[0] as u64, al[1] as u64, al[2] as u64);
        let (b0, b1, b2) = (bl[0] as u64, bl[1] as u64, bl[2] as u64);
        c0 = fold_m31(c0 + a0 * b0);
        c1 = fold_m31(c1 + a0 * b1 + a1 * b0);
        c2 = fold_m31(c2 + a0 * b2 + a1 * b1 + a2 * b0);
        i += 2;
    }
    if i < n {
        let al = a[i].0;
        let bl = b[i].0;
        let (a0, a1, a2) = (al[0] as u64, al[1] as u64, al[2] as u64);
        let (b0, b1, b2) = (bl[0] as u64, bl[1] as u64, bl[2] as u64);
        c0 = fold_m31(c0 + a0 * b0);
        c1 = fold_m31(c1 + a0 * b1 + a1 * b0);
        c2 = fold_m31(c2 + a0 * b2 + a1 * b1 + a2 * b0);
    }
    [c0, c1, c2]
}

#[inline(never)]
fn dot_f_c678(a: &[F], b: &[F]) -> [u64; 3] {
    let n = a.len().min(b.len());
    let (a, b) = (&a[..n], &b[..n]);
    let (mut c6, mut c7, mut c8) = (0u64, 0u64, 0u64);
    let mut i = 0usize;
    while i + 1 < n {
        let al = a[i].0;
        let bl = b[i].0;
        let (a2, a3, a4) = (al[2] as u64, al[3] as u64, al[4] as u64);
        let (b2, b3, b4) = (bl[2] as u64, bl[3] as u64, bl[4] as u64);
        c6 = fold_m31(c6 + a2 * b4 + a3 * b3 + a4 * b2);
        c7 += a3 * b4 + a4 * b3;
        c8 += a4 * b4;
        let al = a[i + 1].0;
        let bl = b[i + 1].0;
        let (a2, a3, a4) = (al[2] as u64, al[3] as u64, al[4] as u64);
        let (b2, b3, b4) = (bl[2] as u64, bl[3] as u64, bl[4] as u64);
        c6 = fold_m31(c6 + a2 * b4 + a3 * b3 + a4 * b2);
        c7 = fold_m31(c7 + a3 * b4 + a4 * b3);
        c8 = fold_m31(c8 + a4 * b4);
        i += 2;
    }
    if i < n {
        let al = a[i].0;
        let bl = b[i].0;
        let (a2, a3, a4) = (al[2] as u64, al[3] as u64, al[4] as u64);
        let (b2, b3, b4) = (bl[2] as u64, bl[3] as u64, bl[4] as u64);
        c6 = fold_m31(c6 + a2 * b4 + a3 * b3 + a4 * b2);
        c7 = fold_m31(c7 + a3 * b4 + a4 * b3);
        c8 = fold_m31(c8 + a4 * b4);
    }
    [c6, c7, c8]
}

#[inline(never)]
fn dot_f_c345(a: &[F], b: &[F]) -> [u64; 3] {
    let n = a.len().min(b.len());
    let (a, b) = (&a[..n], &b[..n]);
    let (mut c3, mut c4, mut c5) = (0u64, 0u64, 0u64);
    let mut i = 0usize;
    while i < n {
        let al = a[i].0;
        let bl = b[i].0;
        let (a0, a1, a2, a3, a4) = (al[0] as u64, al[1] as u64, al[2] as u64, al[3] as u64, al[4] as u64);
        let (b0, b1, b2, b3, b4) = (bl[0] as u64, bl[1] as u64, bl[2] as u64, bl[3] as u64, bl[4] as u64);
        c3 = fold_m31(c3 + a0 * b3 + a1 * b2 + a2 * b1 + a3 * b0);
        c4 = fold_m31(fold_m31(c4 + a0 * b4 + a1 * b3 + a2 * b2) + a3 * b1 + a4 * b0);
        c5 = fold_m31(c5 + a1 * b4 + a2 * b3 + a3 * b2 + a4 * b1);
        i += 1;
    }
    [c3, c4, c5]
}

#[inline(never)]
pub(crate) fn dot_slice_f(a: &[F], b: &[F]) -> F {
    let lo = dot_f_c012(a, b);
    let mid = dot_f_c345(a, b);
    let hi = dot_f_c678(a, b);
    reduce_conv9([lo[0], lo[1], lo[2], mid[0], mid[1], mid[2], hi[0], hi[1], hi[2]])
}

#[inline(never)]
fn joint_base_g_inner(
    nq: usize,
    base_cols: usize,
    c1_ext_cols: usize,
    c2_ext_cols: usize,
    lay: &Layout,
    openings: &[u8],
    g: &[G],
    circle: &[F],
) -> Result<[G; 4], Error> {
    let op = lay.opening;
    let cols = g.len();
    let mut ms: LaneScratch = [[0u32; crate::config::MAX_QUERIES]; 4];
    let col0 = lane_vals(openings, op, nq, 0, lay.c1_point, circle, &mut ms);
    let rem = cols - 1;
    let mut vals = filled(4 * rem, F::ZERO)?;
    let mut g_lo = filled(rem, F::ZERO)?;
    let mut g_hi = filled(rem, F::ZERO)?;
    let mut i = 0usize;
    while i < rem {
        g_lo[i] = g[i + 1].lo;
        g_hi[i] = g[i + 1].hi;
        i += 1;
    }
    let mut j = 1usize;
    while j < base_cols {
        let v = lane_vals(openings, op, nq, 4 * j, lay.c1_point, circle, &mut ms);
        let idx = j - 1;
        vals[idx] = v[0];
        vals[rem + idx] = v[1];
        vals[2 * rem + idx] = v[2];
        vals[3 * rem + idx] = v[3];
        j += 1;
    }
    let mut e = 0usize;
    while e < c1_ext_cols {
        let v = ext_col_vals(openings, op, nq, 4 * base_cols + 20 * e, lay.c1_point, circle, &mut ms);
        let idx = base_cols + c2_ext_cols + e - 1;
        vals[idx] = v[0];
        vals[rem + idx] = v[1];
        vals[2 * rem + idx] = v[2];
        vals[3 * rem + idx] = v[3];
        e += 1;
    }
    let mut e = 0usize;
    while e < c2_ext_cols {
        let v = ext_col_vals(openings, op, nq, lay.c1_leaf + 20 * e, lay.c2_point, circle, &mut ms);
        let idx = base_cols + e - 1;
        vals[idx] = v[0];
        vals[rem + idx] = v[1];
        vals[2 * rem + idx] = v[2];
        vals[3 * rem + idx] = v[3];
        e += 1;
    }
    let mut result = [G::ZERO; 4];
    let mut k = 0usize;
    while k < 4 {
        let slice = &vals[k * rem..(k + 1) * rem];
        result[k] = G::new(dot_slice_f(slice, &g_lo).add(col0[k]), dot_slice_f(slice, &g_hi));
        k += 1;
    }
    Ok(result)
}

/// First fold of every column over borrow-free [`ConfigMeta`], batched with `g`.
#[inline(always)]
pub fn joint_base_g_meta(meta: &ConfigMeta, lay: &Layout, openings: &[u8], g: &[G], circle: &[F]) -> Result<[G; 4], Error> {
    joint_base_g_inner(
        meta.queries,
        meta.base_cols,
        meta.c1_ext_cols,
        meta.c2_ext_cols,
        lay,
        openings,
        g,
        circle,
    )
}

/// First fold of every column, batched with `g` (claim column order).
#[inline(never)]
pub fn joint_base_g(cfg: &Config, lay: &Layout, openings: &[u8], g: &[G], circle: &[F]) -> Result<[G; 4], Error> {
    joint_base_g_inner(
        cfg.queries,
        cfg.base_cols,
        cfg.c1_ext_cols,
        cfg.c2_ext_cols,
        lay,
        openings,
        g,
        circle,
    )
}

#[inline(always)]
fn cubic_g(alpha: G, h: [G; 4]) -> G {
    h[3].mul_add(alpha, h[2]).mul_add(alpha, h[1]).mul_add(alpha, h[0])
}

#[inline(never)]
fn butterfly_folded_half(
    openings: &[u8],
    opening: usize,
    folded_off: usize,
    queries: &[u32],
    inverses: &[[u32; 5]],
    half: usize,
    terms: &mut [F],
) {
    let nq = queries.len().min(inverses.len());
    assert!(5 * nq <= terms.len() && nq * opening <= openings.len());
    let (t0, rest) = terms.split_at_mut(nq);
    let (t1, rest) = rest.split_at_mut(nq);
    let (t2, rest) = rest.split_at_mut(nq);
    let (t3, t4) = rest.split_at_mut(nq);
    let t4 = &mut t4[..nq];
    let mut rem = &openings[..nq * opening];
    let mut i = 0usize;
    while rem.len() >= opening && i < nq {
        let (chunk, next) = rem.split_at(opening);
        rem = next;
        let q = &chunk[folded_off..folded_off + FOLDED_LEAF_BYTES];
        let v0 = field_f(q, half);
        let v1 = field_f(q, 2 + half);
        let v2 = field_f(q, 4 + half);
        let v3 = field_f(q, 6 + half);
        let [_, _, lx, ly, _] = inverses[i];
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
}

/// Second fold over the folded leaves, one half (`lo`/`hi` of G) at a time.
#[inline(never)]
fn line_sums_half_g(
    lay: &Layout,
    openings: &[u8],
    queries: &[u32],
    geo: &Geometry,
    w: &[F],
    line0: &[F],
    line1: &[F],
    half: usize,
    terms: &mut [F],
) -> [F; 5] {
    let folded_off = lay.c1_leaf + lay.c2_leaf + 64;
    let nq = queries.len();
    butterfly_folded_half(openings, lay.opening, folded_off, queries, &geo.inverses, half, terms);
    let w = &w[..nq];
    [
        dot_slice_f(&terms[..nq], line0),
        dot_slice_f(&terms[nq..2 * nq], line0),
        dot_slice_f(&terms[2 * nq..3 * nq], line1),
        dot_slice_f(&terms[3 * nq..4 * nq], line1),
        dot_slice_f(&terms[4 * nq..5 * nq], w),
    ]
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
    let nq = queries.len();
    let mut terms = filled(7 * nq, F::ZERO)?;
    let (work, line_buf) = terms.split_at_mut(5 * nq);
    let (line0, line1) = line_buf.split_at_mut(nq);
    let mut i = 0usize;
    while i < nq {
        line0[i] = line[i][0];
        line1[i] = line[i][1];
        i += 1;
    }
    let lo = line_sums_half_g(lay, openings, queries, geo, w, line0, line1, 0, work);
    let hi = line_sums_half_g(lay, openings, queries, geo, w, line0, line1, 1, work);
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
fn parse_final_half(final_message: &[u8], len: usize, hi: bool, out: &mut [F]) {
    let mut rest = &final_message[..40 * len];
    let off = if hi { 20usize } else { 0usize };
    let mut j = 0usize;
    while rest.len() >= 40 && j < len {
        let (chunk, next) = rest.split_at(40);
        rest = next;
        let b = &chunk[off..off + 20];
        out[j] = F([
            u32::from_le_bytes([b[0], b[1], b[2], b[3]]),
            u32::from_le_bytes([b[4], b[5], b[6], b[7]]),
            u32::from_le_bytes([b[8], b[9], b[10], b[11]]),
            u32::from_le_bytes([b[12], b[13], b[14], b[15]]),
            u32::from_le_bytes([b[16], b[17], b[18], b[19]]),
        ]);
        j += 1;
    }
}

#[inline(never)]
pub fn final_message_at_g(final_message: &[u8], eq: &[F]) -> G {
    let len = eq.len();
    if len <= 128 {
        let mut buf = [F::ZERO; 128];
        parse_final_half(final_message, len, false, &mut buf[..len]);
        let lo = dot_slice_f(&buf[..len], eq);
        parse_final_half(final_message, len, true, &mut buf[..len]);
        let hi = dot_slice_f(&buf[..len], eq);
        G::new(lo, hi)
    } else {
        let mut dot_lo = DenseDot::new();
        let mut dot_hi = DenseDot::new();
        let mut j = 0usize;
        while j < len {
            dot_lo.push(field_f(final_message, 2 * j), eq[j]);
            dot_hi.push(field_f(final_message, 2 * j + 1), eq[j]);
            j += 1;
        }
        G::new(dot_lo.finish(), dot_hi.finish())
    }
}

#[inline(always)]
fn mle_factor(p0: [u32; 5], p1: [u32; 5], p01: [u32; 5], a0: u32, a1: u32) -> F {
    let (x0, x1, x01) = (a0 as u64, a1 as u64, mulm(a0, a1) as u64);
    F([
        red_u64(1 + p0[0] as u64 * x0 + p1[0] as u64 * x1 + p01[0] as u64 * x01),
        red_u64(p0[1] as u64 * x0 + p1[1] as u64 * x1 + p01[1] as u64 * x01),
        red_u64(p0[2] as u64 * x0 + p1[2] as u64 * x1 + p01[2] as u64 * x01),
        red_u64(p0[3] as u64 * x0 + p1[3] as u64 * x1 + p01[3] as u64 * x01),
        red_u64(p0[4] as u64 * x0 + p1[4] as u64 * x1 + p01[4] as u64 * x01),
    ])
}

/// Query-weight multilinear extension at the final point.
#[inline(never)]
pub fn query_weight_mle_pairs(geo: &Geometry, r: &[F], digits: &[[F; 4]], powers: &[F]) -> F {
    let pairs = digits.len();
    let n = powers.len();
    let r = &r[..2 * pairs];
    let digits = &digits[..pairs];
    let line_z = &geo.line_z[..n];
    if n <= crate::config::MAX_QUERIES {
        let mut products = [F::ZERO; crate::config::MAX_QUERIES];
        let mut i = 0usize;
        while i < n {
            let mut node = doublem(line_z[i]);
            let mut product = F::ONE;
            let mut q = 0usize;
            while q < pairs {
                let a0 = subm(node, 1);
                node = doublem(node);
                let a1 = subm(node, 1);
                if q + 1 < pairs {
                    node = doublem(node);
                }
                let factor = mle_factor(r[2 * q].0, r[2 * q + 1].0, digits[q][3].0, a0, a1);
                product = if q == 0 { factor } else { product.mul(factor) };
                q += 1;
            }
            products[i] = product;
            i += 1;
        }
        return dot_slice_f(&products[..n], powers);
    }
    let mut dot = DenseDot::new();
    let mut i = 0;
    while i < n {
        let mut node = doublem(line_z[i]);
        let mut product = F::ONE;
        let mut q = 0;
        while q < pairs {
            let a0 = subm(node, 1);
            node = doublem(node);
            let a1 = subm(node, 1);
            if q + 1 < pairs {
                node = doublem(node);
            }
            let factor = mle_factor(r[2 * q].0, r[2 * q + 1].0, digits[q][3].0, a0, a1);
            product = if q == 0 { factor } else { product.mul(factor) };
            q += 1;
        }
        dot.push(product, powers[i]);
        i += 1;
    }
    dot.finish()
}
