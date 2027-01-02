//! `LOGUP`: table-driven LogUp copy check.
//!
//! The grouping follows `evaluate_pair_with_selectors_24` of the V2 payment
//! terminal (`crates/aspis-statement/src/pool_v1/f5w24_copy.rs`): entries are
//! sorted by `(side, lo, block)`, so the entries of one `(side, lo)` group are
//! consecutive; inside a group the block selectors are summed in raw limbs per
//! window, once for the tag, and once for the weight, and each group costs one
//! multiplication by its `lo` selector per window it uses. The link tables of
//! the hand-written code are the description's entry list.

use crate::air::TableView;
use crate::field::*;
use crate::format::*;
use alloc::vec;
use alloc::vec::Vec;

/// Window values `W_w(lambda)` for every window of the table.
#[inline(never)]
fn window_values(b: &[u8], t: &TableView, z: &[F], lambda: F, out: &mut [F]) {
    // Highest power needed: direct windows need lambda^1..lambda^len, a
    // concatenation needs lambda^len_a.
    let nw = t.n_windows as usize;
    let mut start = [0u8; 64];
    let mut len = [0u8; 64];
    let mut maxpow = 1usize;
    let mut w = 0usize;
    while w < nw {
        let at = t.windows_at + 3 * w;
        let kind = rd_u8(b, at);
        let a = rd_u8(b, at + 1) as usize;
        let c = rd_u8(b, at + 2) as usize;
        if kind == WINDOW_DIRECT {
            start[w] = a as u8;
            len[w] = c as u8;
            if c > maxpow {
                maxpow = c;
            }
        } else {
            start[w] = start[a];
            len[w] = len[a] + len[c];
            if len[a] as usize > maxpow {
                maxpow = len[a] as usize;
            }
        }
        w += 1;
    }
    let mut powers = [F::ZERO; 65];
    powers[1] = lambda;
    let p_lam = Prepared::new(lambda);
    let mut i = 2usize;
    while i <= maxpow {
        powers[i] = p_lam.mul(powers[i - 1]);
        i += 1;
    }
    let mut w = 0usize;
    while w < nw {
        let at = t.windows_at + 3 * w;
        let kind = rd_u8(b, at);
        let a = rd_u8(b, at + 1) as usize;
        let c = rd_u8(b, at + 2) as usize;
        if kind == WINDOW_DIRECT {
            if c == 1 {
                out[w] = p_lam.mul(z[a]);
            } else {
                let mut d = DenseDot::new();
                let mut k = 0usize;
                while k < c {
                    d.push(powers[k + 1], z[a + k]);
                    k += 1;
                }
                out[w] = d.finish();
            }
        } else {
            out[w] = powers[len[a] as usize].mul_add(out[c], out[a]);
        }
        w += 1;
    }
}

/// Per-side values and weights.
struct SideSums {
    /// `v[side * 4 + j]` for challenge `j`.
    v: [F; 32],
    w: [F; 8],
}

#[inline(never)]
fn dot_push(d: &mut DenseDot, a: F, b: F) {
    d.push(a, b);
}

#[inline(never)]
fn challenge_window_dot(nw: usize, side_mask: u64, coeff: &[F; 64], wins: &[F], win_base: usize, tag_acc: F) -> F {
    let mut d = DenseDot::new();
    let mut rem = side_mask;
    let mut w = 0usize;
    while w < nw && rem != 0 {
        if rem & 1 != 0 {
            dot_push(&mut d, coeff[w], wins[win_base + w]);
        }
        rem >>= 1;
        w += 1;
    }
    tag_acc.add(d.finish())
}

#[inline(never)]
fn fill_side_challenges(
    nw: usize,
    k: usize,
    side: usize,
    side_mask: u64,
    coeff: &[F; 64],
    wins: &[F],
    tag_acc: F,
    v: &mut [F; 32],
) {
    let mut j = 0usize;
    while j < k {
        v[side * 4 + j] = challenge_window_dot(nw, side_mask, coeff, wins, j * 64, tag_acc);
        j += 1;
    }
}

#[inline(always)]
fn add_hi_entry(h: [u32; 5], delta: u64, sh: &mut [u64; 5], sd: &mut [u64; 5], swin: &mut [u64; 5]) {
    let h0 = h[0] as u64;
    let h1 = h[1] as u64;
    let h2 = h[2] as u64;
    let h3 = h[3] as u64;
    let h4 = h[4] as u64;
    sh[0] += h0;
    sh[1] += h1;
    sh[2] += h2;
    sh[3] += h3;
    sh[4] += h4;
    sd[0] += h0 * delta;
    sd[1] += h1 * delta;
    sd[2] += h2 * delta;
    sd[3] += h3 * delta;
    sd[4] += h4 * delta;
    swin[0] += h0;
    swin[1] += h1;
    swin[2] += h2;
    swin[3] += h3;
    swin[4] += h4;
}

#[inline(never)]
fn accum_group_entries_v1(
    b: &[u8],
    entries_at: usize,
    ne: usize,
    side: usize,
    g_lo: usize,
    hi: &[F],
    publics: &[u8],
    e: &mut usize,
    scratch: &mut [[u64; 5]],
) -> ([u64; 5], [u64; 5], [u64; 5], u64) {
    let mut sh = [0u64; 5];
    let mut sd = [0u64; 5];
    let mut sw = [0u64; 5];
    let mut group_mask = 0u64;
    let mut cur = *e;
    while cur < ne {
        let at = entries_at + ENTRY_BYTES * cur;
        if rd_u8(b, at) as usize != side || rd_u8(b, at + 3) as usize != g_lo {
            break;
        }
        let block = rd_u16(b, at + 1) as usize;
        let delta = rd_u32(b, at + 4) as u64;
        let win = rd_u8(b, at + 8) as usize;
        let cond = rd_u8(b, at + 9);
        add_hi_entry(hi[block].0, delta, &mut sh, &mut sd, &mut scratch[win]);
        group_mask |= 1u64 << (win as u32);
        let active = if cond == COND_ALWAYS {
            true
        } else {
            let p = rd_u16(b, at + 10) as usize;
            let bit = rd_u32(publics, 4 * p);
            if cond == COND_SET { bit == 1 } else { bit == 0 }
        };
        if active {
            acc_add(&mut sw, hi[block]);
        }
        cur += 1;
    }
    *e = cur;
    (sh, sd, sw, group_mask)
}

#[inline(never)]
fn fold_group_windows_v1(nw: usize, group_mask: u64, low: F, scratch: &mut [[u64; 5]]) {
    let mut w = 0usize;
    while w < nw {
        if (group_mask >> (w as u32)) & 1 == 1 {
            let hs = reduce5(&scratch[w]);
            scratch[w] = [0u64; 5];
            let r = hs.mul_raw(low);
            acc_add_raw(&mut scratch[nw + w], &r);
        }
        w += 1;
    }
}

#[inline(never)]
fn reduce_side_windows(nw: usize, base: usize, side_mask: u64, scratch: &mut [[u64; 5]], coeff: &mut [F; 64]) {
    let mut rem = side_mask;
    let mut w = 0usize;
    while w < nw && rem != 0 {
        if rem & 1 != 0 {
            coeff[w] = reduce5(&scratch[base + w]);
            scratch[base + w] = [0u64; 5];
        }
        rem >>= 1;
        w += 1;
    }
}

#[inline(never)]
fn accum_side_v1(
    b: &[u8],
    t: &TableView,
    hi: &[F],
    lo: &[F],
    publics: &[u8],
    side: usize,
    e: &mut usize,
    scratch: &mut [[u64; 5]],
) -> (F, F, u64) {
    let nw = t.n_windows as usize;
    let ne = t.n_entries as usize;
    let tag_base = t.tag_base as u64;
    let mut wt_dot = DenseDot::new();
    let mut tag_dot = DenseDot::new();
    let mut side_mask = 0u64;
    while *e < ne && rd_u8(b, t.entries_at + ENTRY_BYTES * (*e)) as usize == side {
        let g_lo = rd_u8(b, t.entries_at + ENTRY_BYTES * (*e) + 3) as usize;
        let (sh, sd, sw, group_mask) =
            accum_group_entries_v1(b, t.entries_at, ne, side, g_lo, hi, publics, e, scratch);
        let low = lo[g_lo];
        let tag_sum = Quintic([
            red_u64(fold_m31(sh[0]) * tag_base + sd[0]),
            red_u64(fold_m31(sh[1]) * tag_base + sd[1]),
            red_u64(fold_m31(sh[2]) * tag_base + sd[2]),
            red_u64(fold_m31(sh[3]) * tag_base + sd[3]),
            red_u64(fold_m31(sh[4]) * tag_base + sd[4]),
        ]);
        tag_dot.push(low, tag_sum);
        wt_dot.push(low, reduce5(&sw));
        fold_group_windows_v1(nw, group_mask, low, scratch);
        side_mask |= group_mask;
    }
    (wt_dot.finish(), tag_dot.finish(), side_mask)
}

#[inline(never)]
fn side_sums(
    b: &[u8],
    t: &TableView,
    hi: &[F],
    lo: &[F],
    publics: &[u8],
    wins: &[F],
    k: usize,
    scratch: &mut [[u64; 5]],
) -> SideSums {
    let nw = t.n_windows as usize;
    let n_sides = (t.n_p + t.n_c) as usize;
    let mut out = SideSums { v: [F::ZERO; 32], w: [F::ZERO; 8] };
    let mut e = 0usize;
    let mut side = 0usize;
    let mut coeff = [F::ZERO; 64];
    while side < n_sides {
        let (wt, tag_acc, side_mask) = accum_side_v1(b, t, hi, lo, publics, side, &mut e, scratch);
        out.w[side] = wt;
        reduce_side_windows(nw, nw, side_mask, scratch, &mut coeff);
        fill_side_challenges(nw, k, side, side_mask, &coeff, wins, tag_acc, &mut out.v);
        side += 1;
    }
    out
}

/// Accumulate one run into `(r, d)` using a flat indexed `split_at` loop.
#[inline(always)]
fn accum_run(mut run: &[u8], hi: &[F], r: &mut [u64; 5], d: &mut [u64; 5]) {
    let (mut r0, mut r1, mut r2, mut r3, mut r4) = (r[0], r[1], r[2], r[3], r[4]);
    let (mut d0, mut d1, mut d2, mut d3, mut d4) = (d[0], d[1], d[2], d[3], d[4]);
    while run.len() >= RUN_ENTRY_BYTES {
        let (c, next) = run.split_at(RUN_ENTRY_BYTES);
        run = next;
        let block = u16::from_le_bytes([c[0], c[1]]) as usize;
        let delta = u32::from_le_bytes([c[2], c[3], c[4], c[5]]) as u64;
        let h = hi[block].0;
        let (h0, h1, h2, h3, h4) = (h[0] as u64, h[1] as u64, h[2] as u64, h[3] as u64, h[4] as u64);
        r0 += h0;
        r1 += h1;
        r2 += h2;
        r3 += h3;
        r4 += h4;
        d0 += h0 * delta;
        d1 += h1 * delta;
        d2 += h2 * delta;
        d3 += h3 * delta;
        d4 += h4 * delta;
    }
    r[0] = r0;
    r[1] = r1;
    r[2] = r2;
    r[3] = r3;
    r[4] = r4;
    d[0] = d0;
    d[1] = d1;
    d[2] = d2;
    d[3] = d3;
    d[4] = d4;
}

#[inline(always)]
fn accum_win_runs(
    tb: &[u8],
    nr: usize,
    side: usize,
    g_lo: u8,
    win: u8,
    hi: &[F],
    publics: &[u8],
    r_idx: &mut usize,
    p_off: &mut usize,
    dsum: &mut [u64; 5],
    off: &mut [u64; 5],
) -> [u64; 5] {
    let mut r = *r_idx;
    let mut p = *p_off;
    let mut g = [0u64; 5];
    while r < nr && tb[p] as usize == side && tb[p + 1] == g_lo && tb[p + 2] == win {
        let cond = tb[p + 3];
        let cp = rd_u16(tb, p + 4) as usize;
        let count = rd_u16(tb, p + 6) as usize;
        p += RUN_BYTES;
        let run = &tb[p..p + RUN_ENTRY_BYTES * count];
        p += RUN_ENTRY_BYTES * count;
        let inactive = cond != COND_ALWAYS && (rd_u32(publics, 4 * cp) == 1) != (cond == COND_SET);
        if inactive {
            let before = g;
            accum_run(run, hi, &mut g, dsum);
            off[0] += g[0] - before[0];
            off[1] += g[1] - before[1];
            off[2] += g[2] - before[2];
            off[3] += g[3] - before[3];
            off[4] += g[4] - before[4];
        } else {
            accum_run(run, hi, &mut g, dsum);
        }
        r += 1;
    }
    *r_idx = r;
    *p_off = p;
    g
}

#[inline(always)]
fn accum_group_runs(
    tb: &[u8],
    nr: usize,
    side: usize,
    g_lo: u8,
    hi: &[F],
    low: F,
    publics: &[u8],
    r_idx: &mut usize,
    p_off: &mut usize,
    scratch: &mut [[u64; 5]],
    side_mask: &mut u64,
) -> ([u64; 5], [u64; 5], [u64; 5]) {
    let mut hsum = [0u64; 5];
    let mut dsum = [0u64; 5];
    let mut off = [0u64; 5];
    let mut mask = *side_mask;
    while *r_idx < nr && tb[*p_off] as usize == side && tb[*p_off + 1] == g_lo {
        let win = tb[*p_off + 2];
        let g = accum_win_runs(tb, nr, side, g_lo, win, hi, publics, r_idx, p_off, &mut dsum, &mut off);
        acc_add_raw(&mut hsum, &g);
        let m = reduce5(&g).mul_raw(low);
        acc_add_raw(&mut scratch[win as usize], &m);
        mask |= 1u64 << (win as u32);
    }
    *side_mask = mask;
    (hsum, dsum, off)
}

#[inline(always)]
fn accum_side_runs(
    tb: &[u8],
    nr: usize,
    tag_base: u64,
    side: usize,
    hi: &[F],
    lo: &[F],
    publics: &[u8],
    r_idx: &mut usize,
    p_off: &mut usize,
    scratch: &mut [[u64; 5]],
) -> (F, F, u64) {
    let mut wt_dot = DenseDot::new();
    let mut tag_dot = DenseDot::new();
    let mut side_mask = 0u64;
    while *r_idx < nr && tb[*p_off] as usize == side {
        let g_lo = tb[*p_off + 1];
        let low = lo[g_lo as usize];
        let (hsum, dsum, off) =
            accum_group_runs(tb, nr, side, g_lo, hi, low, publics, r_idx, p_off, scratch, &mut side_mask);
        let asum = [hsum[0] - off[0], hsum[1] - off[1], hsum[2] - off[2], hsum[3] - off[3], hsum[4] - off[4]];
        let tag_sum = Quintic([
            red_u64(fold_m31(hsum[0]) * tag_base + dsum[0]),
            red_u64(fold_m31(hsum[1]) * tag_base + dsum[1]),
            red_u64(fold_m31(hsum[2]) * tag_base + dsum[2]),
            red_u64(fold_m31(hsum[3]) * tag_base + dsum[3]),
            red_u64(fold_m31(hsum[4]) * tag_base + dsum[4]),
        ]);
        dot_push(&mut tag_dot, low, tag_sum);
        dot_push(&mut wt_dot, low, reduce5(&asum));
    }
    (wt_dot.finish(), tag_dot.finish(), side_mask)
}

/// Version-2 side sums over the run encoding. Inside a run the loop adds the
/// block selectors and their tag-weighted values into register accumulators
/// with no branch; the condition is tested once per run, and each
/// `(side, lo, window)` block of runs costs one multiplication by its `lo`
/// selector. The result equals `side_sums` over the same entries.
#[inline(never)]
fn side_sums_runs(
    b: &[u8],
    t: &TableView,
    hi: &[F],
    lo: &[F],
    publics: &[u8],
    wins: &[F],
    k: usize,
    scratch: &mut [[u64; 5]],
) -> SideSums {
    let nw = t.n_windows as usize;
    let n_sides = (t.n_p + t.n_c) as usize;
    let mut out = SideSums { v: [F::ZERO; 32], w: [F::ZERO; 8] };
    let tag_base = t.tag_base as u64;
    let nr = t.n_runs as usize;
    let tb = &b[..t.end];
    let mut p = t.entries_at;
    let mut r = 0usize;
    let mut side = 0usize;
    let mut coeff = [F::ZERO; 64];
    while side < n_sides {
        let (wt, tag_acc, side_mask) =
            accum_side_runs(tb, nr, tag_base, side, hi, lo, publics, &mut r, &mut p, scratch);
        out.w[side] = wt;
        reduce_side_windows(nw, 0, side_mask, scratch, &mut coeff);
        fill_side_challenges(nw, k, side, side_mask, &coeff, wins, tag_acc, &mut out.v);
        side += 1;
    }
    out
}

/// Fraction sum over sides `from..to`: returns `(N, D)` with
/// `D = prod delta` and `N = sum w_s prod_{t != s} delta_t`.
#[inline(always)]
fn fraction(delta: &[F; 8], w: &[F; 8], from: usize, to: usize) -> (F, F) {
    let mut n = w[from];
    let mut d = delta[from];
    let mut s = from + 1;
    while s < to {
        n = n.mul(delta[s]).add(w[s].mul(d));
        d = d.mul(delta[s]);
        s += 1;
    }
    (n, d)
}

/// Evaluate one `LOGUP` instruction. `lch[j] = (lambda_j, chi_j, h_j)`.
#[inline(never)]
pub fn logup(
    b: &[u8],
    t: &TableView,
    z: &[F],
    hi: &[F],
    lo: &[F],
    act: F,
    lch: &[[F; 3]],
    publics: &[u8],
    out: &mut [F],
) {
    let k = lch.len();
    let nw = t.n_windows as usize;
    let mut wins: Vec<F> = vec![F::ZERO; 64 * k];
    let mut j = 0usize;
    while j < k {
        window_values(b, t, z, lch[j][0], &mut wins[64 * j..64 * j + 64]);
        j += 1;
    }
    let mut scratch: Vec<[u64; 5]> = vec![[0u64; 5]; 2 * nw];
    let sums = if t.runs {
        side_sums_runs(b, t, hi, lo, publics, &wins, k, &mut scratch)
    } else {
        side_sums(b, t, hi, lo, publics, &wins, k, &mut scratch)
    };
    let np = t.n_p as usize;
    let nsides = np + t.n_c as usize;
    let mut j = 0usize;
    while j < k {
        let chi = lch[j][1];
        let h = lch[j][2];
        let mut delta = [F::ZERO; 8];
        let mut s = 0usize;
        while s < nsides {
            delta[s] = chi.sub(sums.v[s * 4 + j]);
            s += 1;
        }
        let (pn, pd) = fraction(&delta, &sums.w, 0, np);
        let (cn, cd) = fraction(&delta, &sums.w, np, nsides);
        let unmuted = pd.mul(h.mul(cd).add(cn)).sub(cd.mul(pn));
        out[j] = act.mul(pd.mul(cd).mul(unmuted));
        j += 1;
    }
}
