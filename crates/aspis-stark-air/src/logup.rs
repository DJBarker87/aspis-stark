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
    // scratch[0..nw]: per-window block sums inside the current group.
    // scratch[nw..2nw]: per-window raw products with lo, accumulated over the side.
    let tag_base = t.tag_base as u64;
    let ne = t.n_entries as usize;
    let mut e = 0usize;
    let mut side = 0usize;
    while side < n_sides {
        let mut wt_dot = DenseDot::new();
        let mut tag_dot = DenseDot::new();
        let mut side_mask = 0u64;
        // Entries of this side.
        while e < ne && rd_u8(b, t.entries_at + ENTRY_BYTES * e) as usize == side {
            let g_lo = rd_u8(b, t.entries_at + ENTRY_BYTES * e + 3) as usize;
            let mut sh = [0u64; 5];
            let mut sd = [0u64; 5];
            let mut sw = [0u64; 5];
            let mut group_mask = 0u64;
            while e < ne {
                let at = t.entries_at + ENTRY_BYTES * e;
                if rd_u8(b, at) as usize != side || rd_u8(b, at + 3) as usize != g_lo {
                    break;
                }
                let block = rd_u16(b, at + 1) as usize;
                let delta = rd_u32(b, at + 4) as u64;
                let win = rd_u8(b, at + 8) as usize;
                let cond = rd_u8(b, at + 9);
                let h = hi[block].0;
                let mut l = 0usize;
                while l < 5 {
                    let hl = h[l] as u64;
                    sh[l] += hl;
                    sd[l] += hl * delta;
                    scratch[win][l] += hl;
                    l += 1;
                }
                group_mask |= 1u64 << (win as u32);
                let active = if cond == COND_ALWAYS {
                    true
                } else {
                    let p = rd_u16(b, at + 10) as usize;
                    let bit = rd_u32(publics, 4 * p);
                    if cond == COND_SET {
                        bit == 1
                    } else {
                        bit == 0
                    }
                };
                if active {
                    acc_add(&mut sw, hi[block]);
                }
                e += 1;
            }
            let low = lo[g_lo];
            // Tag sum: sum h * (tag_base + delta) = fold(sum h) * tag_base + sum h * delta.
            let tag_sum = Quintic([
                red_u64(fold_m31(sh[0]) * tag_base + sd[0]),
                red_u64(fold_m31(sh[1]) * tag_base + sd[1]),
                red_u64(fold_m31(sh[2]) * tag_base + sd[2]),
                red_u64(fold_m31(sh[3]) * tag_base + sd[3]),
                red_u64(fold_m31(sh[4]) * tag_base + sd[4]),
            ]);
            tag_dot.push(low, tag_sum);
            wt_dot.push(low, reduce5(&sw));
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
            side_mask |= group_mask;
        }
        out.w[side] = wt_dot.finish();
        let tag_acc = tag_dot.finish();
        // Per challenge: v = tag part + sum_w coeff_w * W_w.
        let mut coeff = [F::ZERO; 64];
        let mut w = 0usize;
        while w < nw {
            if (side_mask >> (w as u32)) & 1 == 1 {
                coeff[w] = reduce5(&scratch[nw + w]);
                scratch[nw + w] = [0u64; 5];
            }
            w += 1;
        }
        let mut j = 0usize;
        while j < k {
            let mut d = DenseDot::new();
            let mut w = 0usize;
            while w < nw {
                if (side_mask >> (w as u32)) & 1 == 1 {
                    d.push(coeff[w], wins[j * 64 + w]);
                }
                w += 1;
            }
            out.v[side * 4 + j] = tag_acc.add(d.finish());
            j += 1;
        }
        side += 1;
    }
    out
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
    while side < n_sides {
        let mut wt_dot = DenseDot::new();
        let mut tag_dot = DenseDot::new();
        let mut side_mask = 0u64;
        while r < nr && tb[p] as usize == side {
            let g_lo = tb[p + 1];
            let mut hsum = [0u64; 5];
            let mut dsum = [0u64; 5];
            // Row sums of the runs whose condition fails; the weight sum of
            // the group is `hsum - off` (every run's sum is in `hsum`).
            let mut off = [0u64; 5];
            while r < nr && tb[p] as usize == side && tb[p + 1] == g_lo {
                let win = tb[p + 2];
                let (mut r0, mut r1, mut r2, mut r3, mut r4) = (0u64, 0u64, 0u64, 0u64, 0u64);
                while r < nr && tb[p] as usize == side && tb[p + 1] == g_lo && tb[p + 2] == win {
                    let cond = tb[p + 3];
                    let cp = rd_u16(tb, p + 4) as usize;
                    let count = rd_u16(tb, p + 6) as usize;
                    p += RUN_BYTES;
                    let run = &tb[p..p + RUN_ENTRY_BYTES * count];
                    p += RUN_ENTRY_BYTES * count;
                    let before = [r0, r1, r2, r3, r4];
                    let (mut d0, mut d1, mut d2, mut d3, mut d4) = (dsum[0], dsum[1], dsum[2], dsum[3], dsum[4]);
                    for c in run.chunks_exact(RUN_ENTRY_BYTES) {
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
                    dsum = [d0, d1, d2, d3, d4];
                    if cond != COND_ALWAYS {
                        let bit = rd_u32(publics, 4 * cp);
                        if (bit == 1) != (cond == COND_SET) {
                            off[0] += r0 - before[0];
                            off[1] += r1 - before[1];
                            off[2] += r2 - before[2];
                            off[3] += r3 - before[3];
                            off[4] += r4 - before[4];
                        }
                    }
                    r += 1;
                }
                let g = [r0, r1, r2, r3, r4];
                acc_add_raw(&mut hsum, &g);
                let m = reduce5(&g).mul_raw(lo[g_lo as usize]);
                acc_add_raw(&mut scratch[win as usize], &m);
                side_mask |= 1u64 << (win as u32);
            }
            let asum = [hsum[0] - off[0], hsum[1] - off[1], hsum[2] - off[2], hsum[3] - off[3], hsum[4] - off[4]];
            let low = lo[g_lo as usize];
            let tag_sum = Quintic([
                red_u64(fold_m31(hsum[0]) * tag_base + dsum[0]),
                red_u64(fold_m31(hsum[1]) * tag_base + dsum[1]),
                red_u64(fold_m31(hsum[2]) * tag_base + dsum[2]),
                red_u64(fold_m31(hsum[3]) * tag_base + dsum[3]),
                red_u64(fold_m31(hsum[4]) * tag_base + dsum[4]),
            ]);
            tag_dot.push(low, tag_sum);
            wt_dot.push(low, reduce5(&asum));
        }
        out.w[side] = wt_dot.finish();
        let tag_acc = tag_dot.finish();
        // Reduce each used window sum once (in place), then one dot product
        // over the used windows per challenge.
        let mut w = 0usize;
        while w < nw {
            if (side_mask >> (w as u32)) & 1 == 1 {
                let f = reduce5(&scratch[w]).0;
                scratch[w] = [f[0] as u64, f[1] as u64, f[2] as u64, f[3] as u64, f[4] as u64];
            }
            w += 1;
        }
        let mut j = 0usize;
        while j < k {
            let mut d = DenseDot::new();
            let mut w = 0usize;
            while w < nw {
                if (side_mask >> (w as u32)) & 1 == 1 {
                    let s = &scratch[w];
                    d.push(Quintic([s[0] as u32, s[1] as u32, s[2] as u32, s[3] as u32, s[4] as u32]), wins[j * 64 + w]);
                }
                w += 1;
            }
            out.v[side * 4 + j] = tag_acc.add(d.finish());
            j += 1;
        }
        let mut w = 0usize;
        while w < nw {
            scratch[w] = [0u64; 5];
            w += 1;
        }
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
