//! Verbatim-oracle differential tests for `mask.rs`, `poly.rs`, and `commit.rs`.

mod common;

#[cfg(test)]
#[allow(dead_code, clippy::all)]
mod oracle {
    use solmath_stark::domain::{correction, doublem, fibre_point};
    use solmath_stark::field::ordinary_sample_f;
    use solmath_stark::{Config, Digest32};
    use solmath_stark_prover::commit::{leaf_hash, parent_hash, salt_at, C1_TAG, FOLDED_LEAF_BYTES, FOLDED_TAG};
    use solmath_stark_prover::mask::MASK_COLUMN_DOMAIN;
    use solmath_stark_prover::poly::{m31, mulm, par_ranges, phi_inverse, Domain, P};
    use solmath_stark_prover::{F, M31};

    const UNIFORM_F_LIMIT_LE_U64: [u64; 4] = [
        0x0000_4fff_ffff_dd00,
        0x0000_1bff_ffff_ba00,
        0xffff_ffff_ffff_fba0,
        0xffff_ffff_ffff_ffff,
    ];

    pub fn below_limit(block: &[u8; 32]) -> bool {
        let x: [u64; 4] =
            core::array::from_fn(|i| u64::from_le_bytes(block[8 * i..8 * i + 8].try_into().unwrap()));
        for i in (0..4).rev() {
            if x[i] != UNIFORM_F_LIMIT_LE_U64[i] {
                return x[i] < UNIFORM_F_LIMIT_LE_U64[i];
            }
        }
        false
    }

    pub fn uniform_f<H: Digest32>(hash: H, seed: &[u8; 32], row: u32) -> F {
        let mut t = 0u8;
        loop {
            let b = hash.digest(&[MASK_COLUMN_DOMAIN, seed, &row.to_le_bytes(), &[t]]);
            if below_limit(&b) {
                return ordinary_sample_f(&b);
            }
            t = t.wrapping_add(1);
        }
    }

    pub fn mask_column<H: Digest32>(hash: H, seed: &[u8; 32], log_rows: u32) -> Vec<F> {
        let s = hash.digest(&[b"ASPIS-STARK:PROVER:MASK-SEED", seed]);
        (0..1u32 << log_rows).map(|r| uniform_f(hash, &s, r)).collect()
    }

    pub fn row_of(cfg: &Config, j: usize) -> usize {
        let mut out = 0usize;
        for d in 0..cfg.digits() {
            out |= ((j >> (2 * d)) & 3) << (2 * cfg.tau[d] as usize);
        }
        out
    }

    pub fn to_coeffs<T: Copy>(cfg: &Config, rows: &[T]) -> Vec<T> {
        (0..rows.len()).map(|j| rows[row_of(cfg, j)]).collect()
    }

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

    pub fn mle_at(rows: &[F], eq: &[F]) -> F {
        let mut acc = F::ZERO;
        for (v, e) in rows.iter().zip(eq) {
            acc = acc.add(v.mul(*e));
        }
        acc
    }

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

    pub fn domain_new(cfg: &Config) -> Domain {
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

    pub fn domain_basis_at(dom: &Domain, u: usize) -> Vec<u32> {
        let mut basis = vec![1u32; 1usize << dom.k];
        for d in 0..dom.k {
            let v = dom.lv[d][u >> d];
            let w = 1usize << d;
            for j in 0..w {
                basis[w + j] = mulm(basis[j], v);
            }
        }
        basis
    }

    pub fn domain_eval_block(dom: &Domain, c: &[u32], blk: usize) -> Vec<u32> {
        let k = dom.k;
        let size = 1usize << k;
        let mut buf = c.to_vec();
        let mut tmp = vec![0u32; size];
        let base = blk << k;
        let mut d = k;
        while d > 0 {
            d -= 1;
            let cnt = 1usize << d;
            let len = 1usize << (k - d);
            let len_child = len >> 1;
            let start = base >> d;
            let v = &dom.lv[d][start..start + len];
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
            core::mem::swap(&mut buf, &mut tmp);
        }
        buf
    }

    pub fn tree_from_leaves<H: Digest32 + Sync>(hash: H, leaves: Vec<[u8; 32]>) -> Vec<Vec<[u8; 32]>> {
        let mut levels = vec![leaves];
        while levels.last().unwrap().len() > 1 {
            let prev = levels.last().unwrap();
            let half = prev.len() / 2;
            let parts = par_ranges(half, |lo, hi| {
                (lo..hi).map(|i| parent_hash(hash, &prev[2 * i], &prev[2 * i + 1])).collect::<Vec<_>>()
            });
            levels.push(parts.into_iter().flatten().collect());
        }
        levels
    }

    pub fn commit_fibres<H: Digest32 + Sync>(
        hash: H,
        dom: &Domain,
        lanes: &[[Vec<u32>; 4]],
        tag: u8,
        seed: &[u8; 32],
    ) -> Vec<Vec<[u8; 32]>> {
        let k = dom.k;
        let blocks = dom.fibres() >> k;
        let nl = lanes.len();
        let leaf_bytes = 16 * nl;
        let parts = par_ranges(blocks, |lo, hi| {
            let size = 1usize << k;
            let mut out = Vec::with_capacity((hi - lo) * size);
            let mut leaves = vec![0u8; size * leaf_bytes];
            let mut chv: [Vec<u32>; 4] = core::array::from_fn(|_| vec![0u32; size]);
            for blk in lo..hi {
                for (li, l) in lanes.iter().enumerate() {
                    for c in 0..4 {
                        chv[c] = domain_eval_block(dom, &l[c], blk);
                    }
                    for i in 0..size {
                        let u = (blk << k) + i;
                        let v = phi_inverse(dom.x[u], dom.y[u], [chv[0][i], chv[1][i], chv[2][i], chv[3][i]]);
                        for s in 0..4 {
                            let off = i * leaf_bytes + s * 4 * nl + 4 * li;
                            leaves[off..off + 4].copy_from_slice(&v[s].to_le_bytes());
                        }
                    }
                }
                for i in 0..size {
                    let u = (blk << k) + i;
                    let salt = salt_at(hash, seed, u);
                    out.push(leaf_hash(hash, tag, &leaves[i * leaf_bytes..(i + 1) * leaf_bytes], &salt));
                }
            }
            out
        });
        tree_from_leaves(hash, parts.into_iter().flatten().collect())
    }

    pub fn commit_folded<H: Digest32 + Sync>(
        hash: H,
        dom: &Domain,
        lanes: &[Vec<u32>],
        seed: &[u8; 32],
    ) -> Vec<Vec<[u8; 32]>> {
        let k = dom.k;
        let fibres = dom.fibres();
        let blocks = fibres >> k;
        let active = fibres / 4;
        let parts = par_ranges(blocks, |lo, hi| {
            let size = 1usize << k;
            let per = size / 4;
            let mut out = Vec::with_capacity((hi - lo) * per);
            let mut vals = vec![[0u32; 10]; size];
            for blk in lo..hi {
                for (li, l) in lanes.iter().enumerate() {
                    let buf = domain_eval_block(dom, l, blk);
                    for i in 0..size {
                        vals[i][li] = buf[i];
                    }
                }
                for fl in 0..per {
                    let f = blk * per + fl;
                    let mut leaf = [0u8; FOLDED_LEAF_BYTES];
                    for s in 0..4 {
                        for li in 0..10 {
                            let o = 40 * s + 4 * li;
                            leaf[o..o + 4].copy_from_slice(&vals[4 * fl + s][li].to_le_bytes());
                        }
                    }
                    out.push(leaf_hash(hash, FOLDED_TAG, &leaf, &salt_at(hash, seed, f)));
                }
            }
            out
        });
        let mut leaves: Vec<[u8; 32]> = parts.into_iter().flatten().collect();
        let zero = [0u8; FOLDED_LEAF_BYTES];
        let rest = par_ranges(fibres - active, |lo, hi| {
            (lo..hi).map(|i| leaf_hash(hash, FOLDED_TAG, &zero, &salt_at(hash, seed, active + i))).collect::<Vec<_>>()
        });
        leaves.extend(rest.into_iter().flatten());
        tree_from_leaves(hash, leaves)
    }

    pub fn check_c1_tag() -> u8 {
        C1_TAG
    }
}

use solmath_stark_prover::commit::{
    commit_fibres, commit_folded, fibre_leaf, folded_leaf, folded_value, ChannelLanes, C1_TAG,
};
use solmath_stark_prover::mask::{mask_column, uniform_f};
use solmath_stark_prover::poly::{
    eq_table, eval_poly, interpolate, mle_at, ood_basis, ood_eval, row_of, to_coeffs, Domain,
};
use solmath_stark_prover::{Sha256, F};
use common::fib_config;

fn rand_f(rng: &mut u64) -> F {
    let mut limbs = [0u32; 5];
    for l in &mut limbs {
        *rng ^= *rng << 13;
        *rng ^= *rng >> 7;
        *rng ^= *rng << 17;
        *l = (*rng as u32) % 0x7fff_ffff;
    }
    F(limbs)
}

#[test]
fn mask_poly_commit_differential_oracle() {
    let mut rng = 0x1234_5678_9abc_def1u64;

    // 1. mask: uniform_f and mask_column
    for s in 0..8u8 {
        let seed = [s.wrapping_mul(37); 32];
        assert_eq!(mask_column(Sha256, &seed, 6), oracle::mask_column(Sha256, &seed, 6));
        for row in 0..64u32 {
            assert_eq!(uniform_f(Sha256, &seed, row), oracle::uniform_f(Sha256, &seed, row));
        }
    }

    // 2. poly: row_of, to_coeffs, eq_table, mle_at, ood_basis, ood_eval, interpolate, eval_poly
    for n in [6u32, 8] {
        let cfg = fib_config(n, 2, 8, true);
        let rows = 1usize << n;
        for j in 0..rows {
            assert_eq!(row_of(&cfg, j), oracle::row_of(&cfg, j));
        }
        let vals: Vec<F> = (0..rows).map(|_| rand_f(&mut rng)).collect();
        assert_eq!(to_coeffs(&cfg, &vals), oracle::to_coeffs(&cfg, &vals));

        let x: Vec<F> = (0..n as usize).map(|_| rand_f(&mut rng)).collect();
        let eq_got = eq_table(&x);
        let eq_want = oracle::eq_table(&x);
        assert_eq!(eq_got, eq_want);
        assert_eq!(mle_at(&vals, &eq_got), oracle::mle_at(&vals, &eq_want));

        let ox = rand_f(&mut rng);
        let oy = rand_f(&mut rng);
        let ob_got = ood_basis(ox, n as usize);
        let ob_want = oracle::ood_basis(ox, n as usize);
        assert_eq!(ob_got, ob_want);
        assert_eq!(ood_eval(&vals, &ob_got, oy), oracle::ood_eval(&vals, &ob_want, oy));
    }

    for deg in 1..=16usize {
        let pts: Vec<F> = (0..deg).map(|_| rand_f(&mut rng)).collect();
        let p_got = interpolate(&pts);
        let p_want = oracle::interpolate(&pts);
        assert_eq!(p_got, p_want);
        for _ in 0..8 {
            let x = rand_f(&mut rng);
            assert_eq!(eval_poly(&p_got, x), oracle::eval_poly(&p_want, x));
        }
    }

    // 3. Domain + commit: Domain::{new, basis_at, eval_block}, ChannelLanes, fibre_leaf, commit_fibres, folded_*, commit_folded
    let cfg = fib_config(6, 2, 8, true);
    let dom = Domain::new(&cfg);
    let dom_want = oracle::domain_new(&cfg);
    assert_eq!(dom.x, dom_want.x);
    assert_eq!(dom.y, dom_want.y);
    assert_eq!(dom.lv, dom_want.lv);

    let fibres = dom.fibres();
    for u in 0..fibres {
        assert_eq!(dom.basis_at(u), oracle::domain_basis_at(&dom_want, u));
    }

    let n_rows = 1usize << cfg.log_rows;
    let lanes: Vec<Vec<u32>> = (0..4)
        .map(|_| (0..n_rows).map(|_| rand_f(&mut rng).0[0]).collect())
        .collect();
    let cl = ChannelLanes::new(&lanes);
    let mut buf = Vec::new();
    let mut tmp = Vec::new();
    let blocks = fibres >> dom.k;
    for blk in 0..blocks {
        dom.eval_block(&cl.ch[0][0], blk, &mut buf, &mut tmp);
        assert_eq!(buf, oracle::domain_eval_block(&dom_want, &cl.ch[0][0], blk));
    }

    let seed = [0x5au8; 32];
    let t_fibres = commit_fibres(Sha256, &dom, &cl, C1_TAG, &seed);
    let t_fibres_want = oracle::commit_fibres(Sha256, &dom_want, &cl.ch, C1_TAG, &seed);
    assert_eq!(t_fibres.levels, t_fibres_want);
    for u in [0, 1, 7, fibres - 1] {
        let leaf = fibre_leaf(&dom, &cl, u);
        assert_eq!(leaf.len(), 16 * cl.ch.len());
    }

    // Folded domain (n = 6 -> folded n = 4, k = 2)
    let fcfg = fib_config(4, 4, 8, true);
    let fdom = Domain::new(&fcfg);
    let fsize = 1usize << fdom.k;
    let flanes: Vec<Vec<u32>> = (0..10)
        .map(|_| (0..fsize).map(|_| rand_f(&mut rng).0[0]).collect())
        .collect();
    let t_folded = commit_folded(Sha256, &fdom, &flanes, &seed);
    let t_folded_want = oracle::commit_folded(Sha256, &fdom, &flanes, &seed);
    assert_eq!(t_folded.levels, t_folded_want);
    for f in [0, 1, 3] {
        let _ = folded_leaf(&fdom, &flanes, f);
        let _ = folded_value(&fdom, &flanes, f);
    }
    let mp = t_folded.multiproof(&[0, 1, 5, 14]);
    assert!(!mp.is_empty());
}
