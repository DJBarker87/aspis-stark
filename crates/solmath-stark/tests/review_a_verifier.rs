//! Independent pre-release review A, Step 3:
//! Verifier acceptance and comprehensive structural mutation rejection across
//! real Fibonacci proof vectors and zero-trace proofs covering `NoZk`,
//! `AirWeights::Prefix`, and `AirWeights::Declared` (Pairs and Table).

use solmath_stark::config::MAX_DIGITS;
use solmath_stark::domain::{correction, doublem, fibre_point, line_node, mulm};
use solmath_stark::field::F;
use solmath_stark::layout::{Layout, FOLDED_LEAF_BYTES, F_BYTES, G_BYTES, RECORD_HEADER};
use solmath_stark::masking::AirWeights;
use solmath_stark::{
    verify, verify_recording, AirBinding, Challenges, Config, ConstraintEvaluator, Digest32, Error, EvalError, NoZk,
    RowOffset, ZkLayout, ZkWeights,
};
use sha2::{Digest as _, Sha256};

#[derive(Clone, Copy)]
struct Sha;
impl Digest32 for Sha {
    fn digest(&self, parts: &[&[u8]]) -> [u8; 32] {
        let mut h = Sha256::new();
        for p in parts {
            h.update(p);
        }
        h.finalize().into()
    }
}

fn lift(k: u32) -> F {
    F([k, 0, 0, 0, 0])
}

fn rowsel(x: &[F], n: usize, row: u32) -> F {
    let mut acc = F::ONE;
    for j in 0..n {
        let bit = (row >> (n - 1 - j)) & 1;
        acc = acc.mul(if bit == 1 { x[j] } else { F::ONE.sub(x[j]) });
    }
    acc
}

fn eq_poly(z: &[F], a: &[F]) -> F {
    let mut acc = F::ONE;
    for i in 0..z.len() {
        let p = z[i].mul(a[i]);
        acc = acc.mul(F::ONE.sub(z[i]).sub(a[i]).add(p.add(p)));
    }
    acc
}

struct Fib;
impl ConstraintEvaluator for Fib {
    fn evaluate(&self, cfg: &Config, public: &[&[u8]], claims: &[F], point: &[F], ch: &[F]) -> Result<F, EvalError> {
        let n = cfg.log_rows as usize;
        let cols = cfg.cols();
        let pubs: Vec<u8> = public.concat();
        if pubs.len() != 12 || claims.len() != 2 * cols || point.len() != n || ch.len() < n + 5 {
            return Err(EvalError);
        }
        let p = |i: usize| lift(u32::from_le_bytes(pubs[4 * i..4 * i + 4].try_into().unwrap()));
        let (a, b, a1, b1) = (claims[0], claims[1], claims[cols], claims[cols + 1]);
        let first = rowsel(point, n, 0);
        let last = rowsel(point, n, (1u32 << n) - 1);
        let not_last = F::ONE.sub(last);
        let c = [
            not_last.mul(a1.sub(b)),
            not_last.mul(b1.sub(a.add(b))),
            first.mul(a.sub(p(0))),
            first.mul(b.sub(p(1))),
            last.mul(b.sub(p(2))),
        ];
        let theta = ch[4];
        let mut comp = F::ZERO;
        for i in (0..5).rev() {
            comp = comp.mul(theta).add(c[i]);
        }
        Ok(eq_poly(&ch[5..5 + n], point).mul(comp))
    }
}

fn fib_config(n: u32, b: u32, q: usize, air_hash: [u8; 32]) -> Config<'static> {
    let mut tau = [0u8; MAX_DIGITS];
    for d in 0..(n / 2) as usize {
        tau[d] = d as u8;
    }
    let depth = (n + b - 2) as usize;
    Config {
        log_rows: n,
        base_cols: 2,
        c2_ext_cols: 1,
        c1_ext_cols: 1,
        points: [RowOffset::Current, RowOffset::Next, RowOffset::Current, RowOffset::Current],
        num_points: 2,
        tau,
        pre_c2_challenges: 4,
        post_c2_challenges: n as usize + 2,
        zk: Some(ZkLayout { mask_col: 3 }),
        sumcheck_degree: n as usize + 2,
        log_blowup: b,
        queries: q,
        query_blocks: 8,
        query_draws: 64,
        ood_points: 2,
        ood_max_attempts: 16,
        slot_nodes: [q * depth; 3],
        fold_log_arity: [2, 2],
        magic: *b"ASPISAIR",
        variant: 1,
        seed_domain: b"ASPIS-STARK:TEST:SEED",
        opening_domain: b"ASPIS-STARK:TEST:OPENING",
        air_binding: AirBinding::Hash(air_hash),
    }
}

fn load_fib(name: &str, n: u32, b: u32, q: usize) -> (Config<'static>, Vec<u8>, Vec<u8>, Vec<u8>) {
    let dir = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/vectors").join(name);
    let air = std::fs::read(dir.join("air.bin")).unwrap();
    let cfg = fib_config(n, b, q, Sha.digest(&[&air]));
    cfg.validate().unwrap();
    let public = std::fs::read(dir.join("public.bin")).unwrap();
    let proof = std::fs::read(dir.join("proof.bin")).unwrap();
    (cfg, air, public, proof)
}

/// Helper: mutate a canonical u32 word inside `proof` at `off` by XOR 1 (stays < P if carefully flipped),
/// or set it to non-canonical `0x7fff_ffff` (`== P`).
fn flip_canonical_u32(proof: &[u8], off: usize) -> Vec<u8> {
    let mut m = proof.to_vec();
    let v = u32::from_le_bytes(m[off..off + 4].try_into().unwrap());
    let next = if v + 1 < 0x7fff_ffff { v + 1 } else { v - 1 };
    m[off..off + 4].copy_from_slice(&next.to_le_bytes());
    m
}

fn set_noncanonical_u32(proof: &[u8], off: usize) -> Vec<u8> {
    let mut m = proof.to_vec();
    m[off..off + 4].copy_from_slice(&0x7fff_ffffu32.to_le_bytes());
    m
}

fn flip_byte(proof: &[u8], off: usize) -> Vec<u8> {
    let mut m = proof.to_vec();
    m[off] ^= 1;
    m
}

/// Systematically mutate EVERY structural element of a valid proof and confirm rejection.
fn assert_every_structural_element_rejected<E: ConstraintEvaluator, Z: ZkWeights>(
    label: &str,
    cfg: &Config,
    public: &[u8],
    proof: &[u8],
    eval: &E,
    zk: &Z,
) {
    assert_eq!(verify(cfg, &[public], proof, eval, zk, Sha), Ok(()), "{label}: baseline must pass");
    let lay = Layout::new(cfg);
    assert_eq!(proof.len(), lay.proof_bytes, "{label}: layout size");

    // 1. Lengths: empty, truncated by 1, half, extended by 1.
    assert_eq!(verify(cfg, &[public], &[], eval, zk, Sha), Err(Error::Parse), "{label}: empty proof");
    assert_eq!(
        verify(cfg, &[public], &proof[..proof.len() - 1], eval, zk, Sha),
        Err(Error::Parse),
        "{label}: truncated by 1"
    );
    assert_eq!(
        verify(cfg, &[public], &proof[..proof.len() / 2], eval, zk, Sha),
        Err(Error::Parse),
        "{label}: half length"
    );
    let mut ext = proof.to_vec();
    ext.push(0);
    assert_eq!(verify(cfg, &[public], &ext, eval, zk, Sha), Err(Error::Parse), "{label}: extended by 1");

    // 2. Header: magic (all 8 bytes), variant (byte 8), reserved zero bytes (9..16).
    for i in 0..16 {
        assert_eq!(
            verify(cfg, &[public], &flip_byte(proof, i), eval, zk, Sha),
            Err(Error::Parse),
            "{label}: header byte {i}"
        );
    }

    // 3. Semantic section: c1_root, every row's tag + length, c2_root, mask-sum row, sumcheck rounds, claims row.
    // c1_root at [off_semantic .. off_semantic + 32].
    assert!(verify(cfg, &[public], &flip_byte(proof, lay.off_semantic), eval, zk, Sha).is_err(), "{label}: c1_root[0]");
    assert!(verify(cfg, &[public], &flip_byte(proof, lay.off_semantic + 31), eval, zk, Sha).is_err(), "{label}: c1_root[31]");

    let mut at = lay.off_semantic + 32;
    for row in 0..=lay.claims_row {
        let (_, size) = lay.row_shape(cfg, row).unwrap();
        // Record tag byte and length bytes.
        assert_eq!(
            verify(cfg, &[public], &flip_byte(proof, at), eval, zk, Sha),
            Err(Error::Semantic),
            "{label}: semantic row {row} tag"
        );
        assert_eq!(
            verify(cfg, &[public], &flip_byte(proof, at + 1), eval, zk, Sha),
            Err(Error::Semantic),
            "{label}: semantic row {row} len"
        );
        let pay = at + RECORD_HEADER;
        if row == lay.c2_row {
            assert!(verify(cfg, &[public], &flip_byte(proof, pay), eval, zk, Sha).is_err(), "{label}: c2_root[0]");
            assert!(verify(cfg, &[public], &flip_byte(proof, pay + 31), eval, zk, Sha).is_err(), "{label}: c2_root[31]");
        } else if cfg.zk.is_some() && row + 1 == lay.first_round_row {
            // Mask-sum row payload (1 F = 20 bytes).
            assert!(
                verify(cfg, &[public], &flip_canonical_u32(proof, pay), eval, zk, Sha).is_err(),
                "{label}: mask-sum canonical flip"
            );
            assert_eq!(
                verify(cfg, &[public], &set_noncanonical_u32(proof, pay), eval, zk, Sha),
                Err(Error::Semantic),
                "{label}: mask-sum non-canonical"
            );
        } else if row >= lay.first_round_row && row < lay.claims_row {
            // Sumcheck round coefficients: first (c0), second (c2), last (c_deg).
            for coeff_idx in [0usize, 1, cfg.sumcheck_degree - 1] {
                let off = pay + coeff_idx * F_BYTES;
                assert!(
                    verify(cfg, &[public], &flip_canonical_u32(proof, off), eval, zk, Sha).is_err(),
                    "{label}: round {row} coeff {coeff_idx} canonical"
                );
                assert_eq!(
                    verify(cfg, &[public], &set_noncanonical_u32(proof, off), eval, zk, Sha),
                    Err(Error::Semantic),
                    "{label}: round {row} coeff {coeff_idx} non-canonical"
                );
            }
        } else if row == lay.claims_row {
            // Claims row: every claim set (including mask claim set) and first/last/mask column.
            let sets = cfg.claim_sets();
            for s in 0..sets {
                for c in [0usize, lay.cols - 1] {
                    let off = pay + (s * lay.cols + c) * F_BYTES;
                    assert!(
                        verify(cfg, &[public], &flip_canonical_u32(proof, off), eval, zk, Sha).is_err(),
                        "{label}: claim set {s} col {c} canonical"
                    );
                    assert_eq!(
                        verify(cfg, &[public], &set_noncanonical_u32(proof, off), eval, zk, Sha),
                        Err(Error::Semantic),
                        "{label}: claim set {s} col {c} non-canonical"
                    );
                }
            }
        }
        at += RECORD_HEADER + size;
    }

    // 4. OOD evaluations.
    for k in 0..cfg.ood_points {
        for c in [0usize, lay.cols - 1] {
            let off = lay.off_ood + (k * lay.cols + c) * F_BYTES;
            assert!(
                verify(cfg, &[public], &flip_canonical_u32(proof, off), eval, zk, Sha).is_err(),
                "{label}: OOD pt {k} col {c} canonical"
            );
            assert_eq!(
                verify(cfg, &[public], &set_noncanonical_u32(proof, off), eval, zk, Sha),
                Err(Error::Parse),
                "{label}: OOD pt {k} col {c} non-canonical"
            );
        }
    }

    // 5. Boundary claim (when zk is enabled).
    if cfg.zk.is_some() {
        assert!(
            verify(cfg, &[public], &flip_canonical_u32(proof, lay.off_inactive), eval, zk, Sha).is_err(),
            "{label}: boundary lo canonical"
        );
        assert!(
            verify(cfg, &[public], &flip_canonical_u32(proof, lay.off_inactive + 20), eval, zk, Sha).is_err(),
            "{label}: boundary hi canonical"
        );
        assert_eq!(
            verify(cfg, &[public], &set_noncanonical_u32(proof, lay.off_inactive), eval, zk, Sha),
            Err(Error::Parse),
            "{label}: boundary non-canonical"
        );
    }

    // 6. Fold round 0 (6 G coeffs) & Folded root & Fold round 1 (6 G coeffs).
    for c in 0..6 {
        let o0 = lay.off_round0 + c * G_BYTES;
        assert!(verify(cfg, &[public], &flip_canonical_u32(proof, o0), eval, zk, Sha).is_err(), "{label}: round0[{c}]");
        assert_eq!(verify(cfg, &[public], &set_noncanonical_u32(proof, o0), eval, zk, Sha), Err(Error::Parse), "{label}: round0[{c}] noncan");
        let o1 = lay.off_round1 + c * G_BYTES;
        assert!(verify(cfg, &[public], &flip_canonical_u32(proof, o1), eval, zk, Sha).is_err(), "{label}: round1[{c}]");
        assert_eq!(verify(cfg, &[public], &set_noncanonical_u32(proof, o1), eval, zk, Sha), Err(Error::Parse), "{label}: round1[{c}] noncan");
    }
    assert!(verify(cfg, &[public], &flip_byte(proof, lay.off_folded_root), eval, zk, Sha).is_err(), "{label}: folded_root[0]");
    assert!(verify(cfg, &[public], &flip_byte(proof, lay.off_folded_root + 31), eval, zk, Sha).is_err(), "{label}: folded_root[31]");

    // 7. Final polynomial (first, middle, last G element).
    let flen = cfg.final_len();
    for idx in [0usize, flen / 2, flen - 1] {
        let off = lay.off_final + idx * G_BYTES;
        assert!(verify(cfg, &[public], &flip_canonical_u32(proof, off), eval, zk, Sha).is_err(), "{label}: final[{idx}] lo");
        assert!(verify(cfg, &[public], &flip_canonical_u32(proof, off + 20), eval, zk, Sha).is_err(), "{label}: final[{idx}] hi");
        assert_eq!(verify(cfg, &[public], &set_noncanonical_u32(proof, off), eval, zk, Sha), Err(Error::Parse), "{label}: final[{idx}] noncan");
    }

    // 8. Query openings (first and last query: C1 leaf, C2 leaf, C1 salt, C2 salt, folded leaf, folded salt).
    for q in [0usize, cfg.queries - 1] {
        let base = lay.off_openings + q * lay.opening;
        let c1_off = base;
        let c2_off = base + lay.c1_leaf;
        let s1_off = c2_off + lay.c2_leaf;
        let s2_off = s1_off + 32;
        let fl_off = s2_off + 32;
        let fs_off = fl_off + FOLDED_LEAF_BYTES;

        assert!(verify(cfg, &[public], &flip_canonical_u32(proof, c1_off), eval, zk, Sha).is_err(), "{label}: q{q} c1 leaf");
        assert_eq!(verify(cfg, &[public], &set_noncanonical_u32(proof, c1_off), eval, zk, Sha), Err(Error::Parse), "{label}: q{q} c1 noncan");
        assert!(verify(cfg, &[public], &flip_canonical_u32(proof, c2_off), eval, zk, Sha).is_err(), "{label}: q{q} c2 leaf");
        assert_eq!(verify(cfg, &[public], &set_noncanonical_u32(proof, c2_off), eval, zk, Sha), Err(Error::Parse), "{label}: q{q} c2 noncan");
        assert!(verify(cfg, &[public], &flip_byte(proof, s1_off), eval, zk, Sha).is_err(), "{label}: q{q} c1 salt");
        assert!(verify(cfg, &[public], &flip_byte(proof, s2_off), eval, zk, Sha).is_err(), "{label}: q{q} c2 salt");
        assert!(verify(cfg, &[public], &flip_canonical_u32(proof, fl_off), eval, zk, Sha).is_err(), "{label}: q{q} folded leaf");
        assert_eq!(verify(cfg, &[public], &set_noncanonical_u32(proof, fl_off), eval, zk, Sha), Err(Error::Parse), "{label}: q{q} folded noncan");
        assert!(verify(cfg, &[public], &flip_byte(proof, fs_off), eval, zk, Sha).is_err(), "{label}: q{q} folded salt");
    }

    // 9. Merkle paths (slots 0, 1, 2): first node AND trailing unused padding byte.
    for slot in 0..3 {
        let start = lay.slot_off[slot];
        let end = lay.slot_off[slot + 1];
        assert!(verify(cfg, &[public], &flip_byte(proof, start), eval, zk, Sha).is_err(), "{label}: merkle slot {slot} first node");
        // Last byte of the slot is either a used node or trailing zero padding; either way flipping MUST reject!
        assert!(verify(cfg, &[public], &flip_byte(proof, end - 1), eval, zk, Sha).is_err(), "{label}: merkle slot {slot} tail/padding");
    }

    // 10. Final sumcheck certificate (each round's c0 and c2).
    for r in 0..cfg.final_rounds() {
        let off = lay.off_certificate + r * 2 * G_BYTES;
        assert!(verify(cfg, &[public], &flip_canonical_u32(proof, off), eval, zk, Sha).is_err(), "{label}: cert round {r} c0");
        assert!(verify(cfg, &[public], &flip_canonical_u32(proof, off + G_BYTES), eval, zk, Sha).is_err(), "{label}: cert round {r} c2");
        assert_eq!(verify(cfg, &[public], &set_noncanonical_u32(proof, off), eval, zk, Sha), Err(Error::Parse), "{label}: cert round {r} noncan");
    }

    // 11. Geometry hints (first and last query, all 5 inverses).
    for q in [0usize, cfg.queries - 1] {
        for inv_k in 0..5 {
            let off = lay.off_geometry + q * 20 + inv_k * 4;
            assert_eq!(
                verify(cfg, &[public], &flip_canonical_u32(proof, off), eval, zk, Sha),
                Err(Error::Query),
                "{label}: geo q{q} inv {inv_k}"
            );
            assert_eq!(
                verify(cfg, &[public], &set_noncanonical_u32(proof, off), eval, zk, Sha),
                Err(Error::Query),
                "{label}: geo q{q} inv {inv_k} noncan"
            );
        }
    }

    // 12. Public inputs & AIR binding mutations.
    if !public.is_empty() {
        let mut p2 = public.to_vec();
        p2[0] ^= 1;
        assert!(verify(cfg, &[&p2], proof, eval, zk, Sha).is_err(), "{label}: mutated public[0]");
        let mut p_ext = public.to_vec();
        p_ext.push(0);
        assert!(verify(cfg, &[&p_ext], proof, eval, zk, Sha).is_err(), "{label}: extended public");
        assert!(verify(cfg, &[&public[..public.len() - 1]], proof, eval, zk, Sha).is_err(), "{label}: truncated public");
    }
    // > MAX_PUBLIC_PIECES (13 slices) rejected with Error::Config.
    let many_pieces: [&[u8]; 13] = [&[]; 13];
    assert_eq!(verify(cfg, &many_pieces, proof, eval, zk, Sha), Err(Error::Config), "{label}: 13 public pieces");

    // Mutate AIR binding.
    let mut cfg_alt = *cfg;
    cfg_alt.air_binding = match cfg.air_binding {
        AirBinding::Hash(mut h) => {
            h[0] ^= 1;
            AirBinding::Hash(h)
        }
        AirBinding::None => AirBinding::Hash([0x55; 32]),
    };
    assert!(verify(&cfg_alt, &[public], proof, eval, zk, Sha).is_err(), "{label}: mutated air_binding");
    if matches!(cfg.air_binding, AirBinding::Hash(_)) {
        cfg_alt.air_binding = AirBinding::None;
        assert!(verify(&cfg_alt, &[public], proof, eval, zk, Sha).is_err(), "{label}: stripped air_binding");
    }
}

#[test]
fn real_fibonacci_proofs_every_structural_mutation_rejected() {
    let (cfg13, _air13, pub13, proof13) = load_fib("fib_n10_b13_q21", 10, 13, 21);
    let (cfg14, _air14, pub14, proof14) = load_fib("fib_n10_b14_q19", 10, 14, 19);

    assert_every_structural_element_rejected("fib_n10_b13_q21", &cfg13, &pub13, &proof13, &Fib, &NoZk);
    assert_every_structural_element_rejected("fib_n10_b14_q19", &cfg14, &pub14, &proof14, &Fib, &NoZk);

    // Cross-description replay: valid proof from one shape against the other shape's config.
    assert!(verify(&cfg14, &[&pub13], &proof13, &Fib, &NoZk, Sha).is_err());
    assert!(verify(&cfg13, &[&pub14], &proof14, &Fib, &NoZk, Sha).is_err());
}

// --- Zero-trace proof builder for testing NoZk, Prefix, and Declared weights ---

struct ZeroEval;
impl ConstraintEvaluator for ZeroEval {
    fn evaluate(&self, cfg: &Config, _public: &[&[u8]], claims: &[F], _point: &[F], ch: &[F]) -> Result<F, EvalError> {
        if claims.len() != cfg.num_points * cfg.cols() {
            return Err(EvalError);
        }
        Ok(ch[0].mul(claims[0].sub(claims[cfg.cols()])))
    }
}

fn inv_m31(x: u32) -> u32 {
    let mut r = 1u32;
    let mut b = x;
    let mut e = 0x7fff_ffffu32 - 2;
    while e != 0 {
        if e & 1 != 0 {
            r = mulm(r, b);
        }
        b = mulm(b, b);
        e >>= 1;
    }
    r
}

fn parent_hash(l: &[u8; 32], r: &[u8; 32]) -> [u8; 32] {
    Sha.digest(&[&[0x52, 2], l, r])
}

fn uniform_root(leaf: [u8; 32], levels: usize) -> [u8; 32] {
    let mut h = leaf;
    for _ in 0..levels {
        h = parent_hash(&h, &h);
    }
    h
}

fn uniform_nodes(leaf: [u8; 32], levels: usize, indices: &[u32]) -> Vec<u8> {
    let mut ix: Vec<u32> = indices.to_vec();
    ix.sort();
    ix.dedup();
    let mut level_hash = leaf;
    let mut out = Vec::new();
    for _ in 0..levels {
        let mut next = Vec::new();
        let mut i = 0;
        while i < ix.len() {
            let p = ix[i] >> 1;
            if i + 1 < ix.len() && ix[i + 1] >> 1 == p {
                i += 2;
            } else {
                out.extend_from_slice(&level_hash);
                i += 1;
            }
            next.push(p);
        }
        ix = next;
        level_hash = parent_hash(&level_hash, &level_hash);
    }
    out
}

fn build_zero_proof<Z: ZkWeights>(cfg: &Config, public: &[u8], zk: &Z) -> Vec<u8> {
    let lay = Layout::new(cfg);
    let levels = cfg.tree_levels();
    let c1_leaf = Sha.digest(&[&[0x10, 0x71], &vec![0u8; lay.c1_leaf + 32]]);
    let c2_leaf = Sha.digest(&[&[0x10, 0xf1], &vec![0u8; lay.c2_leaf + 32]]);
    let fl_leaf = Sha.digest(&[&[0x10, 0x72], &vec![0u8; FOLDED_LEAF_BYTES + 32]]);
    let c1_root = uniform_root(c1_leaf, levels);
    let c2_root = uniform_root(c2_leaf, levels);
    let fl_root = uniform_root(fl_leaf, levels);

    let mut proof = vec![0u8; lay.proof_bytes];
    proof[..8].copy_from_slice(&cfg.magic);
    proof[8] = cfg.variant;
    proof[lay.off_semantic..lay.off_semantic + 32].copy_from_slice(&c1_root);
    let mut at = lay.off_semantic + 32;
    for row in 0..=lay.claims_row {
        let (tag, size) = lay.row_shape(cfg, row).unwrap();
        proof[at] = tag;
        proof[at + 1..at + 5].copy_from_slice(&(size as u32).to_le_bytes());
        if row == lay.c2_row {
            proof[at + 5..at + 37].copy_from_slice(&c2_root);
        }
        at += RECORD_HEADER + size;
    }
    proof[lay.off_folded_root..lay.off_folded_root + 32].copy_from_slice(&fl_root);

    let mut ch = Challenges::default();
    let _ = verify_recording(cfg, &[public], &proof, &ZeroEval, zk, Sha, &mut ch);
    assert_eq!(ch.queries.len(), cfg.queries);

    let corr = correction(cfg.log_rows + cfg.log_blowup);
    for (i, &u) in ch.queries.iter().enumerate() {
        let u = u as usize;
        let (cx, cy) = fibre_point(u, corr);
        let lx = line_node(u / 4 * 4, corr);
        let ly = line_node(u / 4 * 4 + 3, corr);
        let z = doublem(lx);
        let off = lay.off_geometry + i * 20;
        for (k, v) in [cx, cy, lx, ly, z].iter().enumerate() {
            proof[off + 4 * k..off + 4 * k + 4].copy_from_slice(&inv_m31(*v).to_le_bytes());
        }
    }
    let c1_nodes = uniform_nodes(c1_leaf, levels, &ch.queries);
    let c2_nodes = uniform_nodes(c2_leaf, levels, &ch.queries);
    let q_fl: Vec<u32> = ch.queries.iter().map(|&u| u >> 2).collect();
    let fl_nodes = uniform_nodes(fl_leaf, levels, &q_fl);
    proof[lay.slot_off[0]..lay.slot_off[0] + c1_nodes.len()].copy_from_slice(&c1_nodes);
    proof[lay.slot_off[1]..lay.slot_off[1] + c2_nodes.len()].copy_from_slice(&c2_nodes);
    proof[lay.slot_off[2]..lay.slot_off[2] + fl_nodes.len()].copy_from_slice(&fl_nodes);
    proof
}

#[test]
fn prefix_and_declared_weights_structural_mutations_rejected() {
    let mut tau = [0u8; MAX_DIGITS];
    tau[..4].copy_from_slice(&[0, 1, 2, 3]);
    let cfg = Config {
        log_rows: 8,
        base_cols: 3,
        c2_ext_cols: 2,
        c1_ext_cols: 1,
        points: [RowOffset::Current, RowOffset::Next, RowOffset::Current, RowOffset::Current],
        num_points: 2,
        tau,
        pre_c2_challenges: 4,
        post_c2_challenges: 10,
        zk: Some(ZkLayout { mask_col: 5 }),
        sumcheck_degree: 5,
        log_blowup: 8,
        queries: 7,
        query_blocks: 4,
        query_draws: 32,
        ood_points: 2,
        ood_max_attempts: 16,
        slot_nodes: [7 * 14; 3],
        fold_log_arity: [2, 2],
        magic: *b"ASTARK03",
        variant: 2,
        seed_domain: b"review-a:seed",
        opening_domain: b"review-a:opening",
        air_binding: AirBinding::Hash([0xab; 32]),
    };
    cfg.validate().unwrap();
    let pub_in = b"review-a-public-input";

    // 1. AirWeights::Prefix
    let proof_prefix = build_zero_proof(&cfg, pub_in, &AirWeights::Prefix);
    assert_every_structural_element_rejected("prefix_zero", &cfg, pub_in, &proof_prefix, &ZeroEval, &AirWeights::Prefix);

    // 2. AirWeights::Declared (kind 0 = Pairs): n=8 -> blocks=16, width=6 (w=3), 1 group word 0x0001, run (0, 2, 8).
    let mut decl_pairs = vec![0u8, 1, 0x01, 0x00];
    decl_pairs.extend_from_slice(&[0u8; 16]);
    decl_pairs.extend_from_slice(&[0, 0, 2, 0, 8]);
    let w_pairs = AirWeights::Declared(&decl_pairs);
    let proof_pairs = build_zero_proof(&cfg, pub_in, &w_pairs);
    assert_every_structural_element_rejected("declared_pairs", &cfg, pub_in, &proof_pairs, &ZeroEval, &w_pairs);

    // 3. AirWeights::Declared (kind 1 = Table): n=8, width=6 -> 48 u16 indices.
    let mut decl_table = vec![1u8, 1, 0x00, 0x80];
    decl_table.extend_from_slice(&[0u8; 16]);
    for j in 0u16..48 {
        decl_table.extend_from_slice(&j.to_le_bytes());
    }
    let w_table = AirWeights::Declared(&decl_table);
    let proof_table = build_zero_proof(&cfg, pub_in, &w_table);
    assert_every_structural_element_rejected("declared_table", &cfg, pub_in, &proof_table, &ZeroEval, &w_table);
}
