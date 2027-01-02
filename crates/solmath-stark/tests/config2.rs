//! Configuration 2: a small shape unrelated to the payment (256 rows, 5 base columns,
//! one C2 column, two opening points, no mask slots, rate 2^-8, 7 queries, 2 OOD
//! points) with a trivial evaluator.
//!
//! Without a generic prover, the accepted proof here is the proof of the all-zero trace:
//! every committed value, round coefficient, claim and fold value is zero, so the
//! commitments do not depend on the transcript and the test can finish the proof after
//! replaying the transcript (query positions, geometry hints and multiproof nodes). It
//! exercises every parse, transcript, fold, final-sumcheck and Merkle path of the core
//! for this shape, in both seed modes.

use solmath_stark::Digest32;
use solmath_stark::config::MAX_DIGITS;
use solmath_stark::domain::{correction, fibre_point, line_node, mulm, doublem};
use solmath_stark::field::F;
use solmath_stark::layout::Layout;
use solmath_stark::{verify, verify_recording, AirBinding, Challenges, Config, ConstraintEvaluator, Error, EvalError, NoZk, RowOffset};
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

/// "Column 0 is constant": `C = z0 * (col0(row) - col0(row + 1))` with `z0` the first challenge.
struct Trivial;
impl ConstraintEvaluator for Trivial {
    fn evaluate(&self, cfg: &Config, _public: &[&[u8]], claims: &[F], _point: &[F], challenges: &[F]) -> Result<F, EvalError> {
        let cols = cfg.cols();
        if claims.len() != 2 * cols {
            return Err(EvalError);
        }
        Ok(challenges[0].mul(claims[0].sub(claims[cols])))
    }
}

fn config2(binding: AirBinding) -> Config<'static> {
    let mut tau = [0u8; MAX_DIGITS];
    tau[..4].copy_from_slice(&[0, 1, 2, 3]);
    Config {
        log_rows: 8,
        base_cols: 5,
        c2_ext_cols: 1,
        c1_ext_cols: 0,
        points: [RowOffset::Current, RowOffset::Next, RowOffset::Current, RowOffset::Current],
        num_points: 2,
        tau,
        pre_c2_challenges: 1,
        post_c2_challenges: 2,
        zk: None,
        sumcheck_degree: 3,
        log_blowup: 8,
        queries: 7,
        query_blocks: 4,
        query_draws: 32,
        ood_points: 2,
        ood_max_attempts: 16,
        slot_nodes: [7 * 14, 7 * 14, 7 * 14],
        fold_log_arity: [2, 2],
        magic: *b"ASTARK02",
        variant: 7,
        seed_domain: b"aspis-stark:config2",
        opening_domain: b"aspis-stark:config2:opening",
        air_binding: binding,
    }
}

const PUBLIC: &[u8] = b"config-2 public input";

fn inv(x: u32) -> u32 {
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

fn parent(l: &[u8; 32], r: &[u8; 32]) -> [u8; 32] {
    Sha.digest(&[&[0x52, 2], l, r])
}

/// Root of a full tree whose `2^levels` leaves all equal `leaf`.
fn uniform_root(leaf: [u8; 32], levels: usize) -> [u8; 32] {
    let mut h = leaf;
    for _ in 0..levels {
        h = parent(&h, &h);
    }
    h
}

/// Multiproof nodes in verifier order for a tree of identical leaves.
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
        level_hash = parent(&level_hash, &level_hash);
    }
    out
}

fn record(tag: u8, payload: &[u8]) -> Vec<u8> {
    let mut v = vec![tag];
    v.extend_from_slice(&(payload.len() as u32).to_le_bytes());
    v.extend_from_slice(payload);
    v
}

/// The all-zero-trace proof under `cfg`.
fn zero_proof(cfg: &Config) -> Vec<u8> {
    let lay = Layout::new(cfg);
    let levels = cfg.tree_levels();
    let c1_leaf = Sha.digest(&[&[0x10, 0x71], &vec![0u8; lay.c1_leaf], &[0u8; 32]]);
    let c2_leaf = Sha.digest(&[&[0x10, 0xf1], &vec![0u8; lay.c2_leaf], &[0u8; 32]]);
    let folded_leaf = Sha.digest(&[&[0x10, 0x72], &[0u8; 160 + 32]]);
    let (c1_root, c2_root, folded_root) =
        (uniform_root(c1_leaf, levels), uniform_root(c2_leaf, levels), uniform_root(folded_leaf, levels));
    let mut p = vec![0u8; lay.proof_bytes];
    p[..8].copy_from_slice(&cfg.magic);
    p[8] = cfg.variant;
    let mut sem = c1_root.to_vec();
    for row in 0..lay.semantic_rows {
        let (tag, size) = lay.row_shape(cfg, row).unwrap();
        if tag == 1 {
            sem.extend_from_slice(&record(1, &c2_root));
        } else {
            sem.extend_from_slice(&record(tag, &vec![0u8; size]));
        }
    }
    assert_eq!(sem.len(), lay.semantic_bytes);
    p[lay.off_semantic..lay.off_semantic + lay.semantic_bytes].copy_from_slice(&sem);
    p[lay.off_folded_root..lay.off_round1].copy_from_slice(&folded_root);
    // Replay the transcript to learn the queries (the run stops at the geometry check).
    let mut ch = Challenges::default();
    let first = verify_recording(cfg, &[PUBLIC], &p, &Trivial, &NoZk, Sha, &mut ch);
    assert_eq!(first, Err(Error::Query), "the unfinished proof stops at the geometry hints");
    let queries = ch.queries.clone();
    assert_eq!(queries.len(), cfg.queries);
    // Geometry hints.
    let corr = correction(cfg.log_rows + cfg.log_blowup);
    for (i, &q) in queries.iter().enumerate() {
        let u = q as usize;
        let (cx, cy) = fibre_point(u, corr);
        let lx = line_node(u / 4 * 4, corr);
        let ly = line_node(u / 4 * 4 + 3, corr);
        let z = doublem(lx);
        for (k, d) in [cx, cy, lx, ly, z].into_iter().enumerate() {
            let at = lay.off_geometry + 20 * i + 4 * k;
            p[at..at + 4].copy_from_slice(&inv(d).to_le_bytes());
        }
    }
    // Multiproof nodes.
    let n0 = uniform_nodes(c1_leaf, levels, &queries);
    let n1 = uniform_nodes(c2_leaf, levels, &queries);
    let folded: Vec<u32> = queries.iter().map(|q| q >> 2).collect();
    let n2 = uniform_nodes(folded_leaf, levels, &folded);
    for (s, n) in [n0, n1, n2].iter().enumerate() {
        assert!(n.len() <= lay.slot_off[s + 1] - lay.slot_off[s]);
        p[lay.slot_off[s]..lay.slot_off[s] + n.len()].copy_from_slice(n);
    }
    p
}

#[test]
fn config2_shape() {
    let cfg = config2(AirBinding::None);
    cfg.validate().unwrap();
    let lay = Layout::new(&cfg);
    assert_eq!(cfg.cols(), 6);
    assert_eq!(cfg.tree_levels(), 14);
    assert_eq!(cfg.final_len(), 16);
    assert_eq!(lay.semantic_rows, 3 + 8 + 1);
    assert_eq!(lay.opening, 4 * 20 + 4 * 20 + 64 + 160 + 32);
    assert_eq!(
        lay.proof_bytes,
        16 + lay.semantic_bytes + 2 * 6 * 20 + 240 + 32 + 240 + 16 * 40 + 7 * lay.opening + 3 * 98 * 32 + 4 * 2 * 40 + 7 * 20
    );
    // Structural restrictions are enforced.
    let mut bad = cfg;
    bad.log_rows = 9;
    assert_eq!(bad.validate(), Err(Error::Config));
    let mut bad = cfg;
    bad.fold_log_arity = [3, 2];
    assert_eq!(bad.validate(), Err(Error::Config));
    let mut bad = cfg;
    bad.points[0] = RowOffset::Next;
    assert_eq!(bad.validate(), Err(Error::Config));
    let mut bad = cfg;
    bad.tau[1] = 0;
    assert_eq!(bad.validate(), Err(Error::Config));
    // n = 20 with a mask column and an independent zerocheck point: 20 + 2 challenges,
    // semantic rows 22 + 1 + 20 + 1 = 44 <= 64; 43 challenges reach the limit 64.
    let mut big = cfg;
    big.log_rows = 20;
    big.log_blowup = 8;
    for d in 0..10 {
        big.tau[d] = d as u8;
    }
    big.zk = Some(solmath_stark::ZkLayout { mask_col: 5 });
    big.pre_c2_challenges = 0;
    big.post_c2_challenges = 22;
    big.slot_nodes = [7 * 26; 3];
    assert_eq!(big.validate(), Ok(()));
    big.post_c2_challenges = 42;
    assert_eq!(big.semantic_rows(), 64);
    assert_eq!(big.validate(), Ok(()));
    big.post_c2_challenges = 43;
    assert_eq!(big.validate(), Err(Error::Config));
}

#[test]
fn config2_zero_trace_both_modes() {
    let h = Sha.digest(&[b"config-2 air"]);
    for binding in [AirBinding::None, AirBinding::Hash(h)] {
        let cfg = config2(binding);
        let proof = zero_proof(&cfg);
        assert_eq!(verify(&cfg, &[PUBLIC], &proof, &Trivial, &NoZk, Sha), Ok(()), "{binding:?}");
        // The same public input split differently hashes identically.
        assert_eq!(verify(&cfg, &[&PUBLIC[..5], &PUBLIC[5..]], &proof, &Trivial, &NoZk, Sha), Ok(()));
        // Another public input, another transcript: the queries move and the proof fails.
        assert!(verify(&cfg, &[b"other public input"], &proof, &Trivial, &NoZk, Sha).is_err());
        // Every single-bit flip over a spread of positions is rejected.
        let mut rejected = 0;
        for k in 0..600 {
            let at = (k * 7919) % proof.len();
            let mut m = proof.clone();
            m[at] ^= 1 << (k % 8);
            assert!(verify(&cfg, &[PUBLIC], &m, &Trivial, &NoZk, Sha).is_err(), "flip at {at} accepted");
            rejected += 1;
        }
        assert_eq!(rejected, 600);
    }
    // A proof finished under one seed mode is rejected under the other.
    let p_none = zero_proof(&config2(AirBinding::None));
    let p_hash = zero_proof(&config2(AirBinding::Hash(h)));
    assert_ne!(p_none, p_hash);
    assert!(verify(&config2(AirBinding::Hash(h)), &[PUBLIC], &p_none, &Trivial, &NoZk, Sha).is_err());
    assert!(verify(&config2(AirBinding::None), &[PUBLIC], &p_hash, &Trivial, &NoZk, Sha).is_err());
    // A different AIR hash is a different transcript.
    let h2 = Sha.digest(&[b"another air"]);
    assert!(verify(&config2(AirBinding::Hash(h2)), &[PUBLIC], &p_hash, &Trivial, &NoZk, Sha).is_err());
}

#[test]
fn config2_nonzero_claim_rejected() {
    // A nonzero constraint value with zero sumcheck rounds fails the final claim check.
    let cfg = config2(AirBinding::None);
    let mut proof = zero_proof(&cfg);
    let lay = Layout::new(&cfg);
    // Claims row: column 0 at the current point := 1 (canonical); C = z0 * 1 != 0 = final claim.
    let claims_at = lay.off_semantic + lay.semantic_bytes - lay.claims_payload;
    proof[claims_at] = 1;
    assert_eq!(verify(&cfg, &[PUBLIC], &proof, &Trivial, &NoZk, Sha), Err(Error::Semantic));
}

/// Domains above `2^23` (`TABLE_C` factor in the fibre points and geometry hints, fibre
/// indices up to 26 bits, Merkle depth up to 26): zero-trace proofs are accepted and bit
/// flips rejected, up to the limit `n + b = 28`.
#[test]
fn large_domains_zero_trace() {
    for (n, b, q) in [(8u32, 16u32, 5usize), (10, 16, 4), (8, 20, 3)] {
        let mut cfg = config2(AirBinding::None);
        cfg.log_rows = n;
        cfg.log_blowup = b;
        cfg.queries = q;
        cfg.query_draws = 32;
        for d in 0..(n / 2) as usize {
            cfg.tau[d] = d as u8;
        }
        let levels = (n + b - 2) as usize;
        cfg.slot_nodes = [q * levels; 3];
        cfg.validate().unwrap();
        let proof = zero_proof(&cfg);
        assert_eq!(verify(&cfg, &[PUBLIC], &proof, &Trivial, &NoZk, Sha), Ok(()), "n={n} b={b}");
        for k in 0..200 {
            let at = (k * 7919) % proof.len();
            let mut m = proof.clone();
            m[at] ^= 1 << (k % 8);
            assert!(verify(&cfg, &[PUBLIC], &m, &Trivial, &NoZk, Sha).is_err(), "n={n} b={b} flip at {at}");
        }
    }
    let mut cfg = config2(AirBinding::None);
    cfg.log_blowup = 21;
    assert_eq!(cfg.validate(), Err(Error::Config), "n + b = 29");
}
