//! Independent pre-release review A, Step 3 (AIR + verifier core end-to-end):
//! Verifier acceptance and rejection when mutating active-row count (`FLAG_INTERVAL`,
//! `FLAG_ACTIVE_RUNS`), `FLAG_DECLARED` placement/boundary, public inputs, and AIR id.
#![cfg(feature = "builder")]

use solmath_stark::domain::{correction, doublem, fibre_point, line_node, mulm};
use solmath_stark::field::F;
use solmath_stark::layout::{Layout, FOLDED_LEAF_BYTES, RECORD_HEADER};
use solmath_stark::{
    verify, verify_recording, AirBinding, Challenges, Config, ConstraintEvaluator, Digest32, EvalError,
};
use solmath_stark_air::builder::*;
use solmath_stark_air::format::*;
use solmath_stark_air::interface::evaluate_pieces;
use solmath_stark_air::{register, stark_config, view, Air};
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

struct AirEval<'a>(Air<'a>);
impl ConstraintEvaluator for AirEval<'_> {
    fn evaluate(&self, _cfg: &Config, public: &[&[u8]], claims: &[F], point: &[F], ch: &[F]) -> Result<F, EvalError> {
        evaluate_pieces(&self.0, public, claims, point, ch).map_err(|_| EvalError)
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

fn build_zero_air_proof(desc: &[u8], public: &[u8]) -> Vec<u8> {
    let air = view(desc).unwrap();
    let cfg = stark_config(&air, AirBinding::Hash(Sha.digest(&[desc])));
    cfg.validate().unwrap();
    let lay = Layout::new(&cfg);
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
        let (tag, size) = lay.row_shape(&cfg, row).unwrap();
        proof[at] = tag;
        proof[at + 1..at + 5].copy_from_slice(&(size as u32).to_le_bytes());
        if row == lay.c2_row {
            proof[at + 5..at + 37].copy_from_slice(&c2_root);
        }
        at += RECORD_HEADER + size;
    }
    proof[lay.off_folded_root..lay.off_folded_root + 32].copy_from_slice(&fl_root);

    let mut ch = Challenges::default();
    let _ = verify_recording(&cfg, &[public], &proof, &AirEval(air), &air.weights(), Sha, &mut ch);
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

fn zero_witness_air(masked: bool, active: Vec<(u32, u32)>, declared: Option<DeclaredMask>) -> Desc {
    // Constraint: col0 - pub0 = 0 (satisfied on all-zero trace when pub0 = 0).
    let n: u8 = 10;
    let mut p = Prog::new();
    let c0 = p.ldcol(0, 0);
    let p0 = p.ldpub(0);
    let diff = p.sub(c0, p0);
    p.emit(diff);
    let v2 = masked || declared.is_some();
    let mut d = Desc {
        declared,
        version: if v2 { VERSION_2 } else { VERSION_1 },
        masked,
        active,
        runs: false,
        log_rows: n,
        n_base: 2,
        n_c2: 2,
        n_c1: 1,
        openings: vec![IDENTITY],
        tau: (0..n / 2).collect(),
        protocol: Protocol {
            log_blowup: 13,
            queries: 21,
            query_blocks: 8,
            query_draws: 64,
            ood_points: 2,
            ood_max_attempts: 16,
            sumcheck_degree: 5,
            pre_c2: 4,
            post_c2: n + 2,
            zk: Some(4),
            zc: 5,
            theta: 4,
            slot_nodes: [21 * 21; 3],
            fold_log_arity: [2, 2],
            magic: *b"ASPISAIR",
            variant: 1,
            lanes: 0,
            helpers: 0,
            links: 0,
            link_degree: 0,
            seed_domain: b"review-a-air-seed".to_vec(),
            opening_domain: b"review-a-air-open".to_vec(),
        },
        pub_types: vec![PUB_BASE, PUB_BIT],
        consts: vec![],
        poseidon: None,
        rowsets: vec![],
        tables: vec![],
        n_regs: p.next,
        program: p.instrs,
    };
    d.fill_counts();
    d
}

fn verify_air(desc: &[u8], pub_in: &[u8], proof: &[u8]) -> Result<(), solmath_stark::Error> {
    let air = view(desc).unwrap();
    let cfg = stark_config(&air, AirBinding::Hash(Sha.digest(&[desc])));
    verify(&cfg, &[pub_in], proof, &AirEval(air), &air.weights(), Sha)
}

#[test]
fn active_row_count_declared_and_public_mutations_rejected() {
    let pub_zero = [0u8; 8]; // pub0 = 0 (base), pub1 = 0 (bit)

    // 1. FLAG_PREFIX | FLAG_INTERVAL (A = 128)
    let desc_iv128 = encode(&zero_witness_air(true, vec![(0, 128)], None));
    assert!(register(&desc_iv128).is_ok());
    let proof_iv128 = build_zero_air_proof(&desc_iv128, &pub_zero);
    assert_eq!(verify_air(&desc_iv128, &pub_zero, &proof_iv128), Ok(()));

    // Mutate active-row count to A = 127 or A = 129: rejected by verifier!
    let desc_iv127 = encode(&zero_witness_air(true, vec![(0, 127)], None));
    let desc_iv129 = encode(&zero_witness_air(true, vec![(0, 129)], None));
    assert!(register(&desc_iv127).is_ok());
    assert!(register(&desc_iv129).is_ok());
    assert!(verify_air(&desc_iv127, &pub_zero, &proof_iv128).is_err(), "A=127 must reject A=128 proof");
    assert!(verify_air(&desc_iv129, &pub_zero, &proof_iv128).is_err(), "A=129 must reject A=128 proof");

    // Also verify the gate arithmetic itself changes with active-row count A (independent of AIR hash).
    let claims_nz = vec![F([7, 1, 2, 3, 4]); 5];
    let alpha: Vec<F> = (0..10).map(|i| F([10 + i, 2, 3, 5, 7])).collect();
    let ch: Vec<F> = (0..17).map(|i| F([30 + i, 1, 1, 1, 1])).collect();
    let e128 = evaluate_pieces(&view(&desc_iv128).unwrap(), &[&pub_zero], &claims_nz, &alpha, &ch).unwrap();
    let e127 = evaluate_pieces(&view(&desc_iv127).unwrap(), &[&pub_zero], &claims_nz, &alpha, &ch).unwrap();
    let e129 = evaluate_pieces(&view(&desc_iv129).unwrap(), &[&pub_zero], &claims_nz, &alpha, &ch).unwrap();
    assert_ne!(e128, e127, "gate value must depend on A (128 vs 127)");
    assert_ne!(e128, e129, "gate value must depend on A (128 vs 129)");

    // 2. FLAG_PREFIX | FLAG_ACTIVE_RUNS
    let desc_runs = encode(&zero_witness_air(true, vec![(0, 64), (128, 192)], None));
    assert!(register(&desc_runs).is_ok());
    let proof_runs = build_zero_air_proof(&desc_runs, &pub_zero);
    assert_eq!(verify_air(&desc_runs, &pub_zero, &proof_runs), Ok(()));
    let desc_runs_alt = encode(&zero_witness_air(true, vec![(0, 64), (128, 193)], None));
    assert!(register(&desc_runs_alt).is_ok());
    assert!(verify_air(&desc_runs_alt, &pub_zero, &proof_runs).is_err());
    // Cross-description replay: INTERVAL proof under ACTIVE_RUNS description and vice versa.
    assert!(verify_air(&desc_runs, &pub_zero, &proof_iv128).is_err());
    assert!(verify_air(&desc_iv128, &pub_zero, &proof_runs).is_err());

    // 3. FLAG_DECLARED (Pairs)
    let mut b1 = vec![0u16; 64];
    b1[0] = 0x0001;
    let desc_decl = encode(&zero_witness_air(
        false,
        vec![],
        Some(DeclaredMask { positions: Positions::Pairs(vec![(0, 2, 10)]), boundary: b1.clone() }),
    ));
    assert!(register(&desc_decl).is_ok());
    let proof_decl = build_zero_air_proof(&desc_decl, &pub_zero);
    assert_eq!(verify_air(&desc_decl, &pub_zero, &proof_decl), Ok(()));

    // Mutate declared boundary word or position run -> rejected!
    let mut b2 = b1.clone();
    b2[0] = 0x0003;
    let desc_decl_b = encode(&zero_witness_air(
        false,
        vec![],
        Some(DeclaredMask { positions: Positions::Pairs(vec![(0, 2, 10)]), boundary: b2 }),
    ));
    assert!(register(&desc_decl_b).is_ok());
    assert!(verify_air(&desc_decl_b, &pub_zero, &proof_decl).is_err());

    let desc_decl_p = encode(&zero_witness_air(
        false,
        vec![],
        Some(DeclaredMask { positions: Positions::Pairs(vec![(2, 2, 10)]), boundary: b1 }),
    ));
    assert!(register(&desc_decl_p).is_ok());
    assert!(verify_air(&desc_decl_p, &pub_zero, &proof_decl).is_err());

    // 4. Public input mutations: wrong base value, non-canonical M31, invalid bit = 2, wrong length.
    let pub_val1 = [1, 0, 0, 0, 0, 0, 0, 0];
    assert!(verify_air(&desc_iv128, &pub_val1, &proof_iv128).is_err());
    let pub_noncan = [0xff, 0xff, 0xff, 0x7f, 0, 0, 0, 0];
    assert!(verify_air(&desc_iv128, &pub_noncan, &proof_iv128).is_err());
    let pub_badbit = [0, 0, 0, 0, 2, 0, 0, 0];
    assert!(verify_air(&desc_iv128, &pub_badbit, &proof_iv128).is_err());
    assert!(verify_air(&desc_iv128, &[0u8; 4], &proof_iv128).is_err());
}
