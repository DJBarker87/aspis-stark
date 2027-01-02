//! Independent pre-release review A, Step 4 (verifier proof parser robustness):
//! Truncation at every byte around boundaries and dense offsets, huge counts in
//! semantic headers, deterministic random mutation loop over proofs with overflow
//! checks on, plus reproducing test for `Config::validate` -> `Layout::new` overflow.

use solmath_stark::config::MAX_DIGITS;
use solmath_stark::field::F;
use solmath_stark::layout::{Layout, RECORD_HEADER};
use solmath_stark::{
    verify, verify_explained, AirBinding, Config, ConstraintEvaluator, Digest32, Error, EvalError, NoZk, RowOffset,
    ZkLayout,
};
use sha2::{Digest as _, Sha256};
use std::panic::catch_unwind;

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

struct Rng(u64);
impl Rng {
    fn next(&mut self) -> u64 {
        self.0 = self.0.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
        let mut x = self.0;
        x ^= x >> 29;
        x = x.wrapping_mul(0xbf58476d1ce4e5b9);
        x ^ (x >> 32)
    }
    fn usize(&mut self, n: usize) -> usize {
        (self.next() % n.max(1) as u64) as usize
    }
}

struct DummyEval;
impl ConstraintEvaluator for DummyEval {
    fn evaluate(&self, _cfg: &Config, _public: &[&[u8]], _claims: &[F], _point: &[F], _ch: &[F]) -> Result<F, EvalError> {
        Ok(F::ZERO)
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

fn load_fib() -> (Config<'static>, Vec<u8>, Vec<u8>) {
    let dir = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/vectors/fib_n10_b13_q21");
    let air = std::fs::read(dir.join("air.bin")).unwrap();
    let cfg = fib_config(10, 13, 21, Sha.digest(&[&air]));
    let public = std::fs::read(dir.join("public.bin")).unwrap();
    let proof = std::fs::read(dir.join("proof.bin")).unwrap();
    (cfg, public, proof)
}

#[test]
fn proof_truncation_every_byte_never_panics() {
    let (cfg, public, proof) = load_fib();
    // Truncate at EVERY single byte 0..proof.len() (58,796 lengths; parse_and_scan rejects in O(1)).
    for len in 0..proof.len() {
        let r = catch_unwind(|| verify(&cfg, &[&public], &proof[..len], &DummyEval, &NoZk, Sha));
        assert!(r.is_ok(), "panic on proof truncated to {len}");
        assert_eq!(r.unwrap(), Err(Error::Parse));
    }
    // Extended proof.
    let mut ext = proof.clone();
    ext.push(0);
    assert_eq!(verify(&cfg, &[&public], &ext, &DummyEval, &NoZk, Sha), Err(Error::Parse));
}

#[test]
fn proof_huge_counts_and_mutation_fuzz_never_panics() {
    let (cfg, public, proof) = load_fib();
    let lay = Layout::new(&cfg);
    let mut rng = Rng(0x5052_4f4f_4646_555a);

    // 1. Huge counts / non-canonical tags in every semantic record header.
    let mut at = lay.off_semantic + 32;
    for row in 0..=lay.claims_row {
        let (_, size) = lay.row_shape(&cfg, row).unwrap();
        for &huge in &[u32::MAX, 0x8000_0000, 0x7fff_ffff, 0] {
            let mut m = proof.clone();
            m[at] = 0xff;
            m[at + 1..at + 5].copy_from_slice(&huge.to_le_bytes());
            let r1 = catch_unwind(|| verify(&cfg, &[&public], &m, &DummyEval, &NoZk, Sha));
            let r2 = catch_unwind(|| verify_explained(&cfg, &[&public], &m, &DummyEval, &NoZk, Sha));
            assert!(r1.is_ok() && r2.is_ok(), "panic at semantic row {row} huge={huge:#x}");
            assert!(r1.unwrap().is_err());
        }
        at += RECORD_HEADER + size;
    }

    // 2. All-0x00, all-0xFF, all-0x7F, all-0x80 full-length proofs (with valid header).
    for fill in [0x00u8, 0xff, 0x7f, 0x80] {
        let mut m = vec![fill; lay.proof_bytes];
        m[..8].copy_from_slice(&cfg.magic);
        m[8] = cfg.variant;
        m[9..16].copy_from_slice(&[0u8; 7]);
        let r1 = catch_unwind(|| verify(&cfg, &[&public], &m, &DummyEval, &NoZk, Sha));
        let r2 = catch_unwind(|| verify_explained(&cfg, &[&public], &m, &DummyEval, &NoZk, Sha));
        assert!(r1.is_ok() && r2.is_ok(), "panic on fill {fill:#x}");
        assert!(r1.unwrap().is_err());
    }

    // 3. Deterministic random mutation loop (2,000 mutations across every proof section).
    let section_bounds = [
        (0, 16),
        (lay.off_semantic, lay.off_ood),
        (lay.off_ood, lay.off_inactive),
        (lay.off_inactive, lay.off_round0),
        (lay.off_round0, lay.off_folded_root),
        (lay.off_folded_root, lay.off_round1),
        (lay.off_round1, lay.off_final),
        (lay.off_final, lay.off_openings),
        (lay.off_openings, lay.off_nodes),
        (lay.off_nodes, lay.off_certificate),
        (lay.off_certificate, lay.off_geometry),
        (lay.off_geometry, lay.proof_bytes),
    ];
    for iter in 0..2_000usize {
        let mut m = proof.clone();
        let (lo, hi) = section_bounds[iter % section_bounds.len()];
        let flips = 1 + rng.usize(8);
        for _ in 0..flips {
            let off = lo + rng.usize(hi - lo);
            match rng.usize(3) {
                0 => m[off] ^= 1 << rng.usize(8),
                1 => m[off] = [0u8, 0x7f, 0x80, 0xff][rng.usize(4)],
                _ => {
                    if off + 4 <= hi {
                        let w = [0u32, 1, 0x7fff_fffe, 0x7fff_ffff, 0x8000_0000, u32::MAX][rng.usize(6)];
                        m[off..off + 4].copy_from_slice(&w.to_le_bytes());
                    }
                }
            }
        }
        let r1 = catch_unwind(|| verify(&cfg, &[&public], &m, &DummyEval, &NoZk, Sha));
        assert!(r1.is_ok(), "PANIC on proof mutation iter {iter}");
        if iter % 10 == 0 {
            let r2 = catch_unwind(|| verify_explained(&cfg, &[&public], &m, &DummyEval, &NoZk, Sha));
            assert!(r2.is_ok(), "PANIC in verify_explained on iter {iter}");
        }
    }
}

#[test]
fn finding_config_validate_allows_layout_overflow_panic() {
    // Regression test for A3: `Config::validate` bounds `slot_nodes` and `sumcheck_degree`
    // (and checks arithmetic on other fields) so `Layout::try_new` / `verify` cannot overflow.
    let (base_cfg, public, _) = load_fib();

    let mut cfg_slots = base_cfg;
    cfg_slots.slot_nodes = [usize::MAX / 32, usize::MAX / 32, 1];
    assert_eq!(cfg_slots.validate(), Err(Error::Config));
    assert!(solmath_stark::layout::Layout::try_new(&cfg_slots).is_none());
    let r_slots = catch_unwind(|| verify(&cfg_slots, &[&public], &[], &DummyEval, &NoZk, Sha));
    assert_eq!(r_slots.expect("no panic on huge slot_nodes"), Err(Error::Config));

    let mut cfg_deg = base_cfg;
    cfg_deg.sumcheck_degree = usize::MAX / 10;
    assert_eq!(cfg_deg.validate(), Err(Error::Config));
    assert!(solmath_stark::layout::Layout::try_new(&cfg_deg).is_none());
    let r_deg = catch_unwind(|| verify(&cfg_deg, &[&public], &[], &DummyEval, &NoZk, Sha));
    assert_eq!(r_deg.expect("no panic on huge sumcheck_degree"), Err(Error::Config));

    let mut cfg_cols = base_cfg;
    cfg_cols.base_cols = usize::MAX;
    assert_eq!(cfg_cols.validate(), Err(Error::Config));
    assert!(solmath_stark::layout::Layout::try_new(&cfg_cols).is_none());

    let mut cfg_blowup = base_cfg;
    cfg_blowup.log_blowup = u32::MAX;
    assert_eq!(cfg_blowup.validate(), Err(Error::Config));
}
