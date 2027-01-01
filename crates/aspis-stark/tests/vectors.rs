//! Honest proofs of the generic prover (tests/vectors/SOURCE.txt) accepted by the core:
//! the Fibonacci AIR without a mask column (two shapes) and with a zero mask column,
//! AIR hash absorbed (`AirBinding::Hash(SHA-256(air.bin))`).
//!
//! The evaluator below computes what the AIR interpreter (aspis-stark-air `evaluate`)
//! computes for this description: five constraints combined by powers of
//! `theta = challenges[n]`, times `eq(challenges[0..n], point)`.

use aspis_stark::config::MAX_DIGITS;
use aspis_stark::field::F;
use aspis_stark::{verify, AirBinding, Config, ConstraintEvaluator, Digest32, Error, EvalError, NoZk, RowOffset, ZkLayout};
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

/// `prod_j (row bit j ? x_j : 1 - x_j)`, bit 0 the most significant.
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

/// Fibonacci: columns a, b (base), one C2 column (unconstrained, or the mask).
/// `a' = b`, `b' = a + b` except on the last row; `a = p0`, `b = p1` on the first row;
/// `b = p2` on the last row.
struct Fib;
impl ConstraintEvaluator for Fib {
    fn evaluate(&self, cfg: &Config, public: &[&[u8]], claims: &[F], point: &[F], ch: &[F]) -> Result<F, EvalError> {
        let n = cfg.log_rows as usize;
        let cols = cfg.cols();
        let pubs: Vec<u8> = public.concat();
        if pubs.len() != 12 || claims.len() != 2 * cols || point.len() != n || ch.len() < n + 1 {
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
        let theta = ch[n];
        let mut comp = F::ZERO;
        for i in (0..5).rev() {
            comp = comp.mul(theta).add(c[i]);
        }
        Ok(eq_poly(&ch[..n], point).mul(comp))
    }
}

/// The `Config` the AIR description maps to (`protocol()` of the prover's demo).
fn fib_config(n: u32, b: u32, q: usize, mask: bool, air_hash: [u8; 32]) -> Config<'static> {
    let mut tau = [0u8; MAX_DIGITS];
    for d in 0..(n / 2) as usize {
        tau[d] = d as u8;
    }
    let depth = (n + b - 2) as usize;
    Config {
        log_rows: n,
        base_cols: 2,
        c2_ext_cols: 1,
        c1_ext_cols: 0,
        points: [RowOffset::Current, RowOffset::Next, RowOffset::Current, RowOffset::Current],
        num_points: 2,
        tau,
        pre_c2_challenges: 0,
        post_c2_challenges: n as usize + 1,
        zk: if mask { Some(ZkLayout { mask_col: 2 }) } else { None },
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

struct Vector {
    cfg: Config<'static>,
    public: Vec<u8>,
    proof: Vec<u8>,
}

fn load(name: &str, n: u32, b: u32, q: usize, mask: bool) -> Vector {
    let dir = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/vectors").join(name);
    let air = std::fs::read(dir.join("air.bin")).unwrap();
    let cfg = fib_config(n, b, q, mask, Sha.digest(&[&air]));
    cfg.validate().unwrap();
    Vector { cfg, public: std::fs::read(dir.join("public.bin")).unwrap(), proof: std::fs::read(dir.join("proof.bin")).unwrap() }
}

fn vectors() -> [(&'static str, Vector); 3] {
    [
        ("fib_n8_b8_q16", load("fib_n8_b8_q16", 8, 8, 16, false)),
        ("fib_n8_b8_q16_mask", load("fib_n8_b8_q16_mask", 8, 8, 16, true)),
        ("fib_n10_b6_q12", load("fib_n10_b6_q12", 10, 6, 12, false)),
    ]
}

#[test]
fn honest_proofs_accepted() {
    for (name, v) in vectors() {
        assert_eq!(verify(&v.cfg, &[&v.public], &v.proof, &Fib, &NoZk, Sha), Ok(()), "{name}");
        assert_eq!(verify(&v.cfg, &[&v.public[..4], &v.public[4..]], &v.proof, &Fib, &NoZk, Sha), Ok(()), "{name} split");
    }
}

#[test]
fn wrong_statement_or_binding_rejected() {
    for (name, v) in vectors() {
        // Another final value.
        let mut p = v.public.clone();
        p[8] ^= 1;
        assert!(verify(&v.cfg, &[&p], &v.proof, &Fib, &NoZk, Sha).is_err(), "{name}: public");
        // Another AIR hash, and the V2-style unbound seed.
        let mut cfg = v.cfg;
        cfg.air_binding = AirBinding::Hash([7; 32]);
        assert!(verify(&cfg, &[&v.public], &v.proof, &Fib, &NoZk, Sha).is_err(), "{name}: air hash");
        cfg.air_binding = AirBinding::None;
        assert!(verify(&cfg, &[&v.public], &v.proof, &Fib, &NoZk, Sha).is_err(), "{name}: unbound");
    }
}

#[test]
fn mutations_rejected() {
    for (name, v) in vectors() {
        let len = v.proof.len();
        let mut rejected = 0;
        for k in 0..1500usize {
            let at = (k * 104_729) % len;
            let mut m = v.proof.clone();
            m[at] ^= 1 << (k % 8);
            let r = verify(&v.cfg, &[&v.public], &m, &Fib, &NoZk, Sha);
            assert!(r.is_err(), "{name}: flip at {at} accepted");
            rejected += 1;
        }
        assert_eq!(rejected, 1500);
        // Truncated and extended proofs.
        assert_eq!(verify(&v.cfg, &[&v.public], &v.proof[..len - 1], &Fib, &NoZk, Sha), Err(Error::Parse), "{name}");
        let ext = [v.proof.as_slice(), &[0]].concat();
        assert_eq!(verify(&v.cfg, &[&v.public], &ext, &Fib, &NoZk, Sha), Err(Error::Parse), "{name}");
    }
}
