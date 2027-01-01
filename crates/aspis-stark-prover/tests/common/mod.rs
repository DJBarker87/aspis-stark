#![allow(dead_code)]
//! Shared test circuits: a hand-written two-column Fibonacci evaluator (used before the
//! bytecode AIR is available) and a null zero-knowledge layout.

use aspis_stark::{Config, ConstraintEvaluator, EvalError, RowOffset, ZkLayout};
use aspis_stark_prover::F;

pub const SEED_DOMAIN: &[u8] = b"ASPIS-STARK:TEST:SEED";
pub const OPENING_DOMAIN: &[u8] = b"ASPIS-STARK:TEST:OPENING";

pub fn fib_config(n: u32, b: u32, queries: usize, zk: bool) -> Config<'static> {
    let mut tau = [0u8; aspis_stark::config::MAX_DIGITS];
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
        zk: if zk { Some(ZkLayout { mask_col: 2 }) } else { None },
        sumcheck_degree: n as usize + 2,
        log_blowup: b,
        queries,
        query_blocks: 8,
        query_draws: 64,
        ood_points: 2,
        ood_max_attempts: 16,
        slot_nodes: [queries * depth; 3],
        fold_log_arity: [2, 2],
        magic: *b"ASPISTST",
        variant: 1,
        seed_domain: SEED_DOMAIN,
        opening_domain: OPENING_DOMAIN,
        air_binding: aspis_stark::AirBinding::Hash([7u8; 32]),
    }
}

fn lift(v: u32) -> F {
    F([v, 0, 0, 0, 0])
}

/// Fibonacci: `a' = b`, `b' = a + b` on rows `< 2^n - 1`; `a[0], b[0]` and `b[last]` public.
pub struct FibEval;

impl ConstraintEvaluator for FibEval {
    fn evaluate(&self, cfg: &Config, public: &[&[u8]], claims: &[F], point: &[F], ch: &[F]) -> Result<F, EvalError> {
        let n = cfg.log_rows as usize;
        let cols = cfg.cols();
        if public.len() != 1 || public[0].len() != 12 || claims.len() != 2 * cols || point.len() != n {
            return Err(EvalError);
        }
        let pv: Vec<u32> = public[0].chunks(4).map(|c| u32::from_le_bytes([c[0], c[1], c[2], c[3]])).collect();
        if pv.iter().any(|&v| v >= 0x7fff_ffff) {
            return Err(EvalError);
        }
        let (a, b) = (claims[0], claims[1]);
        let (an, bn) = (claims[cols], claims[cols + 1]);
        let mut first = F::ONE;
        let mut last = F::ONE;
        let mut eq = F::ONE;
        for j in 0..n {
            first = first.mul(F::ONE.sub(point[j]));
            last = last.mul(point[j]);
            let z = ch[j];
            let x = point[j];
            eq = eq.mul(F::ONE.sub(z).sub(x).add(z.mul(x).double()));
        }
        let theta = ch[n];
        let nl = F::ONE.sub(last);
        let c0 = nl.mul(an.sub(b));
        let c1 = nl.mul(bn.sub(a).sub(b));
        let c2 = first.mul(a.sub(lift(pv[0])));
        let c3 = first.mul(b.sub(lift(pv[1])));
        let c4 = last.mul(b.sub(lift(pv[2])));
        let mut acc = c4;
        for c in [c3, c2, c1, c0] {
            acc = acc.mul(theta).add(c);
        }
        Ok(eq.mul(acc))
    }
}

/// Zero knowledge switched on with an identically zero mask: exercises the ZK code path of
/// the verifier (mask-sum row, boundary claim, mask claim set) without hiding anything.
#[allow(unused_imports)]
pub use aspis_stark_prover::demo::ZeroMask as NullZk;

pub use aspis_stark_prover::demo::*;
