//! Verbatim-oracle differential tests for `prove.rs` (`geometry_hints`, `prove_retrying`, `prove_typed`).

mod common;

#[cfg(test)]
#[allow(dead_code, clippy::all)]
mod oracle {
    use solmath_stark::domain::{correction, doublem, fibre_point, line_node};
    use solmath_stark::{Config, Digest32};
    use solmath_stark_prover::prove::ProveError;
    use solmath_stark_prover::M31;

    fn inv(x: u32) -> u32 {
        M31::new(x).and_then(|v| v.try_inv()).map(|v| v.get()).unwrap_or(0)
    }

    pub fn geometry_hints(cfg: &Config, queries: &[u32]) -> Vec<u8> {
        let corr = correction(cfg.log_rows + cfg.log_blowup);
        let mut out = Vec::with_capacity(20 * queries.len());
        for &q in queries {
            let u = q as usize;
            let (cx, cy) = fibre_point(u, corr);
            let lx = line_node(u / 4 * 4, corr);
            let ly = line_node(u / 4 * 4 + 3, corr);
            let z = doublem(lx);
            for v in [cx, cy, lx, ly, z] {
                out.extend_from_slice(&inv(v).to_le_bytes());
            }
        }
        out
    }

    pub fn prove_retrying<H: Digest32, R>(
        hash: H,
        master: &[u8; 32],
        retry_domain: &[u8],
        max_attempts: u8,
        mut attempt: impl FnMut(&[u8; 32]) -> Result<R, ProveError>,
    ) -> Result<(R, u8), ProveError> {
        let mut seen: Vec<[u8; 32]> = Vec::with_capacity(max_attempts as usize);
        for k in 0..max_attempts {
            let seed = if k == 0 {
                *master
            } else {
                hash.digest(&[retry_domain, master, &[k]])
            };
            if seen.contains(&seed) {
                return Err(ProveError::Config);
            }
            seen.push(seed);
            match attempt(&seed) {
                Err(ProveError::Rejected) => continue,
                r => return r.map(|v| (v, k)),
            }
        }
        Err(ProveError::Rejected)
    }
}

use solmath_stark::ConstraintEvaluator;
use solmath_stark_prover::demo::{fib_trace, pub_bytes};
use solmath_stark_prover::prove::{
    geometry_hints, prove, prove_retrying, prove_typed, BuildC2, C2Builder, GuardInput,
    ProveError, ProveInput, ProverZk, SaltSeeds, TypedProveInput,
};
use solmath_stark_prover::sumcheck::FlatEvaluator;
use solmath_stark_prover::{Config, Sha256, F};
use common::{fib_config, FibEval, NullZk};

struct FlatFibEval<'a> {
    cfg: &'a Config<'a>,
}

impl FlatEvaluator for FlatFibEval<'_> {
    fn evaluate_flat(
        &self,
        public: &[u8],
        claims: &[F],
        point: &[F],
        challenges: &[F],
    ) -> Result<F, solmath_stark::EvalError> {
        FibEval.evaluate(self.cfg, &[public], claims, point, challenges)
    }
}

struct ZeroC2(usize);

impl BuildC2 for ZeroC2 {
    fn build_c2(&self, _challenges: &[F]) -> Result<Vec<Vec<F>>, ProveError> {
        Ok(vec![vec![F::ZERO; self.0]])
    }
}

struct RejectingZk(usize);

impl ProverZk for RejectingZk {
    fn mask_sum(&self) -> F {
        F::ZERO
    }
    fn mask_at(&self, _x: &[F]) -> F {
        F::ZERO
    }
    fn mask_weights(&self, _alpha: &[F]) -> Vec<F> {
        vec![F::ZERO; 1 << self.0]
    }
    fn boundary_weights(&self) -> Vec<F> {
        vec![F::ZERO; 1 << self.0]
    }
    fn guard(&self, _inp: &GuardInput<'_>) -> Result<bool, ProveError> {
        Ok(false)
    }
}

#[test]
fn prove_helpers_and_typed_pipeline_match_oracle() {
    // 1. geometry_hints
    for (n, b) in [(6u32, 2u32), (8, 2), (8, 4)] {
        let cfg = fib_config(n, b, 8, true);
        let max_u = 1u32 << (n + b - 2);
        let qs: Vec<u32> = (0..16).map(|i| (i * 13 + 3) % max_u).collect();
        assert_eq!(geometry_hints(&cfg, &qs), oracle::geometry_hints(&cfg, &qs));
    }

    // 2. prove_retrying across all control-flow paths
    let master = [0x42u8; 32];
    let domain = b"TEST:RETRY";
    for succeed_at in [Some(0usize), Some(3), Some(7), None] {
        let mut c1 = 0usize;
        let mut c2 = 0usize;
        let got = prove_retrying(Sha256, &master, domain, 8, |s| {
            let cur = c1;
            c1 += 1;
            if succeed_at == Some(cur) {
                Ok(*s)
            } else {
                Err(ProveError::Rejected)
            }
        });
        let want = oracle::prove_retrying(Sha256, &master, domain, 8, |s| {
            let cur = c2;
            c2 += 1;
            if succeed_at == Some(cur) {
                Ok(*s)
            } else {
                Err(ProveError::Rejected)
            }
        });
        assert_eq!(got, want);
        assert_eq!(c1, c2);
    }
    // Immediate error propagation (non-Rejected)
    let mut c1 = 0usize;
    let mut c2 = 0usize;
    let got = prove_retrying(Sha256, &master, domain, 8, |_| -> Result<u32, ProveError> {
        c1 += 1;
        if c1 == 2 { Err(ProveError::Slot) } else { Err(ProveError::Rejected) }
    });
    let want = oracle::prove_retrying(Sha256, &master, domain, 8, |_| -> Result<u32, ProveError> {
        c2 += 1;
        if c2 == 2 { Err(ProveError::Slot) } else { Err(ProveError::Rejected) }
    });
    assert_eq!(got, want);
    assert_eq!(c1, c2);

    // 3. prove_typed vs prove: byte-identical proofs & identical error paths
    for zk in [false, true] {
        let cfg = fib_config(8, 2, 8, zk);
        let (trace, pv) = fib_trace(8, 1, 1);
        let pb = pub_bytes(&pv);
        let rows = 256usize;
        let c2_dyn: &C2Builder = &move |_ch: &[F]| Ok(vec![vec![F::ZERO; rows]]);
        let nz = NullZk(8);
        let salts = SaltSeeds::from_seed(Sha256, &[3u8; 32]);

        let p_legacy = prove(
            &ProveInput {
                cfg: &cfg,
                public: &[&pb],
                eval: &FibEval,
                base: &trace,
                c1_ext: &[],
                c2: c2_dyn,
                zk: if zk { Some(&nz as &(dyn ProverZk + Sync)) } else { None },
                salts,
                unchecked: false,
            },
            Sha256,
        )
        .expect("legacy prove");
        let p_typed = prove_typed(
            &TypedProveInput {
                cfg: &cfg,
                public: &pb,
                eval: &FlatFibEval { cfg: &cfg },
                base: &trace,
                c1_ext: &[],
                c2: &ZeroC2(rows),
                zk: if zk { Some(&nz) } else { None },
                salts,
                unchecked: false,
            },
            Sha256,
        )
        .expect("typed prove");
        assert_eq!(p_typed, p_legacy, "byte-identical proof for zk={zk}");

        // NonCanonical error
        let mut bad_nc = trace.clone();
        bad_nc[0][5] = 0x7fff_ffff;
        assert_eq!(
            prove_typed(
                &TypedProveInput {
                    cfg: &cfg,
                    public: &pb,
                    eval: &FlatFibEval { cfg: &cfg },
                    base: &bad_nc,
                    c1_ext: &[],
                    c2: &ZeroC2(rows),
                    zk: if zk { Some(&nz) } else { None },
                    salts,
                    unchecked: false,
                },
                Sha256,
            ),
            Err(ProveError::NonCanonical)
        );

        // Shape error
        let mut bad_sh = trace.clone();
        bad_sh[0].pop();
        assert_eq!(
            prove_typed(
                &TypedProveInput {
                    cfg: &cfg,
                    public: &pb,
                    eval: &FlatFibEval { cfg: &cfg },
                    base: &bad_sh,
                    c1_ext: &[],
                    c2: &ZeroC2(rows),
                    zk: if zk { Some(&nz) } else { None },
                    salts,
                    unchecked: false,
                },
                Sha256,
            ),
            Err(ProveError::Shape)
        );

        // Unsatisfied error
        let mut bad_tr = trace.clone();
        bad_tr[1][17] = (bad_tr[1][17] + 1) % 0x7fff_ffff;
        assert!(matches!(
            prove_typed(
                &TypedProveInput {
                    cfg: &cfg,
                    public: &pb,
                    eval: &FlatFibEval { cfg: &cfg },
                    base: &bad_tr,
                    c1_ext: &[],
                    c2: &ZeroC2(rows),
                    zk: if zk { Some(&nz) } else { None },
                    salts,
                    unchecked: false,
                },
                Sha256,
            ),
            Err(ProveError::Unsatisfied { .. })
        ));
    }

    // Rejected from guard (both typed and legacy dyn paths)
    let cfg = fib_config(8, 2, 8, true);
    let (trace, pv) = fib_trace(8, 1, 1);
    let pb = pub_bytes(&pv);
    let rzk = RejectingZk(8);
    let c2_dyn: &C2Builder = &|_ch: &[F]| Ok(vec![vec![F::ZERO; 256]]);
    assert_eq!(
        prove(
            &ProveInput {
                cfg: &cfg,
                public: &[&pb],
                eval: &FibEval,
                base: &trace,
                c1_ext: &[],
                c2: c2_dyn,
                zk: Some(&rzk as &(dyn ProverZk + Sync)),
                salts: SaltSeeds::from_seed(Sha256, &[3u8; 32]),
                unchecked: false,
            },
            Sha256,
        ),
        Err(ProveError::Rejected)
    );
    assert_eq!(
        prove_typed(
            &TypedProveInput {
                cfg: &cfg,
                public: &pb,
                eval: &FlatFibEval { cfg: &cfg },
                base: &trace,
                c1_ext: &[],
                c2: &ZeroC2(256),
                zk: Some(&rzk),
                salts: SaltSeeds::from_seed(Sha256, &[3u8; 32]),
                unchecked: false,
            },
            Sha256,
        ),
        Err(ProveError::Rejected)
    );
}
