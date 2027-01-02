//! Fixed-tape linear checks and empirical evidence only.
use super::*;
use crate::air::{config_from_air, prove_air};
use crate::demo::{fib_trace, masked_fib, pub_bytes};
use crate::opening::{fold_f_to_g_dual, fold_g, materialize_weights, round_poly_gf, round_poly_gg};
use crate::poly::{m31, Domain};
use crate::{Sha256, G};
use solmath_stark::{layout::Layout, Challenges};
use solmath_stark_air::builder::{encode, Instr};

// A private Boolean column subject to x²=x on every active row. Use
// different valid choices while keeping all three public inputs fixed.
fn statement() -> (Vec<u8>, Vec<Vec<u32>>, Vec<u8>) {
    let mut d = masked_fib(8, 4, 4);
    d.n_base += 1;
    d.protocol.zk = Some(5);
    d.tau.swap(0, 1);
    d.program.extend([
        Instr::LdCol {
            d: 2,
            col: 2,
            open: 0,
        },
        Instr::SqSub { d: 3, a: 2 },
        Instr::Emit { a: 3 },
    ]);
    d.fill_counts();
    let (mut base, pv) = fib_trace(7, 2, 3);
    base.push(vec![0; 128]);
    for c in &mut base {
        c.resize(256, 0);
    }
    let bytes = encode(&d);
    // Small arithmetic fixture outside the registration security envelope.
    assert_eq!(
        solmath_stark_air::register(&bytes),
        Err(solmath_stark_air::Error::Security)
    );
    (bytes, base, pub_bytes(&pv))
}

fn sample(bytes: &[u8], base: &[Vec<u32>], public: &[u8], seed: u8) -> (Vec<u8>, Challenges) {
    let a = solmath_stark_air::view(bytes).unwrap();
    let cfg = config_from_air(&a, Sha256.digest(&[bytes]));
    let (p, _) = prove_air(
        bytes,
        &[public],
        base,
        &[],
        &AirRandomness::Seed([seed; 32]),
        false,
        Sha256,
    )
    .unwrap();
    let mut tape = Challenges::default();
    solmath_stark::verify_recording(
        &cfg,
        &[public],
        &p,
        &AirEvaluator { air: a },
        &a.weights(),
        Sha256,
        &mut tape,
    )
    .unwrap();
    (p, tape)
}

#[test]
fn fixed_tape_joint_ranks_and_negative_control() {
    let (bytes, base, pb) = statement();
    let (_, c) = sample(&bytes, &base, &pb, 9);
    let a = solmath_stark_air::view(&bytes).unwrap();
    let cfg = config_from_air(&a, Sha256.digest(&[&bytes]));
    let mut mask = Mask {
        free: (0..256).map(|r| r >= 129).collect(),
        rows: 256,
        width: 11,
        coefficients: vec![F::ZERO; 88],
    };
    let mw = mask.mask_weights(&c.alpha);
    let weights = materialize_weights(&cfg, &c.alpha, &c.ood, c.kappa, Some(&mask));
    let mut input = GuardInput {
        cfg: &cfg,
        alpha: &c.alpha,
        ood: &c.ood,
        weights: &weights,
        g: &c.g,
        fold: c.fold,
        queries: &c.queries,
    };
    assert!(mask.guard(&input).unwrap());
    let good = ranks(&input, &mw, &mask.free);
    assert_eq!((good.base, good.spare), (41, 20));
    let none = ranks(&input, &mw, &[false; 256]);
    assert_eq!(none.base, 0);
    assert!(none.base < none.base_required);
    // With no noise even the first claim distinguishes a one-bit change.
    assert_ne!(eq_table(&c.alpha)[0], F::ZERO);
    let mut dependent = c.g.clone();
    dependent[4] = dependent[3];
    input.g = &dependent;
    assert!(!mask.guard(&input).unwrap());
    input.g = &c.g;
    input.alpha = &[F::ZERO; 8];
    assert!(!mask.guard(&input).unwrap());

    // Compute T independently from actual encoding primitives on unit vectors.
    let dom = Domain::new(&cfg);
    let direct: Vec<_> = (0..256)
        .map(|j| {
            let mut unit = vec![F::ZERO; 256];
            unit[row_of(&cfg, j)] = F::ONE;
            let mut t = crate::sumcheck::claims_at(&cfg, &[unit], &c.alpha);
            t.push(mw[j]);
            let mut v = vec![F::ZERO; 256];
            v[j] = F::ONE;
            for z in &c.ood {
                t.push(crate::poly::ood_eval(&v, &ood_basis(z.x, 8), z.y));
            }
            let lanes = crate::commit::ChannelLanes::new(&[v.iter().map(|x| x.0[0]).collect()]);
            for &u in &c.queries {
                let leaf = crate::commit::fibre_leaf(&dom, &lanes, u as usize);
                t.extend(
                    leaf.chunks_exact(4)
                        .map(|b| lift(u32::from_le_bytes(b.try_into().unwrap()))),
                );
            }
            t
        })
        .collect();
    let s = direct[0].len();
    assert_eq!(s, 21);
    let base_cols = direct
        .iter()
        .enumerate()
        .filter(|(j, _)| row_of(&cfg, *j) >= 129)
        .map(|(_, t)| {
            let mut v: Vec<_> = t[..5].iter().flat_map(|x| x.0.map(lift)).collect();
            v.extend_from_slice(&t[5..]);
            v
        });
    assert_eq!(rank(base_cols, 41), good.base);

    // The initial sum and all positive powers are invertibly related to
    // the wire rounds. Appending T adds exactly s-1 dimensions, since its
    // terminal coordinate already follows from those rounds.
    let rounds = (0..256).map(|j| {
        mask.coefficients.fill(F::ZERO);
        if j >= 168 {
            mask.coefficients[j - 168] = F::ONE;
        }
        let mut col = vec![mask.mask_sum()];
        for (i, p) in mask.coefficients.chunks(11).enumerate() {
            col.extend(p[1..].iter().map(|x| x.mul_m31(m31(1 << (7 - i)))));
        }
        col.extend_from_slice(&direct[j]);
        col
    });
    assert_eq!(rank(rounds, 81 + s), 81 + s - 1);

    // Conditional fold rank on the two pads vs the entire G batch.
    // Include the two fold polynomials, final vector and all folded leaves.
    let w1 = fold_f_to_g_dual(&weights, c.fold[0]);
    let joint = |multipliers: [G; 2]| {
        let cols = (0..512).map(|i| {
            let j = i % 256;
            let mut v = vec![F::ZERO; 2 * s];
            v[(i / 256) * s..(i / 256 + 1) * s].copy_from_slice(&direct[j]);
            let mut q = vec![G::ZERO; 256];
            q[j] = multipliers[i / 256];
            let q1 = fold_g(&q, c.fold[0]);
            let mut add = |x: G| v.extend([x.lo, x.hi]);
            for p in [round_poly_gf(&q, &weights), round_poly_gg(&q1, &w1)] {
                for k in [0, 1, 2, 3, 5, 6] {
                    add(p[k]);
                }
            }
            for x in fold_g(&q1, c.fold[1]) {
                add(x);
            }
            for &u in &c.queries {
                for y in 0..4 {
                    let basis = dom.basis_at((u as usize & !3) + y);
                    add(q1
                        .iter()
                        .zip(basis)
                        .fold(G::ZERO, |acc, (x, t)| acc.add(x.mul_m31(m31(t)))));
                }
            }
            v
        });
        rank(cols, 2 * (s + 12 + 16 + 16))
    };
    let pads = joint([c.g[3], c.g[4]]);
    assert_eq!(pads, joint([G::ONE, G::new(F::ZERO, F::ONE)]));
    assert!(pads > 2 * s);
    eprintln!(
        "base={} removed={} spare={} rounds+direct={} joint={} conditional fold rank={}",
        good.base,
        none.base,
        good.spare,
        81 + s - 1,
        pads,
        pads - 2 * s
    );
}

#[test]
fn joint_transcript_sanity_evidence_only() {
    let (bytes, mut base, pb) = statement();
    let a = solmath_stark_air::view(&bytes).unwrap();
    let cfg = config_from_air(&a, Sha256.digest(&[&bytes]));
    let l = Layout::new(&cfg);
    let mut counts = [[0usize; 4]; 2];
    let mut roots = std::collections::HashSet::new();
    for (bit, bins) in counts.iter_mut().enumerate() {
        base[2][..128].fill(bit as u32);
        for i in 0..64 {
            let (p, t) = sample(&bytes, &base, &pb, (64 * bit + i) as u8);
            assert!(roots.insert(p[16..48].to_vec()));
            // Full proof, including commitments, authentication paths,
            // framing, certificate and hints, plus replayed challenge state.
            let h = Sha256.digest(&[&p, &t.opening_state]);
            // A second joint projection combines the private column's
            // first claim, a round, OOD, original query and folded output.
            let x = [
                l.off_ood - l.claims_payload + 40,
                l.off_semantic + 64 + 5 * l.first_round_row + 25,
                l.off_ood + 40,
                l.off_openings + 8,
                l.off_final,
            ]
            .into_iter()
            .fold(0, |x, j| x ^ p[j]);
            bins[((h[0] & 1) * 2 + (x & 1)) as usize] += 1;
        }
    }
    eprintln!("two-bit joint histogram {counts:?}");
    // Catch constant projections. This smoke check gives no distance bound.
    assert!(counts.iter().flatten().all(|&n| n > 0));
    base[2][0] = 2;
    let bad = prove_air(
        &bytes,
        &[&pb],
        &base,
        &[],
        &AirRandomness::Seed([222; 32]),
        false,
        Sha256,
    );
    assert!(matches!(
        bad,
        Err(AirProveError::Prove(ProveError::Unsatisfied { .. }))
    ));
}

#[test]
fn prefix_abort_is_terminal() {
    use std::sync::atomic::{AtomicUsize, Ordering::Relaxed};

    // Force the U multiplier to zero. The two OOD draws have indices 0,1.
    #[derive(Clone, Copy)]
    struct ZeroU<'a>(&'a AtomicUsize);
    impl Digest32 for ZeroU<'_> {
        fn digest(&self, parts: &[&[u8]]) -> [u8; 32] {
            if let [b] = parts {
                if b.len() == 35 && b[32..34] == [1, 3] {
                    self.0.fetch_add(1, Relaxed);
                    return [0; 32];
                }
            }
            Sha256.digest(parts)
        }
    }

    let (bytes, mut base, public) = statement();
    for bit in 0..=1 {
        base[2][..128].fill(bit);
        let calls = AtomicUsize::new(0);
        let mut attempts = 0;
        let result = crate::prove_retrying(Sha256, &[9; 32], b"test", 3, |seed| {
            attempts += 1;
            prove_air(
                &bytes,
                &[&public],
                &base,
                &[],
                &AirRandomness::Seed(*seed),
                false,
                ZeroU(&calls),
            )
            .map(|_| ())
            .map_err(|e| match e {
                AirProveError::Prove(err) => err,
                other => panic!("{other:?}"),
            })
        });
        assert_eq!(calls.load(Relaxed), 2);
        assert_eq!(result, Err(ProveError::Guard));
        assert_eq!(attempts, 1);
    }
}

/// Replay the guard on pseudorandom challenge tapes, without building
/// commitments. Input directories come from the signed sparse matrix.
#[test]
#[ignore]
fn sampled_guard() {
    use solmath_stark::{field::QuinticCirclePoint, transcript::{sample_ood, Transcript}};
    use std::{fs, path::PathBuf};
    assert!(!cfg!(debug_assertions));
    let dir = PathBuf::from(std::env::var("STARK_INPUTS").unwrap());
    let mut files = fs::read_dir(dir).unwrap().map(|p| p.unwrap().path()).collect::<Vec<_>>();
    files.sort();
    assert!(!files.is_empty());
    for path in files {
        let bytes = fs::read(path.join("air.bin")).unwrap();
        solmath_stark_air::register(&bytes).unwrap();
        let a = solmath_stark_air::view(&bytes).unwrap();
        assert!(a.masked);
        let id = Sha256.digest(&[&bytes]);
        let cfg = config_from_air(&a, id);
        let rows = 1usize << cfg.log_rows;
        let width = cfg.sumcheck_degree + 1;
        let mask = Mask {
            free: padding(&a, rows),
            rows,
            width,
            coefficients: vec![F::ZERO; width * cfg.log_rows as usize],
        };
        let mut passed = 0;
        let mut sampled = 0;
        for i in 0..2000u32 {
            let seed = Sha256.digest(&[b"sparse tapes v1", &id, &i.to_le_bytes()]);
            let mut t = Transcript::resume(Sha256, seed);
            let alpha = (0..cfg.log_rows).map(|j| t.scalar_f(j as u8, &[], false)).collect::<Vec<_>>();
            let mut ood = vec![QuinticCirclePoint { x:F::ZERO, y:F::ZERO }; cfg.ood_points];
            let Some(state) = sample_ood(&cfg, t.state, 24, &[], Sha256, &mut ood) else { continue; };
            t = Transcript::resume(Sha256, state);
            let g = t.sample_affine_g(25, &[], cfg.cols()).unwrap();
            let Ok(queries) = t.queries(&cfg, 26, &[]) else { continue; };
            sampled += 1;
            let input = GuardInput {
                cfg:&cfg, alpha:&alpha, ood:&ood, g:&g, queries:&queries,
                weights:&[], fold:[G::ZERO; 2],
            };
            passed += mask.guard(&input).unwrap() as usize;
        }
        eprintln!("GUARD {:?} free={} sampled={} pass={}", path.file_name().unwrap(),
            mask.free.iter().filter(|v| **v).count(), sampled, passed);
    }
}

#[test]
fn runs_can_leave_the_mask_observation_fixed() {
    let mut d = masked_fib(8, 15, 18);
    d.active = vec![(128, 255)];
    d.protocol.sumcheck_degree = 11;
    let bytes = encode(&d);
    solmath_stark_air::register(&bytes).unwrap();
    let a = solmath_stark_air::view(&bytes).unwrap();
    let free = padding(&a, 256);
    assert_eq!(free.iter().filter(|&&b| b).count(), 128);
    // All 96 selected coefficient positions are occupied, including
    // row 255 reserved for the last successor. Guard failure is certain.
    assert!(free[160..].iter().all(|&b| !b));
    let public = pub_bytes(&[0, 0, 0]);
    let result = prove_air(
        &bytes,
        &[&public],
        &vec![vec![0; 256]; 2],
        &[],
        &AirRandomness::Seed([43; 32]),
        false,
        Sha256,
    );
    assert!(matches!(result, Err(AirProveError::Prove(ProveError::Guard))));
}
