//! Empirical statistical comparison of masked proofs across two
//! witnesses under fresh seeds, negative control without masking, and
//! complete region-by-region fixed-seed byte diff.

use solmath_stark::layout::Layout;
use solmath_stark::Digest32;
use solmath_stark_air::builder::{encode, Entry, Instr, Table, Window};
use solmath_stark_prover::air::{config_from_air, prove_air, AirEvaluator, AirRandomness};
use solmath_stark_prover::demo::{fib_air, fib_trace, masked_fib, pub_bytes};
use solmath_stark_prover::Sha256;

const P_F64: f64 = 2_147_483_647.0;

fn rd_u32(b: &[u8], off: usize) -> u32 {
    u32::from_le_bytes(b[off..off + 4].try_into().unwrap())
}

/// Build a statement with a private Boolean column `col 2` and a LogUp copy table (2 helpers + U + V + D).
/// Witness 0 has `col 2 = 0` on all 128 active rows; witness 1 has `col 2 = 1` on all 128 active rows.
fn statement_with_helpers(masked: bool) -> (Vec<u8>, Vec<Vec<u32>>, Vec<Vec<u32>>, Vec<u8>) {
    let mut d = if masked { masked_fib(8, 4, 4) } else { fib_air(8, 4, 4, true) };
    d.n_base = 3;
    d.n_c2 = if masked { 4 } else { 2 };
    d.n_c1 = 1;
    d.protocol.zk = Some((d.n_base + d.n_c2) as u16);
    if masked {
        d.tau.swap(0, 1);
    }
    d.tables = vec![Table {
        n_p: 1,
        n_c: 1,
        nl: 4,
        n_lanes: 1,
        tag_base: 1,
        windows: vec![Window::Direct { start: 0, len: 1 }],
        entries: vec![
            Entry { side: 0, block: 0, lo: 0, tag_delta: 0, window: 0, cond: 0, cond_pub: 0 },
            Entry { side: 1, block: 0, lo: 1, tag_delta: 0, window: 0, cond: 0, cond_pub: 0 },
        ],
    }];
    d.program.extend([
        Instr::LdCol { d: 20, col: 2, open: 0 },
        Instr::SqSub { d: 21, a: 20 },
        Instr::Emit { a: 21 },
        Instr::SelProd { d: 24, first: 0, len: 4 },
        Instr::SelProd { d: 40, first: 4, len: 4 },
        Instr::LdChs { d: 56, i: 0, m: 4 },
        Instr::LdCol { d: 60, col: 3, open: 0 },
        Instr::LdCol { d: 61, col: 4, open: 0 },
        Instr::LogUp {
            d: 62,
            tbl: 0,
            z: 20,
            hi: 24,
            lo: 40,
            act: 1,
            lch: vec![(56, 57, 60), (58, 59, 61)],
        },
        Instr::Emit { a: 62 },
        Instr::Emit { a: 63 },
        Instr::LdCh { d: 64, i: 13 },
        Instr::Sqr { d: 65, a: 64 },
        Instr::Sub { d: 66, a: 1, b: 1 },
        Instr::Fma { d: 67, a: 65, b: 66, c: 64 },
        Instr::Fma { d: 68, a: 65, b: 61, c: 60 },
        Instr::Mul { d: 69, a: 67, b: 68 },
        Instr::EmitSum { a: 69 },
    ]);
    d.n_regs = 80;
    d.protocol.sumcheck_degree = 14;
    d.fill_counts();

    let (mut base0, pv) = if masked {
        let (mut b, pv) = fib_trace(7, 2, 3);
        for c in &mut b {
            c.resize(256, 0);
        }
        (b, pv)
    } else {
        // For unmasked control, fib runs on all 256 rows (last = row 255).
        let (b, pv) = fib_trace(8, 2, 3);
        (b, pv)
    };
    base0.push(vec![0u32; 256]);
    let mut base1 = base0.clone();
    base1[2][..128].fill(1);
    if !masked {
        base1[2].fill(1);
    }
    (encode(&d), base0, base1, pub_bytes(&pv))
}

fn mean_var(xs: &[f64]) -> (f64, f64) {
    let n = xs.len() as f64;
    let m = xs.iter().sum::<f64>() / n;
    let v = xs.iter().map(|&x| (x - m) * (x - m)).sum::<f64>() / (n - 1.0);
    (m, v)
}

fn welch_t(a: &[f64], b: &[f64]) -> f64 {
    let (ma, va) = mean_var(a);
    let (mb, vb) = mean_var(b);
    let se = (va / a.len() as f64 + vb / b.len() as f64).sqrt();
    if se == 0.0 {
        if (ma - mb).abs() == 0.0 { 0.0 } else { f64::INFINITY }
    } else {
        (ma - mb) / se
    }
}

#[test]
fn empirical_fresh_seed_statistics_two_witnesses() {
    let (bytes, base0, base1, pb) = statement_with_helpers(true);
    let air = solmath_stark_air::view(&bytes).unwrap();
    let cfg = config_from_air(&air, Sha256.digest(&[&bytes]));
    let lay = Layout::new(&cfg);
    let ncols = cfg.cols();

    // Offsets of published observables to sample across fresh-seed proofs.
    let mask_sum_off = lay.off_semantic + 32 + 5 * cfg.pre_c2_challenges + (5 + 32)
        + 5 * (lay.first_round_row - 1 - cfg.pre_c2_challenges - 1)
        + 5;
    let round0_off = mask_sum_off + 20 + 5;
    let claims_start = lay.off_ood - lay.claims_payload;
    let priv_claim0_off = claims_start + 2 * 20; // col 2, Current opening
    let helper_claim0_off = claims_start + 3 * 20; // col 3 (h1), Current opening
    let priv_mask_claim_off = claims_start + (cfg.num_points * ncols + 2) * 20;
    let priv_ood0_off = lay.off_ood + 2 * 20;
    let helper_ood0_off = lay.off_ood + 3 * 20;
    let priv_q0_off = lay.off_openings + 4 * 2; // query 0, point 0, col 2
    let fold_r0_off = lay.off_round0;
    let final0_off = lay.off_final;

    let labels = [
        ("mask_sum[0]", mask_sum_off),
        ("round0_c0[0]", round0_off),
        ("priv_claim0[0]", priv_claim0_off),
        ("helper_claim0[0]", helper_claim0_off),
        ("priv_mask_claim[0]", priv_mask_claim_off),
        ("priv_ood0[0]", priv_ood0_off),
        ("helper_ood0[0]", helper_ood0_off),
        ("priv_query0_p0", priv_q0_off),
        ("fold_r0_c0_lo[0]", fold_r0_off),
        ("final0_lo[0]", final0_off),
    ];

    const N_SAMPLES: usize = 128;
    let mut vals: [Vec<Vec<f64>>; 2] = [
        vec![Vec::with_capacity(N_SAMPLES); labels.len()],
        vec![Vec::with_capacity(N_SAMPLES); labels.len()],
    ];
    let mut c1_roots = std::collections::HashSet::new();
    let mut c2_roots = std::collections::HashSet::new();
    let mut folded_roots = std::collections::HashSet::new();

    for (w_idx, base) in [&base0, &base1].iter().enumerate() {
        for i in 0..N_SAMPLES {
            let seed = Sha256.digest(&[b"review_c_emp_v1", &[w_idx as u8], &(i as u32).to_le_bytes()]);
            let (proof, _) = prove_air(&bytes, &[&pb], base, &[], &AirRandomness::Seed(seed), false, Sha256)
                .expect("masked proof");
            solmath_stark::verify(&cfg, &[&pb], &proof, &AirEvaluator { air }, &air.weights(), Sha256)
                .expect("verify");

            assert!(c1_roots.insert(proof[16..48].to_vec()), "duplicate C1 root");
            let c2_at = lay.off_semantic + 32 + 5 * lay.c2_row + 5;
            assert!(c2_roots.insert(proof[c2_at..c2_at + 32].to_vec()), "duplicate C2 root");
            assert!(
                folded_roots.insert(proof[lay.off_folded_root..lay.off_round1].to_vec()),
                "duplicate folded root"
            );

            for (k, &(_, off)) in labels.iter().enumerate() {
                vals[w_idx][k].push(rd_u32(&proof, off) as f64 / P_F64);
            }
        }
    }

    // For uniform draws in [0, 1), expected mean = 0.5, expected var = 1/12 = 0.0833.
    // Check no published observable separates witness 0 from witness 1 (|t| < 4.0 for all 10 stats).
    for (k, &(name, _)) in labels.iter().enumerate() {
        let (m0, v0) = mean_var(&vals[0][k]);
        let (m1, v1) = mean_var(&vals[1][k]);
        let t = welch_t(&vals[0][k], &vals[1][k]);
        eprintln!(
            "EMP {:18} | w0 mean={m0:.4} var={v0:.4} | w1 mean={m1:.4} var={v1:.4} | Welch t={t:+.3}",
            name
        );
        assert!(t.abs() < 4.0, "observable {name} separated w0 and w1 with Welch t={t}");
        assert!((m0 - 0.5).abs() < 0.12 && (m1 - 0.5).abs() < 0.12, "{name} mean far from 0.5");
    }

    // Negative control: unmasked (`masked = false`) leaks the private witness immediately on every proof!
    let (u_bytes, u_base0, u_base1, u_pb) = statement_with_helpers(false);
    let u_air = solmath_stark_air::view(&u_bytes).unwrap();
    let u_cfg = config_from_air(&u_air, Sha256.digest(&[&u_bytes]));
    let u_lay = Layout::new(&u_cfg);
    let u_priv_claim0 = u_lay.off_ood - u_lay.claims_payload + 2 * 20;
    for s in 0u8..4 {
        let (p0, _) = prove_air(&u_bytes, &[&u_pb], &u_base0, &[], &AirRandomness::Seed([s; 32]), false, Sha256).unwrap();
        let (p1, _) = prove_air(&u_bytes, &[&u_pb], &u_base1, &[], &AirRandomness::Seed([s + 10; 32]), false, Sha256).unwrap();
        // When unmasked, col 2 = 0 everywhere => MLE(col 2, alpha) == 0; col 2 = 1 everywhere => MLE(col 2, alpha) == 1!
        assert_eq!(&p0[u_priv_claim0..u_priv_claim0 + 20], &[0u8; 20], "unmasked w0 leaks exact 0");
        let mut one = [0u8; 20];
        one[0] = 1;
        assert_eq!(&p1[u_priv_claim0..u_priv_claim0 + 20], &one, "unmasked w1 leaks exact 1");
    }
}

#[test]
fn fixed_seed_byte_diff_explains_every_region() {
    let (bytes, base0, base1, pb) = statement_with_helpers(true);
    let air = solmath_stark_air::view(&bytes).unwrap();
    let cfg = config_from_air(&air, Sha256.digest(&[&bytes]));
    let lay = Layout::new(&cfg);

    let seed = [0x99u8; 32];
    let (p0, _) = prove_air(&bytes, &[&pb], &base0, &[], &AirRandomness::Seed(seed), false, Sha256).unwrap();
    let (p1, _) = prove_air(&bytes, &[&pb], &base1, &[], &AirRandomness::Seed(seed), false, Sha256).unwrap();
    assert_eq!(p0.len(), p1.len());

    // Build exact exhaustive, contiguous partition of [0, lay.proof_bytes).
    let mut regions: Vec<(&'static str, usize, usize, bool)> = Vec::new(); // (name, start, end, expect_identical)
    regions.push(("header", 0, lay.off_semantic, true));
    let mut at = lay.off_semantic;
    regions.push(("c1_root", at, at + 32, false));
    at += 32;
    for row in 0..lay.first_round_row {
        let (_, size) = lay.row_shape(&cfg, row).unwrap();
        regions.push(("sem_rec_hdr", at, at + 5, true));
        at += 5;
        if size > 0 {
            if row == lay.c2_row {
                regions.push(("c2_root", at, at + size, false));
            } else {
                // mask_sum row! Depends ONLY on D (derived from seed), NOT witness -> IDENTICAL under fixed seed!
                regions.push(("mask_sum", at, at + size, true));
            }
            at += size;
        }
    }
    for _r in 0..cfg.log_rows {
        regions.push(("round_hdr", at, at + 5, true));
        at += 5;
        regions.push(("round_payload", at, at + lay.round_payload, false));
        at += lay.round_payload;
    }
    regions.push(("claims_hdr", at, at + 5, true));
    at += 5;
    regions.push(("claims_payload", at, at + lay.claims_payload, false));
    at += lay.claims_payload;
    assert_eq!(at, lay.off_ood);
    regions.push(("ood_evals", lay.off_ood, lay.off_inactive, false));
    regions.push(("boundary_zero", lay.off_inactive, lay.off_round0, true));
    regions.push(("fold_round0", lay.off_round0, lay.off_folded_root, false));
    regions.push(("folded_root", lay.off_folded_root, lay.off_round1, false));
    regions.push(("fold_round1", lay.off_round1, lay.off_final, false));
    regions.push(("final_msg", lay.off_final, lay.off_openings, false));
    regions.push(("openings_and_salts", lay.off_openings, lay.off_nodes, false));
    regions.push(("merkle_c1_slot", lay.slot_off[0], lay.slot_off[1], false));
    regions.push(("merkle_c2_slot", lay.slot_off[1], lay.slot_off[2], false));
    regions.push(("merkle_folded_slot", lay.slot_off[2], lay.slot_off[3], false));
    regions.push(("final_certificate", lay.off_certificate, lay.off_geometry, false));
    regions.push(("geometry_hints", lay.off_geometry, lay.proof_bytes, false));

    // Verify partition is exact and contiguous covering every byte.
    let mut cursor = 0usize;
    let mut total_diff = 0usize;
    let mut total_same = 0usize;
    for &(name, start, end, expect_identical) in &regions {
        assert_eq!(start, cursor, "gap/overlap before {name}");
        assert!(start <= end);
        cursor = end;
        let diff_bytes = p0[start..end].iter().zip(&p1[start..end]).filter(|(a, b)| a != b).count();
        let len = end - start;
        if expect_identical {
            assert_eq!(
                diff_bytes, 0,
                "fixed-seed region {name} [{start}..{end}) expected identical, found {diff_bytes} differing bytes"
            );
            total_same += len;
        } else {
            assert!(
                diff_bytes > 0,
                "fixed-seed region {name} [{start}..{end}) expected to differ between w0 and w1"
            );
            total_diff += diff_bytes;
        }
        eprintln!(
            "DIFF {:20} [{:5}..{:5}) len={:5} diff={:5} ({})",
            name,
            start,
            end,
            len,
            diff_bytes,
            if expect_identical { "IDENTICAL" } else { "DIFFERS" }
        );
    }
    assert_eq!(cursor, lay.proof_bytes);
    eprintln!("TOTAL proof={}B exact_identical_regions={}B differing_bytes={}B", lay.proof_bytes, total_same, total_diff);
}
