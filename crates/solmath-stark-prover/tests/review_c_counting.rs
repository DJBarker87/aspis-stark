//! Per-layout (prefix, interval, runs, declared) revealed values vs
//! independent random cells, compared against registration capacity checks
//! and the prover's rank self-check.

use solmath_stark::domain::{correction, doublem, line_node, mulm};
use solmath_stark::layout::Layout;
use solmath_stark::points::opening_point;
use solmath_stark::{Challenges, Digest32};
use solmath_stark_air::builder::{encode, DeclaredMask, Entry, Instr, Positions, Table, Window};
use solmath_stark_prover::air::{config_from_air, prove_air, AirEvaluator, AirProveError, AirRandomness};
use solmath_stark_prover::demo::{fib_trace, masked_fib, pub_bytes};
use solmath_stark_prover::poly::{eq_table, lift, ood_basis, row_of};
use solmath_stark_prover::{ProveError, Sha256, F};

/// Independent F-rank computation (row-echelon over F) to check helper F-rank directly.
fn f_rank(cols: impl Iterator<Item = Vec<F>>, height: usize) -> usize {
    let mut basis = vec![Vec::<F>::new(); height];
    let mut r = 0;
    for mut v in cols {
        for (i, piv) in basis.iter_mut().enumerate() {
            let a = v[i];
            if a == F::ZERO {
                continue;
            }
            if piv.is_empty() {
                let inv = a.try_inv().expect("nonzero pivot");
                for x in &mut v[i..] {
                    *x = x.mul(inv);
                }
                *piv = v;
                r += 1;
                if r == height {
                    return r;
                }
                break;
            }
            for (x, &p) in v[i..].iter_mut().zip(&piv[i..]) {
                *x = x.sub(a.mul(p));
            }
        }
    }
    r
}

struct LayoutCounts {
    name: &'static str,
    rows: usize,
    active: usize,
    reserved_next: usize,
    free_cells: usize,
    o: usize,
    k: usize,
    q: usize,
    d: usize,
    base_revealed_m31: usize,
    helper_revealed_f: usize,
    d_selected: usize,
    d_round_revealed_f: usize,
    d_spare_cells: usize,
    d_spare_revealed_f: usize,
    uv_cells_f: usize,
    batch_revealed_g: usize,
    proof_bytes: usize,
}

fn check_layout_counts_and_ranks(
    name: &'static str,
    bytes: &[u8],
    base: &[Vec<u32>],
    public: &[u8],
    seed: [u8; 32],
    has_helpers: bool,
) -> LayoutCounts {
    let air = solmath_stark_air::view(bytes).expect("view");
    let cfg = config_from_air(&air, Sha256.digest(&[bytes]));
    let lay = Layout::new(&cfg);
    let n = cfg.log_rows as usize;
    let rows = 1 << n;

    let (proof, _) = prove_air(bytes, &[public], base, &[], &AirRandomness::Seed(seed), false, Sha256)
        .unwrap_or_else(|e| panic!("{name}: prove failed: {e:?}"));
    let mut tape = Challenges::default();
    solmath_stark::verify_recording(
        &cfg,
        &[public],
        &proof,
        &AirEvaluator { air },
        &air.weights(),
        Sha256,
        &mut tape,
    )
    .unwrap_or_else(|e| panic!("{name}: verify failed: {e:?}"));

    let extra = air.reserve_next() as usize;
    let mut free = vec![true; rows];
    let mut active = 0usize;
    let mut reserved_next = 0usize;
    for (a, b) in air.intervals() {
        active += (b - a) as usize;
        reserved_next += extra;
        free[a as usize..b as usize + extra].fill(false);
    }
    let free_cells = free.iter().filter(|&&b| b).count();

    let o = cfg.num_points;
    let k = cfg.ood_points;
    let q = cfg.queries;
    let d = cfg.sumcheck_degree;

    // Independent per-column revealed counts:
    // Base (M31): 5*(o + 1 + k) + 4*q
    let base_revealed_m31 = 5 * (o + 1 + k) + 4 * q;
    // Helper (F): o + 1 + k + 4*q
    let helper_revealed_f = o + 1 + k + 4 * q;
    // D selected (F): n*(d + 1) cells; revealed via mask_sum (1) + n round polynomials (n*d) = 1 + n*d
    let d_selected = n * (d + 1);
    let d_round_revealed_f = 1 + n * d;
    // D spare (F): N - n*(d + 1) cells; revealed directly: o + k + 4*q (mask claim determined by sumcheck)
    let d_spare_cells = rows - d_selected;
    let d_spare_revealed_f = o + k + 4 * q;
    // U, V (F): 2*N cells (= N elements of G), hides entire G-batch:
    // boundary(0 in prefix/interval/runs) + r0(6 G) + r1(6 G) + folded_openings(<=4q G) + final(N/16 G)
    let uv_cells_f = 2 * rows;
    let batch_revealed_g = 6 + 6 + 4 * q + rows / 16;

    assert!(free_cells >= base_revealed_m31, "{name}: base free {free_cells} < revealed {base_revealed_m31}");
    assert!(d_selected >= d_round_revealed_f, "{name}: D selected {d_selected} < rounds {d_round_revealed_f}");
    assert!(d_spare_cells >= d_spare_revealed_f, "{name}: D spare {d_spare_cells} < revealed {d_spare_revealed_f}");
    assert!(uv_cells_f >= 2 * (o + 1 + k + 4 * q), "{name}: UV cells insufficient");

    // Check registration's padding_fits matches our count.
    let tau0 = cfg.tau[0];
    assert!(
        air.padding_fits(tau0, q as u32, base_revealed_m31 as u32),
        "{name}: padding_fits failed"
    );

    // Independently check actual M31 base rank, F helper rank, F spare D rank, and U,V basis condition!
    let mut mw = vec![F::ZERO; rows - d_selected];
    for &x in &tape.alpha {
        let mut p = F::ONE;
        for _ in 0..(d + 1) {
            mw.push(p);
            p = p.mul(x);
        }
    }
    let mut ordinary = Vec::new();
    for &pt in &cfg.points[..o] {
        let mut x = vec![F::ZERO; n];
        opening_point(pt, &tape.alpha, &mut x);
        ordinary.push(eq_table(&x));
    }
    let ood: Vec<_> = tape.ood.iter().map(|z| (ood_basis(z.x, n), z.y)).collect();
    let corr = correction(cfg.log_rows + cfg.log_blowup);
    let nodes: Vec<_> = tape
        .queries
        .iter()
        .map(|&u| {
            let mut t = line_node(u as usize, corr);
            let mut factors = Vec::with_capacity(n - 2);
            for _ in 2..n {
                factors.push(t);
                t = doublem(t);
            }
            factors
        })
        .collect();

    let eval_f_col = |j: usize, include_mask: bool| -> Vec<F> {
        let mut v = Vec::new();
        let r = row_of(&cfg, j);
        for a in &ordinary {
            v.push(a[r]);
        }
        for (b, y) in &ood {
            let x = b[j / 2];
            v.push(if j & 1 == 0 { x } else { x.mul(*y) });
        }
        if include_mask {
            v.push(mw[j]);
        }
        for factors in &nodes {
            let mut term = 1u32;
            for (i, &t) in factors.iter().enumerate() {
                if (j >> (2 + i)) & 1 != 0 {
                    term = mulm(term, t);
                }
            }
            let mut blk = [F::ZERO; 4];
            blk[j & 3] = lift(term);
            v.extend(blk);
        }
        v
    };

    let eval_m31_col = |j: usize| -> Vec<F> {
        let fv = eval_f_col(j, true);
        let dense = o + k + 1;
        let mut v = Vec::with_capacity(base_revealed_m31);
        for &x in &fv[..dense] {
            v.extend(x.0.map(lift));
        }
        v.extend_from_slice(&fv[dense..]);
        v
    };

    let base_rk = f_rank(
        (0..rows).filter(|&j| free[row_of(&cfg, j)]).map(eval_m31_col),
        base_revealed_m31,
    );
    assert_eq!(base_rk, base_revealed_m31, "{name}: base M31 rank deficient");

    if has_helpers {
        let helper_rk = f_rank(
            (0..rows)
                .filter(|&j| free[row_of(&cfg, j)])
                .map(|j| eval_f_col(j, true)),
            helper_revealed_f,
        );
        assert_eq!(helper_rk, helper_revealed_f, "{name}: helper F rank deficient");
    }

    let spare_rk = f_rank(
        (0..d_spare_cells).map(|j| eval_f_col(j, false)),
        d_spare_revealed_f,
    );
    assert_eq!(spare_rk, d_spare_revealed_f, "{name}: spare D F rank deficient");

    let ui = cfg.base_cols + cfg.c2_ext_cols - 2;
    let (u, v) = (tape.g[ui], tape.g[ui + 1]);
    assert_ne!(u.lo.mul(v.hi), u.hi.mul(v.lo), "{name}: U,V multipliers linearly dependent");

    // Verify boundary claim is zero for prefix/interval/runs layouts.
    assert_eq!(
        &proof[lay.off_inactive..lay.off_round0],
        &[0u8; 40],
        "{name}: expected zero boundary claim"
    );

    LayoutCounts {
        name,
        rows,
        active,
        reserved_next,
        free_cells,
        o,
        k,
        q,
        d,
        base_revealed_m31,
        helper_revealed_f,
        d_selected,
        d_round_revealed_f,
        d_spare_cells,
        d_spare_revealed_f,
        uv_cells_f,
        batch_revealed_g,
        proof_bytes: proof.len(),
    }
}

#[test]
fn count_prefix_interval_runs_and_declared_layouts() {
    // 1. Prefix layout (FLAG_PREFIX only, A = N/2 = 128, with copy table / 2 helpers).
    let mut d_prefix = masked_fib(8, 4, 4);
    d_prefix.n_base = 3;
    d_prefix.n_c2 = 4;
    d_prefix.protocol.zk = Some(7);
    d_prefix.tau.swap(0, 1);
    d_prefix.tables = vec![Table {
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
    d_prefix.program.extend([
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
    d_prefix.n_regs = 80;
    d_prefix.protocol.sumcheck_degree = 14;
    d_prefix.fill_counts();
    let (mut base_pre, pv_pre) = fib_trace(7, 2, 3);
    base_pre.push(vec![0u32; 128]);
    for c in &mut base_pre {
        c.resize(256, 0);
    }
    let pb_pre = pub_bytes(&pv_pre);
    let c_prefix = check_layout_counts_and_ranks(
        "prefix(N=256,helpers)",
        &encode(&d_prefix),
        &base_pre,
        &pb_pre,
        [11u8; 32],
        true,
    );

    // 2. Interval layout (FLAG_PREFIX | FLAG_INTERVAL, tight [0, 214), free = 41 == required).
    let mut d_interval = masked_fib(8, 4, 4);
    d_interval.active = vec![(0, 214)];
    d_interval.protocol.sumcheck_degree = 12;
    d_interval.fill_counts();
    let (base_full, _) = fib_trace(8, 2, 3);
    let pb_int = pub_bytes(&[base_full[0][0], base_full[1][0], base_full[1][127]]);
    let c_interval = check_layout_counts_and_ranks(
        "interval(N=256,A=214)",
        &encode(&d_interval),
        &base_full,
        &pb_int,
        [22u8; 32],
        false,
    );
    assert_eq!(c_interval.free_cells, c_interval.base_revealed_m31);

    // 3. Active runs layout (FLAG_PREFIX | FLAG_ACTIVE_RUNS, [0, 128) U [144, 160), 2 reserved successors).
    let mut d_runs = masked_fib(8, 4, 4);
    d_runs.active = vec![(0, 128), (144, 160)];
    d_runs.protocol.sumcheck_degree = 12;
    d_runs.fill_counts();
    let c_runs = check_layout_counts_and_ranks(
        "runs(N=256,2runs)",
        &encode(&d_runs),
        &base_full,
        &pb_int,
        [33u8; 32],
        false,
    );
    assert_eq!(c_runs.active, 144);
    assert_eq!(c_runs.reserved_next, 2);
    assert_eq!(c_runs.free_cells, 256 - 144 - 2);

    // 4. Declared layout (FLAG_DECLARED): validate accepts without U/V or free-cell count,
    //    and seeded prove_air explicitly refuses it (author must supply ProverZk + guard).
    let mut d_decl = masked_fib(8, 4, 4);
    d_decl.masked = false;
    d_decl.active = vec![];
    d_decl.protocol.sumcheck_degree = 11; // width = 12 = 2*6 (even for paired kind 0)
    // 8 rounds, width 12 -> 2 blocks per round = 16 blocks = N/16 (Wait: 8*12 = 96 positions;
    // paired kind 0 needs 2 blocks per round = 16 blocks = 256 cells, all 16 blocks of N=256).
    d_decl.declared = Some(DeclaredMask {
        boundary: (0..16).map(|b| if b < 8 { 0x0000 } else { 0xffff }).collect(),
        positions: Positions::Pairs(vec![(0, 2, 8)]),
    });
    d_decl.fill_counts();
    let decl_bytes = encode(&d_decl);
    solmath_stark_air::validate(&decl_bytes).expect("declared validate");
    let decl_air = solmath_stark_air::view(&decl_bytes).unwrap();
    assert!(decl_air.declared() && !decl_air.masked);
    // Seeded prove_air MUST refuse declared descriptions.
    let err = prove_air(&decl_bytes, &[&pb_int], &base_full, &[], &AirRandomness::Seed([44u8; 32]), false, Sha256);
    assert!(
        matches!(err, Err(AirProveError::Prove(ProveError::Config))),
        "prove_air must reject FLAG_DECLARED: got {err:?}"
    );

    for c in [&c_prefix, &c_interval, &c_runs] {
        eprintln!(
            "LAYOUT {:22} N={:4} act={:3} res={:1} free={:3} | o={} k={} q={:2} d={:2} | base_req(M31)={:3} helper_req(F)={:3} | D_sel={:3} (rounds={:3}) D_spare={:3} (req={:2}) | UV(F)={:4} batch_rev(G)={:3} | proof={}B",
            c.name, c.rows, c.active, c.reserved_next, c.free_cells,
            c.o, c.k, c.q, c.d,
            c.base_revealed_m31, c.helper_revealed_f,
            c.d_selected, c.d_round_revealed_f, c.d_spare_cells, c.d_spare_revealed_f,
            c.uv_cells_f, c.batch_revealed_g, c.proof_bytes
        );
    }
}
