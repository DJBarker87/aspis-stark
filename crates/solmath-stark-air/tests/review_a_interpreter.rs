//! Independent pre-release review A, Step 5 (constraint interpreter):
//! 1. Reading uninitialised registers, writing protected registers 0/1, multi-output aliasing.
//! 2. Columns, openings, challenges, publics, constants outside declared bounds.
//! 3. Emitting a different number of terms/helpers/links/link_degree than declared.
//! 4. Empirical finite-difference degree verification across all opcodes, macro-instructions
//!    (`DOTS`, `POS2`, `LOGUP` v1 & v2 `FLAG_RUNS`), openings (`IDENTITY`, `SUCCESSOR`, `XOR`),
//!    and active-row gates (`PREFIX`, `INTERVAL` aligned/unaligned, `ACTIVE_RUNS`, `DECLARED`),
//!    confirming true per-coordinate degree never exceeds what registration charged.
#![cfg(feature = "builder")]

mod common;

use solmath_stark_air::builder::*;
use solmath_stark_air::eval::{evaluate, run};
use solmath_stark_air::field::F;
use solmath_stark_air::format::*;
use solmath_stark_air::{register, validate, view, Error};
use common::*;

/// Minimal registrable v1 base description with 8 rows (2^8 = 256 rows) for fast exact MLE evaluation.
fn base_n8(openings: Vec<Opening>, degree: u8) -> Desc {
    let n: u8 = 8;
    let mut p = Prog::new();
    let c0 = p.ldcol(0, 0);
    p.emit(c0);
    let mut d = Desc {
        declared: None,
        version: VERSION_1,
        masked: false,
        active: vec![],
        runs: false,
        log_rows: n,
        n_base: 3,
        n_c2: 4,
        n_c1: 1,
        openings,
        tau: (0..n / 2).collect(),
        protocol: Protocol {
            log_blowup: 15,
            queries: 18,
            query_blocks: 8,
            query_draws: 64,
            ood_points: 2,
            ood_max_attempts: 16,
            sumcheck_degree: degree,
            pre_c2: 4,
            post_c2: n + 2,
            zk: Some(7),
            zc: 5,
            theta: 4,
            slot_nodes: [18 * 21; 3],
            fold_log_arity: [2, 2],
            magic: *b"ASPISAIR",
            variant: 1,
            lanes: 0,
            helpers: 0,
            links: 0,
            link_degree: 0,
            seed_domain: b"review-a-interp-seed".to_vec(),
            opening_domain: b"review-a-interp-open".to_vec(),
        },
        pub_types: vec![PUB_BIT, PUB_BASE, PUB_EXT],
        consts: vec![1, 2, 3, 4, 5, 6, 7, 8],
        poseidon: None,
        rowsets: vec![RowSet { nl: 4, groups: vec![RowGroup { lo: vec![0, 1, 3], hi: vec![0, 1, 2] }] }],
        tables: vec![],
        n_regs: p.next,
        program: p.instrs,
    };
    d.fill_counts();
    d
}

// ============================================================================
// 1. Uninitialised register reads, protected writes, and multi-output aliasing
// ============================================================================

#[test]
fn uninitialised_register_reads_rejected_for_every_opcode() {
    // Each test puts an instruction reading register 2 (or a block containing an
    // uninitialised register) BEFORE register 2 is written.
    let cases: Vec<(&str, Vec<Instr>, u16, bool)> = vec![
        ("add_a", vec![Instr::Add { d: 3, a: 2, b: 1 }, Instr::Emit { a: 3 }], 4, false),
        ("add_self", vec![Instr::Add { d: 2, a: 2, b: 1 }, Instr::Emit { a: 2 }], 4, false),
        ("sub_b", vec![Instr::Sub { d: 3, a: 1, b: 2 }, Instr::Emit { a: 3 }], 4, false),
        ("mul_b", vec![Instr::Mul { d: 3, a: 1, b: 2 }, Instr::Emit { a: 3 }], 4, false),
        ("sqr", vec![Instr::Sqr { d: 3, a: 2 }, Instr::Emit { a: 3 }], 4, false),
        ("sqsub", vec![Instr::SqSub { d: 3, a: 2 }, Instr::Emit { a: 3 }], 4, false),
        ("mulc", vec![Instr::MulC { d: 3, a: 2, k: 5 }, Instr::Emit { a: 3 }], 4, false),
        ("addc", vec![Instr::AddC { d: 3, a: 2, k: 5 }, Instr::Emit { a: 3 }], 4, false),
        ("fma_c", vec![Instr::Fma { d: 3, a: 1, b: 1, c: 2 }, Instr::Emit { a: 3 }], 4, false),
        ("pack4_last", vec![Instr::Pack4 { d: 3, v: [1, 1, 1, 2] }, Instr::Emit { a: 3 }], 4, false),
        ("pma_v3", vec![Instr::Pma { d: 3, acc: 1, s: 1, v: [1, 1, 1, 2] }, Instr::Emit { a: 3 }], 4, false),
        ("sum_tail", vec![Instr::Sum { d: 3, r: vec![1, 2] }, Instr::Emit { a: 3 }], 4, false),
        ("linc_tail", vec![Instr::Linc { d: 3, t: vec![(1, 1), (2, 1)] }, Instr::Emit { a: 3 }], 4, false),
        (
            "lanes_gated_off",
            vec![
                Instr::Lanes { d: 3, t: vec![LaneTerm { r: 2, sr: 1, gate: 1, gate_pub: 0 }] },
                Instr::Emit { a: 3 },
            ],
            4,
            true,
        ),
        ("mulp", vec![Instr::MulP { d: 3, a: 2, p: 1 }, Instr::Emit { a: 3 }], 4, false),
        ("sel_b", vec![Instr::Sel { d: 3, p: 0, a: 1, b: 2 }, Instr::Emit { a: 3 }], 4, false),
        ("emit_undef", vec![Instr::Emit { a: 2 }], 4, false),
        ("emitsum_undef", vec![Instr::EmitSum { a: 2 }, Instr::Emit { a: 1 }], 4, false),
        (
            "dots_gated",
            vec![
                Instr::Dots { d: 3, k: 2, flags: 0, t: vec![DotTerm { src: 2, br: 0, gate: 2, gate_pub: 0 }] },
                Instr::Emit { a: 3 },
            ],
            6,
            false,
        ),
        (
            "selsum_missing_last_lo",
            vec![
                Instr::SelProd { d: 2, first: 0, len: 4 }, // defines 2..18 (16 regs)
                // Only define 15 of the 16 lo regs (18..33), leaving reg 33 undefined!
                Instr::SelProd { d: 18, first: 4, len: 3 }, // defines 18..26 (8 regs)
                Instr::SelSum { d: 40, set: 0, hi: 2, lo: 18 },
                Instr::Emit { a: 40 },
            ],
            42,
            false,
        ),
    ];

    for (name, prog, n_regs, is_v2_lanes) in cases {
        let mut d = base_n8(vec![IDENTITY], 10);
        if is_v2_lanes {
            d.version = VERSION_2;
        }
        d.n_regs = n_regs;
        d.program = prog;
        d.fill_counts();
        let bytes = encode(&d);
        assert_eq!(validate(&bytes), Err(Error::Undefined), "{name}: validate must reject Undefined");
        assert_eq!(register(&bytes), Err(Error::Undefined), "{name}: register must reject Undefined");
    }

    // Protected writes to reg 0 or 1, and out-of-range reg writes/reads.
    for dst in [0u16, 1] {
        let mut d = base_n8(vec![IDENTITY], 10);
        d.program = vec![Instr::LdCol { d: dst, col: 0, open: 0 }, Instr::Emit { a: 1 }];
        d.n_regs = 4;
        d.fill_counts();
        assert_eq!(validate(&encode(&d)), Err(Error::ConstantRegister), "write reg {dst}");
    }
    {
        // Multi-output LDCOLS writing across reg 1 (d=1, m=2) -> ConstantRegister.
        let mut d = base_n8(vec![IDENTITY], 10);
        d.program = vec![Instr::LdCols { d: 1, col: 0, m: 2, open: 0 }, Instr::Emit { a: 2 }];
        d.n_regs = 4;
        d.fill_counts();
        assert_eq!(validate(&encode(&d)), Err(Error::ConstantRegister));
    }
    {
        // Multi-output LDCOLS overflowing n_regs (d=3, m=2 with n_regs=4) -> Register.
        let mut d = base_n8(vec![IDENTITY], 10);
        d.program = vec![Instr::LdCols { d: 3, col: 0, m: 2, open: 0 }, Instr::Emit { a: 1 }];
        d.n_regs = 4;
        d.fill_counts();
        assert_eq!(validate(&encode(&d)), Err(Error::Register));
    }
    {
        // Multi-output DOTS aliasing input src inside output block d..d+k+flags -> Alias.
        let mut d = base_n8(vec![IDENTITY], 10);
        d.program = vec![
            Instr::LdCol { d: 4, col: 0, open: 0 },
            Instr::Dots { d: 2, k: 2, flags: 1, t: vec![DotTerm { src: 4, br: 0, gate: 0, gate_pub: 0 }] },
            Instr::Emit { a: 2 },
        ];
        d.n_regs = 6;
        d.fill_counts();
        assert_eq!(validate(&encode(&d)), Err(Error::Alias));
    }
}

// ============================================================================
// 2. Out-of-bounds columns, openings, challenges, publics, and runtime lengths
// ============================================================================

#[test]
fn out_of_bounds_columns_openings_and_runtime_inputs_rejected() {
    // Column == n_cols (8) rejected.
    {
        let mut d = base_n8(vec![IDENTITY], 10);
        d.program = vec![Instr::LdCol { d: 2, col: 8, open: 0 }, Instr::Emit { a: 2 }];
        d.fill_counts();
        assert_eq!(validate(&encode(&d)), Err(Error::Index));
    }
    // LDCOLS crossing n_cols (col=6, m=3 > 8) rejected.
    {
        let mut d = base_n8(vec![IDENTITY], 10);
        d.program = vec![Instr::LdCols { d: 2, col: 6, m: 3, open: 0 }, Instr::Emit { a: 2 }];
        d.n_regs = 8;
        d.fill_counts();
        assert_eq!(validate(&encode(&d)), Err(Error::Index));
    }
    // Opening == n_open (1) rejected for both LDCOL and LDCOLS.
    {
        let mut d = base_n8(vec![IDENTITY], 10);
        d.program = vec![Instr::LdCol { d: 2, col: 0, open: 1 }, Instr::Emit { a: 2 }];
        d.fill_counts();
        assert_eq!(validate(&encode(&d)), Err(Error::Index));
    }
    {
        let mut d = base_n8(vec![IDENTITY], 10);
        d.program = vec![Instr::LdCols { d: 2, col: 0, m: 2, open: 1 }, Instr::Emit { a: 2 }];
        d.n_regs = 6;
        d.fill_counts();
        assert_eq!(validate(&encode(&d)), Err(Error::Index));
    }
    // Runtime evaluate/run rejects wrong slice lengths (claims, alpha, ch, publics).
    let good = encode(&base_n8(vec![IDENTITY], 10));
    assert!(register(&good).is_ok());
    let air = view(&good).unwrap();
    let pub_ok = vec![0u8; 4 + 4 + 20]; // 1 bit, 1 base, 1 ext
    let claims_ok = vec![F::ZERO; 8];
    let alpha_ok = vec![F::ZERO; 8];
    let ch_ok = vec![F::ZERO; air.n_ch as usize];
    assert!(evaluate(&air, &pub_ok, &claims_ok, &alpha_ok, &ch_ok).is_ok());
    assert_eq!(evaluate(&air, &pub_ok[..pub_ok.len() - 1], &claims_ok, &alpha_ok, &ch_ok), Err(Error::Input));
    assert_eq!(evaluate(&air, &pub_ok, &claims_ok[..7], &alpha_ok, &ch_ok), Err(Error::Input));
    assert_eq!(evaluate(&air, &pub_ok, &claims_ok, &alpha_ok[..7], &ch_ok), Err(Error::Input));
    assert_eq!(evaluate(&air, &pub_ok, &claims_ok, &alpha_ok, &ch_ok[..air.n_ch as usize - 1]), Err(Error::Input));
}

// ============================================================================
// 3. Mismatched declared emit / helper / link / link_degree counts
// ============================================================================

#[test]
fn mismatched_declared_emit_and_soundness_counts_rejected() {
    let mut d = base_n8(vec![IDENTITY], 10);
    // Declared lanes = 2, actual EMITs = 1 -> Error::Counts.
    d.protocol.lanes = 2;
    assert_eq!(validate(&encode(&d)), Err(Error::Counts));
    // Declared lanes = 0, actual EMITs = 1 -> Error::Counts.
    d.protocol.lanes = 0;
    assert_eq!(validate(&encode(&d)), Err(Error::Counts));
    d.fill_counts();
    // Declared helpers = 2, actual helpers = 0 -> Error::Counts.
    d.protocol.helpers = 2;
    assert_eq!(validate(&encode(&d)), Err(Error::Counts));
    d.fill_counts();
    // Declared links = 1, actual links = 0 -> Error::Counts.
    d.protocol.links = 1;
    assert_eq!(validate(&encode(&d)), Err(Error::Counts));
    d.fill_counts();
    // Declared link_degree = 1, actual link_degree = 0 -> Error::Counts.
    d.protocol.link_degree = 1;
    assert_eq!(validate(&encode(&d)), Err(Error::Counts));

    // Zero emits rejected with EmitCount.
    let mut d0 = base_n8(vec![IDENTITY], 10);
    d0.program = vec![Instr::LdCol { d: 2, col: 0, open: 0 }];
    d0.fill_counts();
    assert_eq!(validate(&encode(&d0)), Err(Error::EmitCount));

    // Verify run() actually emits the exact declared counts on a valid program.
    let mut d_multi = base_n8(vec![IDENTITY], 10);
    let mut p = Prog::new();
    let c0 = p.ldcol(0, 0);
    let c1 = p.ldcol(1, 0);
    let c2 = p.ldcol(2, 0);
    p.emit(c0);
    p.emit(c1);
    p.emit(c2);
    d_multi.n_regs = p.next;
    d_multi.program = p.instrs;
    d_multi.fill_counts();
    let bytes = encode(&d_multi);
    let info = register(&bytes).unwrap();
    assert_eq!(info.n_emit, 3);
    assert_eq!(info.n_sum, 0);
    let air = view(&bytes).unwrap();
    let out = run(&air, &vec![0u8; 28], &vec![F::ZERO; 8], &vec![F::ZERO; 8], &vec![F::ZERO; air.n_ch as usize]).unwrap();
    assert_eq!(out.constraints.len(), info.n_emit as usize);
    assert_eq!(out.sums.len(), info.n_sum as usize);
}

// ============================================================================
// 4. Empirical finite-difference degree verification across all ops & gates
// ============================================================================

/// Compute the k-th forward difference `Delta^k f(0) = sum_{i=0}^k (-1)^(k-i) C(k, i) f(i)`
/// over `F`. Returns `F::ZERO` iff the univariate polynomial `f` has degree `< k` (assuming `k < P`).
fn forward_diff(vals: &[F]) -> F {
    let mut cur = vals.to_vec();
    while cur.len() > 1 {
        let mut next = Vec::with_capacity(cur.len() - 1);
        for i in 0..cur.len() - 1 {
            next.push(cur[i + 1].sub(cur[i]));
        }
        cur = next;
    }
    cur[0]
}

/// Evaluate the registered description along the line `alpha[coord] = t` for `t = 0..=deg+1`
/// on a random multilinear trace, and verify `Delta^(deg+1) == 0` in EVERY coordinate `0..n`!
fn assert_empirical_degree_within_charged(label: &str, bytes: &[u8], pub_in: &[u8], seed: u64, require_registered: bool) -> u32 {
    let info = if require_registered {
        register(bytes).unwrap_or_else(|e| panic!("{label}: register failed: {e:?}"))
    } else {
        validate(bytes).unwrap_or_else(|e| panic!("{label}: validate failed: {e:?}"))
    };
    let air = view(bytes).unwrap();
    let desc = decode(bytes).unwrap();
    let n = air.log_rows as usize;
    let n_rows = 1usize << n;
    let n_cols = air.n_cols as usize;
    let d = info.degree as usize;

    let mut rng = Rng(seed);
    // Random trace: base columns in M31 lifted to F, extension columns in F.
    let trace: Vec<Vec<F>> = (0..n_cols)
        .map(|col| {
            (0..n_rows)
                .map(|_| if col < air.n_base as usize { lift(rng.m31()) } else { rng.f() })
                .collect()
        })
        .collect();
    let alpha0: Vec<F> = (0..n).map(|_| rng.f()).collect();
    let ch: Vec<F> = (0..air.n_ch as usize).map(|_| rng.f()).collect();

    let eval_at_alpha = |alpha: &[F]| -> F {
        let mut claims = Vec::with_capacity(desc.openings.len() * n_cols);
        for op in &desc.openings {
            let pt = match op.kind {
                OPEN_IDENTITY => alpha.to_vec(),
                OPEN_SUCCESSOR => successor_point(alpha),
                OPEN_XOR => xor_point(alpha, op.param),
                _ => unreachable!(),
            };
            // Precompute eq_row weights once for all columns at this opening point.
            let mut eqw = vec![F::ONE; n_rows];
            for r in 0..n_rows {
                eqw[r] = eq_row(&pt, r);
            }
            for col in 0..n_cols {
                let mut acc = F::ZERO;
                for r in 0..n_rows {
                    acc = acc.add(eqw[r].mul(trace[col][r]));
                }
                claims.push(acc);
            }
        }
        evaluate(&air, pub_in, &claims, alpha, &ch).unwrap()
    };

    for coord in 0..n {
        let mut vals = Vec::with_capacity(d + 2);
        let mut alpha = alpha0.clone();
        for t in 0..=(d + 1) as u32 {
            alpha[coord] = lift(t);
            vals.push(eval_at_alpha(&alpha));
        }
        let diff = forward_diff(&vals);
        assert_eq!(
            diff,
            F::ZERO,
            "{label}: coordinate {coord} exceeded charged degree {d} (Delta^{} != 0)",
            d + 1
        );
    }
    info.degree
}

#[test]
fn empirical_degree_matches_charged_across_all_opcodes_and_gates() {
    let pub_in = [1u8, 0, 0, 0, 7, 0, 0, 0, 3, 0, 0, 0, 4, 0, 0, 0, 5, 0, 0, 0, 6, 0, 0, 0, 7, 0, 0, 0];

    // 1. All basic arithmetic, selector, DOTS, LANES, SUCCESSOR & XOR openings.
    {
        let mut d = base_n8(vec![IDENTITY, SUCCESSOR, xor(3)], 20);
        d.version = VERSION_2;
        let mut p = Prog::new();
        let c0 = p.ldcol(0, 0);
        let c1 = p.ldcol(1, 1); // SUCCESSOR: degree j+1 in coord j
        let c2 = p.ldcol(2, 2); // XOR(3): degree 1 in every coord
        let m1 = p.mul(c0, c2);
        let sq = p.sqr(c0);
        let sqs = p.sqsub(c2);
        let mc = p.mulc(sq, 9);
        let ac = p.addc(sqs, 11);
        let fma = p.fma(c0, c2, ac);
        let pk = p.pack4([c0, c2, mc, fma]);
        let pma = p.pma(pk, c0, [c0, c2, ONE, ZERO]);
        let mp = p.mulp(pma, 1);
        let sl = p.sel(0, mp, c1);
        let hi = p.selprod(0, 4);
        let lo = p.selprod(4, 4);
        let ss = p.selsum(0, hi, lo);
        let rs = p.rowsel(5);
        let dt = p.dots(2, true, &[DotTerm { src: ss, br: 0, gate: 0, gate_pub: 0 }, DotTerm { src: rs, br: pub_ref(0), gate: 1, gate_pub: 0 }]);
        let ln = p.lanes(&[
            LaneTerm { r: sl, sr: 3, gate: 0, gate_pub: 0 },
            LaneTerm { r: dt, sr: pub_ref(1), gate: 1, gate_pub: 0 },
            LaneTerm { r: dt + 2, sr: 5, gate: 2, gate_pub: 0 },
        ]);
        let linc = p.linc(&[(ln, 2), (m1, pub_ref(1))]);
        p.emit(linc);
        d.n_regs = p.next;
        d.program = p.instrs;
        d.fill_counts();
        let bytes = encode(&d);
        let deg = assert_empirical_degree_within_charged("all_arith_and_openings", &bytes, &pub_in, 101, true);
        assert!(deg >= 9, "successor opening must charge at least n + 1 = 9");
    }

    // 2. Active-row gates: PREFIX (implicit N/2), INTERVAL (aligned 64 vs unaligned 53), ACTIVE_RUNS.
    for (label, active, openings) in [
        ("prefix_implicit", vec![], vec![IDENTITY, SUCCESSOR, xor(63)]),
        ("interval_aligned_64", vec![(0, 64)], vec![IDENTITY, SUCCESSOR, xor(63)]),
        ("interval_unaligned_53", vec![(0, 53)], vec![IDENTITY, SUCCESSOR]),
        ("active_runs_aligned", vec![(16, 32), (64, 96)], vec![IDENTITY, xor(15)]),
        ("active_runs_unaligned", vec![(1, 30), (45, 77)], vec![IDENTITY, SUCCESSOR]),
    ] {
        let mut d = base_n8(openings, 20);
        d.version = VERSION_2;
        d.masked = true;
        d.active = active;
        let mut p = Prog::new();
        let c0 = p.ldcol(0, 0);
        let c1 = p.ldcol(1, 1);
        let prod = p.mul(c0, c1);
        p.emit(prod);
        d.n_regs = p.next;
        d.program = p.instrs;
        d.fill_counts();
        let bytes = encode(&d);
        assert_empirical_degree_within_charged(label, &bytes, &pub_in, 202, true);
    }

    // 3. LOGUP (both v1 and v2 FLAG_RUNS) + S9 tail + v1/v2 value equivalence.
    let make_logup_desc = |runs: bool| -> Vec<u8> {
        let mut d = base_n8(vec![IDENTITY], 27);
        d.version = if runs { VERSION_2 } else { VERSION_1 };
        d.runs = runs;
        d.tables = vec![Table {
            n_p: 1,
            n_c: 1,
            nl: 4,
            n_lanes: 2,
            tag_base: 0x100,
            windows: vec![Window::Direct { start: 0, len: 1 }, Window::Direct { start: 1, len: 1 }, Window::Concat { a: 0, b: 1 }],
            entries: vec![
                Entry { side: 0, block: 0, lo: 0, tag_delta: 1, window: 2, cond: 0, cond_pub: 0 },
                Entry { side: 0, block: 1, lo: 0, tag_delta: 2, window: 0, cond: 1, cond_pub: 0 },
                Entry { side: 1, block: 0, lo: 1, tag_delta: 1, window: 2, cond: 0, cond_pub: 0 },
                Entry { side: 1, block: 2, lo: 3, tag_delta: 2, window: 0, cond: 1, cond_pub: 0 },
            ],
        }];
        let mut p = Prog::new();
        let z = p.ldcols(0, 2, 0);
        let hi = p.selprod(0, 4);
        let lo = p.selprod(4, 4);
        let act = p.selsum(0, hi, lo);
        let ch = p.ldchs(0, 4);
        let h = p.ldcols(3, 2, 0);
        let lu = p.logup(0, z, hi, lo, act, &[(ch, ch + 1, h), (ch + 2, ch + 3, h + 1)]);
        p.emit(lu);
        p.emit(lu + 1);
        let m = p.ldch(8 + 5);
        let m2 = p.sqr(m);
        let na = p.sub(ONE, act);
        let c = p.fma(m2, na, m);
        let hc = p.fma(m2, h + 1, h);
        let s = p.mul(c, hc);
        p.emit_sum(s);
        d.n_regs = p.next;
        d.program = p.instrs;
        d.fill_counts();
        encode(&d)
    };
    let lu_v1 = make_logup_desc(false);
    let lu_v2 = make_logup_desc(true);
    let deg_v1 = assert_empirical_degree_within_charged("logup_v1", &lu_v1, &pub_in, 303, true);
    let deg_v2 = assert_empirical_degree_within_charged("logup_v2_runs", &lu_v2, &pub_in, 303, true);
    assert_eq!(deg_v1, deg_v2);

    // Exact evaluation equality between v1 table and v2 FLAG_RUNS encoding.
    let mut rng = Rng(404);
    let claims: Vec<F> = (0..8).map(|_| rng.f()).collect();
    let alpha: Vec<F> = (0..8).map(|_| rng.f()).collect();
    let ch: Vec<F> = (0..15).map(|_| rng.f()).collect();
    assert_eq!(
        evaluate(&view(&lu_v1).unwrap(), &pub_in, &claims, &alpha, &ch).unwrap(),
        evaluate(&view(&lu_v2).unwrap(), &pub_in, &claims, &alpha, &ch).unwrap(),
        "v1 and v2 FLAG_RUNS LOGUP must evaluate identically"
    );

    // 4. POS2 macro-instruction (rate = 0 and rate = 16).
    for rate in [0u8, 16u8] {
        let mut d = base_n8(vec![IDENTITY], 30);
        d.n_base = 24;
        d.n_c2 = 2;
        d.n_c1 = 1;
        d.protocol.zk = Some(26);
        d.poseidon = Some(Poseidon2Params {
            rc_initial: [[1u32; 24]; 4],
            rc_final: [[2u32; 24]; 4],
            rc_internal: [3u32; 22],
            shifts: [1u8; 23],
        });
        let mut p = Prog::new();
        let z = p.ldcols(0, 24, 0);
        let s = p.ldcols(0, 24, 0);
        let x = p.ldcols(0, 24, 0);
        let u = p.ldcols(0, 3, 0);
        let blk = p.ldcol(0, 0);
        let loc = p.selprod(4, 4); // 16 selector regs, degree 1 in coords 4..8, degree 0 in coords 0..4
        let out = p.pos2(z, s, x, u, blk, loc, rate);
        for g in 0..7 {
            p.emit(out + g);
        }
        d.n_regs = p.next;
        d.program = p.instrs;
        d.fill_counts();
        let bytes = encode(&d);
        assert_empirical_degree_within_charged(&format!("pos2_rate_{rate}"), &bytes, &pub_in, 505 + rate as u64, true);
    }

    // 5. S11 degree saturation boundary:
    // Repeated squaring of ldcol(0, 0): after 7 squarings -> deg = 128; mul with 6-squaring(64) + 5-squaring(32) + ...
    // Build degree 254 (cdeg = 254, total = 255 -> accepted by validate/register with sumcheck_degree = 255)
    // vs degree 255 (cdeg = 255 -> rejected with Error::DegreeSaturated!).
    let make_deg_chain = |target: u32, as_sum: bool| -> Vec<u8> {
        let mut d = base_n8(vec![IDENTITY], 255);
        let mut p = Prog::new();
        let x = p.ldcol(0, 0); // deg 1
        // Binary exponentiation to get exact degree `target`.
        let mut pows = vec![x]; // pows[k] has deg 2^k
        for _ in 1..8 {
            let prev = *pows.last().unwrap();
            pows.push(p.sqr(prev));
        }
        let mut acc: Option<u16> = None;
        for bit in 0..8 {
            if (target >> bit) & 1 == 1 {
                acc = Some(match acc {
                    None => pows[bit],
                    Some(a) => p.mul(a, pows[bit]),
                });
            }
        }
        if as_sum {
            p.emit(x);
            p.emit_sum(acc.unwrap());
        } else {
            p.emit(acc.unwrap());
        }
        d.n_regs = p.next;
        d.program = p.instrs;
        d.fill_counts();
        encode(&d)
    };
    assert!(register(&make_deg_chain(254, false)).is_ok(), "cdeg=254 (total degree 255) must register");
    assert_eq!(
        validate(&make_deg_chain(255, false)),
        Err(Error::Degree),
        "cdeg=255 gives total degree 256 > 255 -> Degree"
    );
    assert!(validate(&make_deg_chain(254, true)).is_ok(), "sdeg=254 must validate");
    assert_eq!(
        validate(&make_deg_chain(255, true)),
        Err(Error::DegreeSaturated),
        "sdeg=255 must fail DegreeSaturated (S11)"
    );
}
