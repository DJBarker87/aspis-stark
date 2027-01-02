//! Version-2 compiler features: `LANES` linear combinations, run-encoded copy
//! schedules (`FLAG_RUNS`), and prefix masking (`Circuit::masked(true)` / `FLAG_PREFIX`).

use solmath_stark_air::builder::{self, Instr};
use solmath_stark_air::format::{FLAG_ACTIVE_RUNS, FLAG_INTERVAL, FLAG_LANES, FLAG_PREFIX, FLAG_RUNS};
use solmath_stark_circuit::demos::*;
use solmath_stark_circuit::*;

fn v1_verify_ceiling(k: &Compiled) -> (u64, u64) {
    // Convert any LANES back to LINC and disable RUNS to measure the v1 baseline ceiling
    // under the exact same calibrated CU coefficients.
    let mut d = k.desc.clone();
    d.version = 1;
    d.masked = false;
    d.runs = false;
    for ins in &mut d.program {
        if let Instr::Lanes { d: dst, t } = ins {
            *ins = Instr::Linc {
                d: *dst,
                t: t.iter().map(|q| (q.r, q.sr)).collect(),
            };
        }
    }
    let bytes = builder::encode(&d);
    let info = solmath_stark_air::validate(&bytes).expect("v1 baseline validates");
    let air = solmath_stark_air::view(&bytes).unwrap();
    let cfg = solmath_stark_air::stark_config(&air, solmath_stark::AirBinding::Hash([0; 32]));
    let vc = solmath_stark_air::ceiling::air_verify_ceiling(&air, &cfg, info.cu_ceiling);
    (info.cu_ceiling, vc)
}

#[test]
fn demo_before_after_v2_ceilings() {
    let cases: Vec<(&str, Circuit)> = vec![
        ("fibonacci(256)", fibonacci(256).0),
        ("fibonacci_copy(256)", fibonacci_copy(256).0),
        ("range_check(256)", range_check(256, 99).0),
        ("cubic(1024)", cubic(1024).0),
        ("poseidon_chain(256)", poseidon_chain(256).0),
        ("merkle_path(256)", merkle_path(256, 0x5eed).0),
    ];
    for (name, c) in cases {
        let k = c.compile().unwrap_or_else(|e| panic!("{name}: {e}"));
        let air = solmath_stark_air::view(&k.description).unwrap();
        let (v1_interp, v1_verify) = v1_verify_ceiling(&k);
        let v2_interp = k.report.interpreter_ceiling_cu;
        let v2_verify = k.report.verify_ceiling_cu;
        println!(
            "{name}: v={} flags=0x{:x} | interp: v1={v1_interp} -> v2={v2_interp} ({:+}) | verify: v1={v1_verify} -> v2={v2_verify} ({:+})",
            air.version,
            air.flags,
            v2_interp as i64 - v1_interp as i64,
            v2_verify as i64 - v1_verify as i64
        );
        assert!(v2_verify <= v1_verify, "{name}: v2 ceiling {v2_verify} > v1 {v1_verify}");
        if name == "range_check(256)" {
            assert_eq!(air.version, 2);
            assert_ne!(air.flags & FLAG_LANES as u32, 0);
            assert!(v2_interp < v1_interp, "range_check should lower interpreter ceiling with LANES");
        }
    }
}

#[test]
fn runs_selected_when_cheaper_for_multi_window_copies() {
    // A circuit with 24 columns linked across many rows produces a multi-window LogUp table
    // where v2 run encoding (FLAG_RUNS) lowers the ceiling over v1.
    let mut c = Circuit::new(rows(256));
    let cols: [Column; 24] = c.columns("v");
    let out = c.public_input("out");
    c.on_last_row(cols[0].eq(out));
    for r in 0..24 {
        let col = cols[r];
        c.copy(col.at(r), col.at(r + 32));
    }
    let k = c.compile().expect("multi-window copy circuit compiles");
    let air = solmath_stark_air::view(&k.description).unwrap();
    let (v1_interp, v1_verify) = v1_verify_ceiling(&k);
    println!(
        "multi-window-copy: v={} flags=0x{:x} | interp: v1={v1_interp} -> v2={} | verify: v1={v1_verify} -> v2={}",
        air.version, air.flags, k.report.interpreter_ceiling_cu, k.report.verify_ceiling_cu
    );
    assert_eq!(air.version, 2);
    assert_ne!(air.flags & FLAG_RUNS as u32, 0);
    assert!(k.report.verify_ceiling_cu < v1_verify);
}

fn run_masked_e2e(name: &str, mut c: Circuit, inp: Inputs, tamper_col: &str, tamper_row: usize) {
    c.masked(true);
    let k = c.compile().unwrap_or_else(|e| panic!("{name}: {e}"));
    let air = solmath_stark_air::view(&k.description).unwrap();
    assert_eq!(air.version, 2, "{name}: must be v2");
    assert_ne!(air.flags & FLAG_PREFIX as u32, 0, "{name}: must set FLAG_PREFIX");
    assert!(air.masked);
    assert_eq!(k.report.rows, 1usize << k.desc.log_rows);
    solmath_stark_air::register(&k.description).unwrap_or_else(|e| panic!("{name} register: {e:?}"));
    let tr = c.witness(&inp).unwrap_or_else(|e| panic!("{name} witness: {e}"));
    let rep = c.check(&tr);
    assert!(rep.ok(), "{name} check: {rep}");
    let p = k.prove_with_seed(&c, &tr, [7; 32]).unwrap_or_else(|e| panic!("{name} prove: {e}"));
    assert_eq!(p.bytes.len(), k.report.proof_bytes);
    assert!(k.verify(&p.publics, &p.bytes), "{name}: honest masked proof rejected");
    // Tampered public input rejected.
    let mut bad_pub = p.publics.clone();
    let last = bad_pub.len() - 1;
    bad_pub[last] = (bad_pub[last] + 1) % P;
    assert!(!k.verify(&bad_pub, &p.bytes), "{name}: wrong public accepted");
    // Tampered proof byte rejected.
    let mut bad_proof = p.bytes.clone();
    let mid = bad_proof.len() / 2;
    bad_proof[mid] ^= 1;
    assert!(!k.verify(&p.publics, &bad_proof), "{name}: tampered proof accepted");
    // Broken trace refused by checker.
    let col = c.column_by_name(tamper_col).unwrap();
    let mut t2 = tr.clone();
    t2.set(col, tamper_row, t2.get(col, tamper_row).unwrap() + 1);
    assert!(matches!(k.prove(&c, &t2), Err(ProveError::Check(_))), "{name}: broken trace not refused");
    println!(
        "masked {name}: active={} total={} cols={} deg={} verify_ceil={} proof={}B ({:.2}s)",
        c.rows().count(),
        k.report.rows,
        k.report.columns,
        k.report.sumcheck_degree,
        k.report.verify_ceiling_cu,
        p.bytes.len(),
        p.seconds
    );
}

#[test]
fn masked_active_rows_exact_double() {
    // 512 active rows (active_rows(512) -> log 9) doubles cleanly to 1024 total rows (log 10).
    let mut c = Circuit::new(active_rows(512));
    let (a, b) = (c.column("a"), c.column("b"));
    let [p0, p1, out] = c.public_inputs();
    c.on_first_row(a.eq(p0));
    c.on_first_row(b.eq(p1));
    c.on_transition(a.next().eq(b));
    c.on_transition(b.next().eq(a + b));
    c.on_last_row(b.eq(out));
    c.masked(true);
    assert_eq!(c.rows().count(), 512);
    assert_eq!(c.trace_rows().count(), 1024);
    run_masked_e2e("fib-active-512", c, Inputs::new().set("pub0", 2).set("pub1", 3), "b", 17);
}

#[test]
fn masked_demos_end_to_end() {
    let (c, inp) = fibonacci(256);
    run_masked_e2e("fibonacci(256)", c, inp, "b", 17);

    let (c, inp) = fibonacci_copy(256);
    run_masked_e2e("fibonacci_copy(256)", c, inp, "b", 17);

    let (c, inp) = range_check(256, 99);
    run_masked_e2e("range_check(256)", c, inp, "bit[3]", 40);

    let (c, inp) = cubic(256);
    run_masked_e2e("cubic(256)", c, inp, "z", 50);

    let (c, inp) = poseidon_chain(256);
    run_masked_e2e("poseidon_chain(256)", c, inp, "hash.state[5]", 37);
}

#[test]
fn exact_lengths_and_minimum_trace() {
    for len in [149, 513, 900] {
        let (c, input) = solmath_stark_circuit::demos::masked_fibonacci(len);
        let k = c.compile().unwrap();
        assert_eq!(k.report.rows, if len == 149 { 256 } else { 1024 });
        let a = k.desc.active[0].1 as usize;
        assert!(a >= len);
        assert_eq!(k.report.rows - a - 1, 5 * (3 + k.config.ood_points as usize) + 4 * k.config.queries as usize);
        let tr = c.witness(&input).unwrap();
        let proof = k.prove_with_seed(&c, &tr, [len as u8; 32]).unwrap();
        assert!(k.verify(&proof.publics, &proof.bytes));
    }
}

#[test]
fn derive_runs_and_protect_internal_successor() {
    let mut c = Circuit::new(rows(256));
    c.masked(true);
    let x = c.column("x");
    c.on_row(2, x.next().eq(7u32));
    c.on_row(200, x.eq(7u32));
    c.copy(x.at(3), x.at(200));
    c.assign(x, |_| 7);
    assert_eq!(c.required_runs(), vec![(2, 4), (200, 201)]);
    assert!(c.compile_active_runs(&[(2,3), (200,201)]).is_err());
    c.on_row(201, x.next().eq(7u32));
    let runs = c.required_runs();
    assert_eq!(runs, vec![(2,4), (200,202)]);
    let k = c.compile_active_runs(&runs).unwrap();
    assert_eq!(k.report.rows, 256);
    let trace = c.witness(&Inputs::new()).unwrap();
    let proof = k.prove_with_seed(&c, &trace, [54;32]).unwrap();
    assert!(k.verify(&proof.publics, &proof.bytes));
}

#[test]
fn avoid_fixed_mask_and_empty_residue() {
    let mut c = Circuit::new(active_rows(129));
    c.masked(true);
    let x = c.column("x");
    c.when(c.periodic(8, 255), x.eq(1u32));
    c.on_row(128, x.next().eq(0u32));
    assert_eq!(c.required_runs(), vec![(128, 129)]);
    // At 256 rows the first layout leaves only the first half free (the
    // SPARSE-MASKING.md counterexample [128, 255) at N=256).
    // The compiler skips N=256 and promotes to 1,024 rows even when the
    // exact failing parameters (b=15, q=18, k=2) are passed explicitly.
    let k = c.compile_active_runs(&[(128, 255)]).unwrap();
    assert_eq!(k.report.rows, 1024);
    let forced = Params { log_blowup: Some(15), queries: Some(18), ood_points: Some(2), max_log_domain: Some(25) };
    let k2 = c.compile_active_runs_with(&[(128, 255)], forced).unwrap();
    assert!(k2.report.rows >= 1024, "compiler must never emit the N=256 [128,255) always-aborting layout");
    // Restricting activity to the required [128, 129) makes mask weights available at N=256.
    let k = c.compile_active_runs(&[(128, 129)]).unwrap();
    assert_eq!(k.report.rows, 256);
}

#[test]
fn explicit_prefix_layout_stays_available() {
    // 1. Default masked(true) emits FLAG_PREFIX | FLAG_INTERVAL with largest A in smallest N.
    let (c, inp) = masked_fibonacci(129);
    let ki = c.compile().unwrap();
    let ai = solmath_stark_air::view(&ki.description).unwrap();
    assert_eq!(ki.report.rows, 256);
    assert_ne!(ai.flags & FLAG_PREFIX as u32, 0);
    assert_ne!(ai.flags & FLAG_INTERVAL as u32, 0);
    assert_eq!(ai.flags & FLAG_ACTIVE_RUNS as u32, 0);
    assert_eq!(ai.active_rows(), 163);

    // 2. Explicit compile_prefix() emits legacy FLAG_PREFIX only (A = N/2, no FLAG_INTERVAL).
    let kp = c.compile_prefix().unwrap();
    let ap = solmath_stark_air::view(&kp.description).unwrap();
    assert_eq!(kp.report.rows, 1024, "129 logical rows need N=1024 under A=N/2 prefix");
    assert_ne!(ap.flags & FLAG_PREFIX as u32, 0);
    assert_eq!(ap.flags & (FLAG_INTERVAL | FLAG_ACTIVE_RUNS) as u32, 0);
    assert!(kp.desc.active.is_empty());
    assert_eq!(ap.active_rows(), 512);
    let tr = c.witness(&inp).unwrap();
    let pp = kp.prove_with_seed(&c, &tr, [9; 32]).unwrap();
    assert!(kp.verify(&pp.publics, &pp.bytes));

    // 3. masked_prefix(true) setter reproduces legacy prefix at exact half (512 in 1024) without extra active_hi.
    let (mut c512, inp512) = masked_fibonacci(512);
    c512.masked_prefix(true);
    assert_eq!(c512.mask_layout(), MaskLayout::Prefix);
    let kp512 = c512.compile().unwrap();
    let ap512 = solmath_stark_air::view(&kp512.description).unwrap();
    assert_eq!(kp512.report.rows, 1024);
    assert_eq!(ap512.flags & (FLAG_INTERVAL | FLAG_ACTIVE_RUNS) as u32, 0);
    assert_eq!(ap512.active_rows(), 512);
    let tr512 = c512.witness(&inp512).unwrap();
    let pp512 = kp512.prove_with_seed(&c512, &tr512, [11; 32]).unwrap();
    assert!(kp512.verify(&pp512.publics, &pp512.bytes));
}
