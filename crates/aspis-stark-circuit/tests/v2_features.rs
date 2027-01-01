//! Version-2 compiler features: `LANES` linear combinations, run-encoded copy
//! schedules (`FLAG_RUNS`), and prefix masking (`Circuit::masked(true)` / `FLAG_PREFIX`).

use aspis_stark_air::builder::{self, Instr};
use aspis_stark_air::format::{FLAG_LANES, FLAG_PREFIX, FLAG_RUNS};
use aspis_stark_circuit::demos::*;
use aspis_stark_circuit::*;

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
    let info = aspis_stark_air::validate(&bytes).expect("v1 baseline validates");
    let air = aspis_stark_air::view(&bytes).unwrap();
    let cfg = aspis_stark_air::stark_config(&air, aspis_stark::AirBinding::Hash([0; 32]));
    let vc = aspis_stark_air::ceiling::air_verify_ceiling(&air, &cfg, info.cu_ceiling);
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
        let air = aspis_stark_air::view(&k.description).unwrap();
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
    let air = aspis_stark_air::view(&k.description).unwrap();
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
    let air = aspis_stark_air::view(&k.description).unwrap();
    assert_eq!(air.version, 2, "{name}: must be v2");
    assert_ne!(air.flags & FLAG_PREFIX as u32, 0, "{name}: must set FLAG_PREFIX");
    assert!(air.masked);
    assert_eq!(k.report.rows, 1usize << k.desc.log_rows);
    aspis_stark_air::register(&k.description).unwrap_or_else(|e| panic!("{name} register: {e:?}"));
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
