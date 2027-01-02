//! Correctness gate: for random circuits built through the API and for the
//! demonstration circuits, the native checker's verdict on every row equals
//! the verdict of the compiled bytecode run by the AIR crate's interpreter at
//! the row's Boolean point (every constraint lane zero), on satisfying and
//! non-satisfying traces. Copy links are compared on the whole trace: the
//! checker's verdict against the interpreter's sum terms with the prover's
//! helper columns. Every compiled description also passes a transcription of
//! the registration rules S8 to S11 (`s8_s11` below).
//!
//! Run with both overflow settings:
//! `cargo test --release --test differential` (the crate's release profile
//! has overflow checks on) and
//! `CARGO_PROFILE_RELEASE_OVERFLOW_CHECKS=false cargo test --release --test differential`.

use solmath_stark_air::builder::{Desc, Instr};
use solmath_stark_air::field::{Quintic, F};
use solmath_stark_circuit::demos;
use solmath_stark_circuit::*;

struct Rng(u64);
impl Rng {
    fn u(&mut self) -> u64 {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        self.0
    }
    fn below(&mut self, n: u64) -> u64 {
        self.u() % n
    }
    fn f(&mut self) -> F {
        Quintic([0; 5].map(|_: u32| (self.u() % P as u64) as u32))
    }
}

fn lift(v: u32) -> F {
    Quintic([v, 0, 0, 0, 0])
}

/// A random expression over the circuit's columns and public inputs.
fn rand_expr(r: &mut Rng, cols: &[Column], pubs: &[PublicInput], pool: &mut Vec<Expr>, depth: u32) -> Expr {
    if depth == 0 || r.below(4) == 0 {
        return match r.below(10) {
            0..=3 => cols[r.below(cols.len() as u64) as usize].cur(),
            4..=5 => cols[r.below(cols.len() as u64) as usize].next(),
            6 if !pubs.is_empty() => pubs[r.below(pubs.len() as u64) as usize].expr(),
            7 if !pool.is_empty() => pool[r.below(pool.len() as u64) as usize].clone(),
            8 => Expr::constant([0, 1, 2, 3, P - 1, 12345][r.below(6) as usize]),
            _ => Expr::constant(r.below(P as u64) as u32),
        };
    }
    let a = rand_expr(r, cols, pubs, pool, depth - 1);
    let b = rand_expr(r, cols, pubs, pool, depth - 1);
    let e = match r.below(7) {
        0 | 1 => a + b,
        2 | 3 => a - b,
        4 | 5 => a * b,
        _ => -a,
    };
    if r.below(3) == 0 {
        pool.push(e.clone());
    }
    e
}

/// A random circuit of `2^10` rows and a trace over a small alphabet, so that
/// many rows satisfy many constraints by chance; about a third of the
/// constraints are algebraic identities, which every row satisfies.
fn rand_circuit(seed: u64) -> (Circuit, Trace, bool) {
    let mut r = Rng(seed.wrapping_mul(0x9e37_79b9_7f4a_7c15) | 1);
    let mut c = Circuit::new(rows(1024));
    let w = 1 + r.below(10) as usize;
    let cols: Vec<Column> = (0..w).map(|i| c.column(&format!("c{i}"))).collect();
    let np = r.below(4) as usize;
    let pubs: Vec<PublicInput> = (0..np).map(|i| c.public_input(&format!("p{i}"))).collect();
    let mut pool = Vec::new();
    let k = 1 + r.below(10);
    for _ in 0..k {
        let a = rand_expr(&mut r, &cols, &pubs, &mut pool, 3);
        let eq = if r.below(3) == 0 {
            // An identity: a * (b + 1) = a * b + a.
            let b = rand_expr(&mut r, &cols, &pubs, &mut pool, 2);
            (a.clone() * (b.clone() + 1u32)).eq(a.clone() * b + a)
        } else {
            let b = rand_expr(&mut r, &cols, &pubs, &mut pool, 2);
            a.eq(b)
        };
        match r.below(8) {
            0 => {
                c.on_every_row(eq);
            }
            1 => {
                c.on_first_row(eq);
            }
            2 => {
                c.on_last_row(eq);
            }
            3 => {
                c.on_transition(eq);
            }
            4 => {
                let row = r.below(1024) as usize;
                c.on_row(row, eq);
            }
            5 => {
                let s = c.periodic(1 + r.below(10) as u8, 0);
                c.when(s, eq);
            }
            6 => {
                let s = c.periodic(2, r.below(4) as usize) * cols[0];
                c.when(s, eq);
            }
            _ => {
                let s = c.first_row() + c.last_row();
                c.when(s, eq);
            }
        }
    }
    let copies = r.below(4) == 0;
    if copies {
        for _ in 0..1 + r.below(6) {
            let a = cols[r.below(w as u64) as usize].at(r.below(1024) as usize);
            let b = cols[r.below(w as u64) as usize].at(r.below(1024) as usize);
            c.copy(a, b);
        }
    }
    let mut t = Trace::empty(&c);
    let alpha = 1 + r.below(3) as u32;
    for &col in &cols {
        for row in 0..1024 {
            t.set(col, row, r.below(alpha as u64 + 1) as u32);
        }
    }
    for &p in &pubs {
        t.set_public(p, r.below(alpha as u64 + 1) as u32);
    }
    if copies && r.below(2) == 0 {
        // Make every link hold.
        for l in c.copies().to_vec() {
            let v = t.get(l.from.col, l.from.row).unwrap();
            t.set(l.to.col, l.to.row, v);
        }
    }
    (c, t, copies)
}

/// Per row: do all constraint lanes of the compiled description vanish?
fn interpreter_rows(k: &Compiled, t: &Trace, helpers: Option<&[Vec<F>]>, ch: &[F]) -> (Vec<bool>, F) {
    let desc: &Desc = &k.desc;
    let air = solmath_stark_air::view(&k.description).unwrap();
    let n = desc.log_rows as usize;
    let rows = 1usize << n;
    let cols_t = t.columns().unwrap();
    let mut cols: Vec<Vec<F>> = cols_t.iter().map(|c| c.iter().map(|&v| lift(v)).collect()).collect();
    for j in 0..desc.n_c2 as usize {
        cols.push(match helpers {
            Some(h) => h[j].clone(),
            None => vec![F::ZERO; rows],
        });
    }
    cols.push(vec![F::ZERO; rows]); // mask column: read by no constraint
    let pubs: Vec<u8> = t.public_values().unwrap().iter().flat_map(|v| v.to_le_bytes()).collect();
    let mut ok = Vec::with_capacity(rows);
    let mut sums = F::ZERO;
    for row in 0..rows {
        let claims = solmath_stark_prover::air::row_claims(desc, &cols, row);
        let pt = solmath_stark_prover::air::bits_point(row, n);
        let out = solmath_stark_air::run(&air, &pubs, &claims, &pt, ch).unwrap();
        // Copy-check lanes (the last two with a table) are compared globally.
        let m = out.constraints.len() - if desc.tables.is_empty() { 0 } else { 2 };
        ok.push(out.constraints[..m].iter().all(|c| *c == F::ZERO));
        for s in &out.sums {
            sums = sums.add(*s);
        }
        if !desc.tables.is_empty() {
            assert!(out.constraints[m..].iter().all(|c| *c == F::ZERO), "copy lane nonzero with solved helpers at row {row}");
        }
    }
    (ok, sums)
}

/// Transcription of the registration rules S8 to S11
/// (`proofs/v2/starkgen/BYTECODE.md` section 2).
fn s8_s11(desc: &Desc, degree: u32) -> Result<(), String> {
    let n = desc.log_rows;
    let nr = desc.n_regs as usize;
    // Taint: depends on a challenge row >= 4.
    let mut taint = vec![false; nr];
    // Last writer of each register: (instruction index, output offset).
    let mut writer: Vec<Option<(usize, u16)>> = vec![None; nr];
    let mut emits: Vec<(usize, u16)> = Vec::new();
    let mut logup: Option<usize> = None;
    let mut ch_reg = vec![None::<u16>; nr];
    let mut sums: Vec<usize> = Vec::new();
    for (idx, ins) in desc.program.iter().enumerate() {
        let mut ins2 = ins.clone();
        let mut outs = Vec::new();
        let mut inps = Vec::new();
        solmath_stark_circuit::codegen::visit(&mut ins2, &mut |r, o, len| if o { outs.push((*r, len)) } else { inps.push((*r, len)) });
        let t_in = match ins {
            Instr::LogUp { .. } => false,
            _ => inps.iter().any(|&(r, len)| (r..r + len).any(|x| taint[x as usize])),
        };
        let t_new = match ins {
            Instr::LdCh { i, .. } => *i >= 4,
            Instr::LdChs { i, m, .. } => i + m > 4,
            _ => false,
        };
        // Challenges 0..3 may be read only as LOGUP lambda/chi operands.
        match ins {
            Instr::LogUp { .. } => {}
            _ => {
                for &(r, len) in &inps {
                    for x in r..r + len {
                        if let Some(ci) = ch_reg[x as usize] {
                            if ci < 4 {
                                return Err(format!("S8: copy challenge {ci} read outside LOGUP at {idx}"));
                            }
                        }
                    }
                }
            }
        }
        for &(r, len) in &outs {
            for o in 0..len {
                let x = (r + o) as usize;
                taint[x] = t_in || t_new;
                writer[x] = Some((idx, o));
                ch_reg[x] = match ins {
                    Instr::LdCh { i, .. } => Some(*i),
                    Instr::LdChs { i, .. } => Some(i + o),
                    _ => None,
                };
            }
        }
        match ins {
            Instr::Emit { a } => {
                if taint[*a as usize] {
                    return Err(format!("S8: emitted register {a} depends on a challenge row >= 4"));
                }
                emits.push((idx, *a));
            }
            Instr::EmitSum { .. } => sums.push(idx),
            Instr::LogUp { hi, lo, act, .. } => {
                logup = Some(idx);
                let t = &desc.tables[0];
                let nl = t.nl;
                for (blk, first, len) in [(*hi, 0u8, n - nl), (*lo, n - nl, nl)] {
                    for o in 0..(1u16 << len) {
                        match writer[(blk + o) as usize] {
                            Some((w, off)) if off == o && matches!(desc.program[w], Instr::SelProd { first: f, len: l, .. } if f == first && l == len) => {}
                            _ => return Err(format!("S10: selector register {} not from the matching SELPROD", blk + o)),
                        }
                    }
                }
                if *act != 1 {
                    return Err("S10: act is not register 1".into());
                }
            }
            _ => {}
        }
    }
    match logup {
        None => {
            if !sums.is_empty() {
                return Err("S9: EMITSUM without a table".into());
            }
        }
        Some(li) => {
            let l = emits.len();
            let outs = match &desc.program[li] {
                Instr::LogUp { d, .. } => *d,
                _ => unreachable!(),
            };
            if l < 2 || emits[l - 2].1 != outs || emits[l - 1].1 != outs + 1 || emits[l - 1].0 < li {
                return Err("S8: the LOGUP outputs are not the last two EMITs".into());
            }
            // S9: the payment AIR's tail.
            let (h1, h2, act) = match &desc.program[li] {
                Instr::LogUp { lch, act, .. } => (lch[0].2, lch[1].2, *act),
                _ => unreachable!(),
            };
            if sums.len() != 1 {
                return Err("S9: not exactly one EMITSUM".into());
            }
            let tail = &desc.program[sums[0] - 6..=sums[0]];
            let ok = match tail {
                [Instr::LdCh { d: mu, i }, Instr::Sqr { d: mu2, a: m1 }, Instr::Sub { d: na, a: one, b: a1 }, Instr::Fma { d: co, a: m2, b: n2, c: m3 }, Instr::Fma { d: hc, a: m4, b: hh2, c: hh1 }, Instr::Mul { d: s, a: co2, b: hc2 }, Instr::EmitSum { a: s2 }] => {
                    *i == n as u16 + 5 && m1 == mu && *one == 1 && *a1 == act && m2 == mu2 && n2 == na && m3 == mu && m4 == mu2 && *hh2 == h2 && *hh1 == h1 && co2 == co && hc2 == hc && s2 == s
                }
                _ => false,
            };
            if !ok {
                return Err("S9: the sum term is not the payment AIR's tail".into());
            }
        }
    }
    if degree >= 255 {
        return Err("S11: degree bound reaches 255".into());
    }
    Ok(())
}

struct Counts {
    circuits: usize,
    rows: usize,
    sat_rows: usize,
    unsat_rows: usize,
    copy_traces: usize,
    copy_ok: usize,
}

fn compare(c: &Circuit, k: &Compiled, t: &Trace, copies: bool, r: &mut Rng, cnt: &mut Counts) {
    s8_s11(&k.desc, k.config.sumcheck_degree as u32).unwrap();
    let n = k.desc.log_rows as usize;
    let ch: Vec<F> = (0..n + 7).map(|_| r.f()).collect();
    let rep_rows = verdict_rows(c, t);
    let helpers = if copies {
        let cols: Vec<Vec<F>> = t.columns().unwrap().iter().map(|c| c.iter().map(|&v| lift(v)).collect()).collect();
        let air = solmath_stark_air::view(&k.description).unwrap();
        let pubs: Vec<u8> = t.public_values().unwrap().iter().flat_map(|v| v.to_le_bytes()).collect();
        let mask = vec![vec![F::ZERO; 1 << n]];
        Some(solmath_stark_prover::air::build_helpers(&k.desc, air, &pubs, &cols, &mask, k.desc.n_c2 as usize, &ch))
    } else {
        None
    };
    let (ok, sums) = interpreter_rows(k, t, helpers.as_deref(), &ch);
    for (row, (&a, &b)) in rep_rows.iter().zip(ok.iter()).enumerate() {
        assert_eq!(a, b, "row {row}: checker says {a}, interpreter says {b}");
        cnt.rows += 1;
        if a {
            cnt.sat_rows += 1
        } else {
            cnt.unsat_rows += 1
        }
    }
    if copies {
        let scalar_ok = c.copies().iter().all(|l| t.get(l.from.col, l.from.row) == t.get(l.to.col, l.to.row));
        let tuple_ok = c.copy_tuples().iter().all(|l| {
            if let Some((p, pol)) = l.gate {
                let pv = t.public_values().unwrap()[p.index()];
                if (pv == 1) != pol {
                    return true;
                }
            }
            l.from_cols
                .iter()
                .zip(l.to_cols.iter())
                .all(|(&fc, &tc)| t.get(fc, l.from_row) == t.get(tc, l.to_row))
        });
        let checker_ok = scalar_ok && tuple_ok;
        assert_eq!(checker_ok, sums == F::ZERO, "copy verdict differs");
        cnt.copy_traces += 1;
        cnt.copy_ok += checker_ok as usize;
    }
    cnt.circuits += 1;
}

/// The checker's per-row verdict (constraints and Poseidon2 blocks; copy
/// links are whole-trace).
fn verdict_rows(c: &Circuit, t: &Trace) -> Vec<bool> {
    let rep = c.check_rows(t);
    rep.iter().map(|f| *f).collect()
}

#[test]
fn random_circuits_agree_with_interpreter() {
    let mut cnt = Counts { circuits: 0, rows: 0, sat_rows: 0, unsat_rows: 0, copy_traces: 0, copy_ok: 0 };
    let mut r = Rng(0xd1ff);
    let mut refused = 0;
    for seed in 0..240u64 {
        let (c, t, copies) = rand_circuit(seed);
        let k = match c.compile() {
            Ok(k) => k,
            Err(e) => {
                println!("seed {seed}: refused: {e}");
                refused += 1;
                continue;
            }
        };
        compare(&c, &k, &t, copies, &mut r, &mut cnt);
    }
    println!(
        "random circuits: {} compiled ({} refused), {} rows compared ({} satisfying, {} not), {} traces with copy links ({} consistent)",
        cnt.circuits, refused, cnt.rows, cnt.sat_rows, cnt.unsat_rows, cnt.copy_traces, cnt.copy_ok
    );
    assert!(cnt.circuits >= 200);
    assert!(cnt.sat_rows > 10_000 && cnt.unsat_rows > 10_000);
}

#[test]
fn demo_circuits_agree_with_interpreter() {
    let mut cnt = Counts { circuits: 0, rows: 0, sat_rows: 0, unsat_rows: 0, copy_traces: 0, copy_ok: 0 };
    let mut r = Rng(0xde30);
    let list: Vec<(Circuit, Inputs)> = vec![
        demos::fibonacci(1024),
        demos::fibonacci_copy(1024),
        demos::range_check(1024, 5),
        demos::cubic(1024),
        demos::poseidon_chain(1024),
        demos::merkle_path(1024, 77),
    ];
    for (c, inp) in list {
        let k = c.compile().unwrap();
        let t = c.witness(&inp).unwrap();
        let copies = !c.copies().is_empty();
        compare(&c, &k, &t, copies, &mut r, &mut cnt);
        // Broken traces: change random cells.
        for _ in 0..3 {
            let mut t2 = t.clone();
            for _ in 0..1 + r.below(5) {
                let col = &c.column_names()[r.below(c.column_names().len() as u64) as usize];
                let col = c.column_by_name(col).unwrap();
                let row = r.below(1024) as usize;
                t2.set(col, row, r.below(P as u64) as u32);
            }
            compare(&c, &k, &t2, copies, &mut r, &mut cnt);
        }
    }
    println!(
        "demo circuits: {} traces, {} rows compared ({} satisfying, {} not), {} traces with copy links ({} consistent)",
        cnt.circuits, cnt.rows, cnt.sat_rows, cnt.unsat_rows, cnt.copy_traces, cnt.copy_ok
    );
    assert!(cnt.unsat_rows > 0);
}

#[test]
fn copy_tuple_and_when_agree_with_interpreter() {
    let mut cnt = Counts { circuits: 0, rows: 0, sat_rows: 0, unsat_rows: 0, copy_traces: 0, copy_ok: 0 };
    let mut r = Rng(0xc097_7091);
    for seed in 0..24u64 {
        let mut c = Circuit::new(rows(256));
        let cols: Vec<Column> = (0..12).map(|i| c.column(&format!("c{i}"))).collect();
        let g0 = c.public_input("g0");
        let g1 = c.public_input("g1");
        c.on_every_row(cols[0].eq(cols[0]));
        // Contiguous slice, sub-slice (triggers Window::Concat on 0..8 = 0..4 + 4..8), and non-contiguous slice.
        c.copy_tuple(1, &cols[0..4], 5, &cols[0..4]);
        c.copy_tuple(2, &cols[4..8], 6, &cols[4..8]);
        c.copy_tuple(3, &cols[0..8], 7, &cols[0..8]);
        c.copy_tuple(4, &[cols[9], cols[2], cols[11]], 8, &[cols[9], cols[2], cols[11]]);
        c.copy_tuple_when(g0, true, 10, &cols[0..6], 20, &cols[6..12]);
        c.copy_tuple_when(g1, false, 11, &cols[2..5], 21, &cols[2..5]);

        let k = c.compile().expect("compile copy_tuple circuit");
        let mut t = Trace::empty(&c);
        for &col in &cols {
            for row in 0..256 {
                t.set(col, row, r.below(50) as u32);
            }
        }
        let b0 = (seed & 1) as u32;
        let b1 = ((seed >> 1) & 1) as u32;
        t.set_public(g0, b0);
        t.set_public(g1, b1);

        // Satisfy all active links on even seeds; break one active link on odd seeds.
        if seed % 2 == 0 {
            for l in c.copy_tuples().to_vec() {
                let active = l.gate.map_or(true, |(p, pol)| (t.public_values().unwrap()[p.index()] == 1) == pol);
                if active {
                    for (&fc, &tc) in l.from_cols.iter().zip(l.to_cols.iter()) {
                        let v = t.get(fc, l.from_row).unwrap();
                        t.set(tc, l.to_row, v);
                    }
                }
            }
            assert!(c.check(&t).ok());
        } else {
            for l in c.copy_tuples().to_vec() {
                for (&fc, &tc) in l.from_cols.iter().zip(l.to_cols.iter()) {
                    let v = t.get(fc, l.from_row).unwrap();
                    t.set(tc, l.to_row, v);
                }
            }
            // Corrupt either an unconditional or an active gated link.
            if b0 == 1 && seed % 4 == 1 {
                let cur = t.get(cols[8], 20).unwrap();
                t.set(cols[8], 20, (cur + 1) % P);
            } else {
                let cur = t.get(cols[2], 8).unwrap();
                t.set(cols[2], 8, (cur + 1) % P);
            }
            assert!(!c.check(&t).ok());
        }
        compare(&c, &k, &t, true, &mut r, &mut cnt);
    }
    assert_eq!(cnt.copy_traces, 24);
    assert_eq!(cnt.copy_ok, 12);
}

#[test]
fn bind_blocks_dots_agree_with_interpreter() {
    let mut cnt = Counts { circuits: 0, rows: 0, sat_rows: 0, unsat_rows: 0, copy_traces: 0, copy_ok: 0 };
    let mut r = Rng(0xd075_b10c);
    for seed in 0..24u64 {
        let mut c = Circuit::new(rows(256));
        let cols: [Column; 6] = c.columns("x");
        let g0 = c.public_input("g0");
        let g1 = c.public_input("g1");
        let p_a: [PublicInput; 6] = std::array::from_fn(|j| c.public_input(&format!("pa{j}")));
        let p_b: [PublicInput; 6] = std::array::from_fn(|j| c.public_input(&format!("pb{j}")));
        let const_a: [u32; 6] = [11, 22, 33, 44, 55, 66];
        let const_b: [u32; 6] = [77, 88, 99, 101, 102, 103];

        // 1. Local_sel = 1 with mixed publics, constants, and bit gates.
        c.bind_blocks(
            Expr::one(),
            std::array::from_fn(|j| cols[j].cur()),
            &[
                DotBlockTerm { selector: c.row(1), block: ScalarBlock::Publics(p_a), gate: None },
                DotBlockTerm { selector: c.row(2), block: ScalarBlock::Publics(p_b), gate: Some((g0, true)) },
                DotBlockTerm { selector: c.row(3), block: ScalarBlock::Constants(const_a), gate: Some((g1, false)) },
                DotBlockTerm { selector: c.row(4), block: ScalarBlock::Constants(const_b), gate: Some((g0, false)) },
            ],
        )
        .named("dots_one");

        // 2. Local_sel = periodic(4, 3) with next() columns.
        c.bind_blocks(
            c.periodic(4, 3),
            std::array::from_fn(|j| cols[j].next()),
            &[
                DotBlockTerm { selector: c.row(19), block: ScalarBlock::Constants(const_a), gate: None },
                DotBlockTerm { selector: c.row(35), block: ScalarBlock::Publics(p_a), gate: Some((g1, true)) },
            ],
        )
        .named("dots_periodic");

        let k = c.compile().expect("compile bind_blocks circuit");
        assert!(k.desc.program.iter().any(|i| matches!(i, Instr::Dots { .. })));

        let mut t = Trace::empty(&c);
        for &col in &cols {
            for row in 0..256 {
                t.set(col, row, r.below(5) as u32);
            }
        }
        let b0 = (seed & 1) as u32;
        let b1 = ((seed >> 1) & 1) as u32;
        t.set_public(g0, b0);
        t.set_public(g1, b1);
        let pa_vals: [u32; 6] = std::array::from_fn(|j| 100 + j as u32 + seed as u32);
        let pb_vals: [u32; 6] = std::array::from_fn(|j| 200 + j as u32 + seed as u32);
        for j in 0..6 {
            t.set_public(p_a[j], pa_vals[j]);
            t.set_public(p_b[j], pb_vals[j]);
        }

        if seed % 2 == 0 {
            // Make every active row hold.
            for j in 0..6 {
                t.set(cols[j], 1, pa_vals[j]);
                if b0 == 1 {
                    t.set(cols[j], 2, pb_vals[j]);
                } else {
                    t.set(cols[j], 4, const_b[j]);
                }
                if b1 == 0 {
                    t.set(cols[j], 3, const_a[j]);
                } else {
                    t.set(cols[j], 36, pa_vals[j]);
                }
                t.set(cols[j], 20, const_a[j]);
            }
            assert!(c.check(&t).ok(), "seed {seed}: {}", c.check(&t));
        }
        compare(&c, &k, &t, false, &mut r, &mut cnt);
    }
    assert_eq!(cnt.circuits, 24);
    assert!(cnt.unsat_rows > 0 && cnt.sat_rows > 0);
}

#[test]
fn public_bit_and_sel_agree_with_interpreter() {
    let mut cnt = Counts { circuits: 0, rows: 0, sat_rows: 0, unsat_rows: 0, copy_traces: 0, copy_ok: 0 };
    let mut r = Rng(0x5e1_b175);
    for seed in 0..16u64 {
        let mut c = Circuit::new(rows(256));
        let [a, b, z1, z2, z3, z4, z5] = c.columns("v");
        let p0 = c.public_bit("p0");
        let p1 = c.public_bit("p1");
        // 1. z1 = b + p0 * (a - b)
        c.on_every_row(z1.eq(b.cur() + p0.expr() * (a.cur() - b.cur())));
        // 2. z2 = a - p0 * (a - b)
        c.on_every_row(z2.eq(a.cur() - p0.expr() * (a.cur() - b.cur())));
        // 3. z3 = p1 * a + (1 - p1) * b
        c.on_every_row(z3.eq(p1.expr() * a.cur() + (Expr::one() - p1.expr()) * b.cur()));
        // 4. z4 = p0 * a
        c.on_every_row(z4.eq(p0.expr() * a.cur()));
        // 5. z5 = (1 - p1) * b
        c.on_every_row(z5.eq((Expr::one() - p1.expr()) * b.cur()));

        let k = c.compile().expect("compile public_bit circuit");
        assert_eq!(k.desc.pub_types, vec![1, 1]);
        let sel_count = k.desc.program.iter().filter(|i| matches!(i, Instr::Sel { .. })).count();
        assert!(sel_count >= 5, "expected at least 5 SEL instructions, got {sel_count}");

        let mut t = Trace::empty(&c);
        let b0 = (seed & 1) as u32;
        let b1 = ((seed >> 1) & 1) as u32;
        t.set_public(p0, b0);
        t.set_public(p1, b1);
        for row in 0..256 {
            let av = r.below(10) as u32;
            let bv = r.below(10) as u32;
            t.set(a, row, av);
            t.set(b, row, bv);
            let good = row % 2 == 0;
            t.set(z1, row, if good { if b0 == 1 { av } else { bv } } else { (av + 1) % P });
            t.set(z2, row, if b0 == 1 { bv } else { av });
            t.set(z3, row, if b1 == 1 { av } else { bv });
            t.set(z4, row, if b0 == 1 { av } else { 0 });
            t.set(z5, row, if b1 == 0 { bv } else { 0 });
        }
        compare(&c, &k, &t, false, &mut r, &mut cnt);

        // Non-boolean value in a public_bit must fail native checker.
        let mut bad = t.clone();
        bad.set_public(p0, 2);
        assert!(!c.check(&bad).ok());
    }
    assert_eq!(cnt.circuits, 16);
    assert!(cnt.sat_rows > 0 && cnt.unsat_rows > 0);
}
