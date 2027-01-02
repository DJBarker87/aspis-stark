//! Every validity rule (AIR-FORMAT.md section 5) and registration rule (section 5.1) has a
//! failing description whose report names that rule, agrees with the validator's error variant
//! and locates the failure.

mod descs;
use solmath_stark_air::builder::*;
use solmath_stark_explain::{explain_description, Report};
use descs::*;

const P: u32 = 0x7fff_ffff;

fn put16(b: &mut [u8], at: usize, v: u16) {
    b[at..at + 2].copy_from_slice(&v.to_le_bytes());
}
fn put32(b: &mut [u8], at: usize, v: u32) {
    b[at..at + 4].copy_from_slice(&v.to_le_bytes());
}
fn program_at(b: &[u8]) -> usize {
    b.len() - u32::from_le_bytes(b[44..48].try_into().unwrap()) as usize
}

/// Checks the report for `b` names `rule`, and returns it.
fn names(b: &[u8], registration: bool, rule: &str) -> Report {
    let r = explain_description(b, registration);
    let reference = if registration { solmath_stark_air::register(b) } else { solmath_stark_air::validate(b) };
    assert!(reference.is_err(), "{rule}: the example is accepted");
    assert!(!r.accepted);
    assert!(r.consistent, "{rule}: mirror disagrees with {:?}\n{}", reference, r.to_text());
    let f = r.failure.as_ref().unwrap();
    assert_eq!(f.rule.as_deref(), Some(rule), "{}", r.to_text());
    assert!(!f.cause.contains("not located"), "{}", r.to_text());
    assert!(r.to_text().contains(solmath_stark_explain::desc::rule_meaning(rule)), "{}", r.to_text());
    r
}

fn d_names(d: &Desc, registration: bool, rule: &str) -> Report {
    names(&encode(d), registration, rule)
}

fn replace_first(d: &mut Desc, f: impl Fn(&Instr) -> Option<Instr>) -> usize {
    for (k, i) in d.program.iter_mut().enumerate() {
        if let Some(n) = f(i) {
            *i = n;
            return k;
        }
    }
    panic!("no instruction matched")
}

#[test]
fn rule1_framing() {
    let b = encode(&all());
    let mut x = b.clone();
    x[3] ^= 1;
    let r = names(&x, false, "rule 1");
    assert_eq!(r.failure.unwrap().location.byte_offset, Some(3));
    let mut x = b.clone();
    put16(&mut x, 8, 3);
    names(&x, false, "rule 1");
    let mut x = b.clone();
    put16(&mut x, 8, 2);
    names(&x, false, "rule 1");
    let mut x = b.clone();
    put16(&mut x, 10, 1);
    names(&x, false, "rule 1");
    let r = names(&b[..b.len() - 10], false, "rule 1");
    assert!(r.failure.unwrap().cause.contains("truncated or extended"));
    let mut x = b.clone();
    let cl = u32::from_le_bytes(x[28..32].try_into().unwrap());
    put32(&mut x, 28, cl + 4);
    names(&x, false, "rule 1");
}

#[test]
fn rule2_fields() {
    let mut d = all();
    d.log_rows = 7;
    d.tau = vec![0, 1, 2];
    let r = d_names(&d, false, "rule 2");
    assert_eq!(r.failure.unwrap().location.field.as_deref(), Some("shape.log_rows"));
    let mut d = all();
    d.openings = vec![IDENTITY, SUCCESSOR, SUCCESSOR];
    let r = d_names(&d, false, "rule 2");
    assert_eq!(r.failure.unwrap().location.field.as_deref(), Some("shape.openings[2]"));
    let mut d = all();
    d.protocol.queries = 0;
    d_names(&d, false, "rule 2");
    let mut d = all();
    d.protocol.query_draws = 20;
    d_names(&d, false, "rule 2");
    let mut d = all();
    d.pub_types = vec![1, 2, 0];
    let r = d_names(&d, false, "rule 2");
    assert_eq!(r.failure.unwrap().location.public_input, Some(2));
    let mut d = all();
    d.consts[2] = P;
    let r = d_names(&d, false, "rule 2");
    assert_eq!(r.failure.unwrap().location.field.as_deref(), Some("constants[2]"));
    let mut d = all();
    d.poseidon.as_mut().unwrap().shifts[4] = 33;
    d_names(&d, false, "rule 2");
    let mut d = all();
    d.rowsets[0].groups[1].lo = vec![1];
    let r = d_names(&d, false, "rule 2");
    assert_eq!(r.failure.unwrap().location.row_set, Some(0));
    let mut d = all();
    d.tables[0].entries[2].tag_delta = 1 << 24;
    let r = d_names(&d, false, "rule 2");
    let f = r.failure.unwrap();
    assert_eq!((f.location.table, f.location.entry), (Some(0), Some(2)));
    let mut d = all();
    d.n_regs = 1;
    d_names(&d, false, "rule 2");
}

#[test]
fn rule3_opcodes_and_operand_lengths() {
    let b = encode(&all());
    let pg = program_at(&b);
    let mut x = b.clone();
    x[pg + 4] = 0x0D;
    let r = names(&x, false, "rule 3");
    assert_eq!(r.failure.unwrap().location.instruction, Some(0));
    let mut x = b.clone();
    let ni = u16::from_le_bytes(x[pg + 2..pg + 4].try_into().unwrap());
    put16(&mut x, pg + 2, ni + 1);
    let r = names(&x, false, "rule 3");
    assert!(r.failure.unwrap().cause.contains(&format!("ends after {ni} instructions")));
    put16(&mut x, pg + 2, ni - 1);
    names(&x, false, "rule 3");
}

#[test]
fn rule4_register_range() {
    let mut d = all();
    let n = d.n_regs;
    let k = replace_first(&mut d, |i| match i {
        Instr::Add { d, b, .. } => Some(Instr::Add { d: *d, a: n, b: *b }),
        _ => None,
    });
    let r = d_names(&d, false, "rule 4");
    let f = r.failure.unwrap();
    assert_eq!((f.location.instruction, f.location.register), (Some(k), Some(n as usize)));
    assert!(f.suggestions.iter().any(|s| s.contains("raise n_regs")));
}

#[test]
fn rule5_constant_registers() {
    let mut d = all();
    let k = replace_first(&mut d, |i| match i {
        Instr::Add { a, b, .. } => Some(Instr::Add { d: 1, a: *a, b: *b }),
        _ => None,
    });
    let r = d_names(&d, false, "rule 5");
    assert!(r.failure.unwrap().cause.contains(&format!("instruction {k} (ADD) writes register 1")));
}

#[test]
fn rule6_read_before_write() {
    let mut d = all();
    let late = d.n_regs - 1;
    let k = replace_first(&mut d, |i| match i {
        Instr::Add { d, b, .. } => Some(Instr::Add { d: *d, a: late, b: *b }),
        _ => None,
    });
    let r = d_names(&d, false, "rule 6");
    let mut m = solmath_stark_explain::SourceMap::default();
    m.instructions.insert(k, solmath_stark_explain::SourceName { name: "a_plus_s".into(), location: Some("circuit.rs:12".into()) });
    let named = solmath_stark_explain::explain_description_named(&encode(&d), false, Some(&m));
    assert_eq!(named.failure.unwrap().names, vec![format!("instruction {k}: a_plus_s (circuit.rs:12)")]);
    let f = r.failure.unwrap();
    assert_eq!(f.cause, format!("instruction {k} (ADD) reads register {late} before it is written"));
}

#[test]
fn rule7_aliasing() {
    let mut d = all();
    replace_first(&mut d, |i| match i {
        Instr::Dots { k, flags, t, .. } => Some(Instr::Dots { d: t[0].src, k: *k, flags: *flags, t: t.clone() }),
        _ => None,
    });
    d_names(&d, false, "rule 7");
}

#[test]
fn rule8_indices() {
    let mut d = all();
    replace_first(&mut d, |i| match i {
        Instr::LdPub { d, .. } => Some(Instr::LdPub { d: *d, p: 9 }),
        _ => None,
    });
    let r = d_names(&d, false, "rule 8");
    assert_eq!(r.failure.unwrap().location.public_input, Some(9));
    let mut d = all();
    replace_first(&mut d, |i| match i {
        Instr::LdCol { d, open, .. } => Some(Instr::LdCol { d: *d, col: 40, open: *open }),
        _ => None,
    });
    d_names(&d, false, "rule 8");
}

#[test]
fn rule9_pos2_without_poseidon() {
    let mut d = all();
    d.poseidon = None;
    let r = d_names(&d, false, "rule 9");
    assert!(r.failure.unwrap().suggestions[0].contains("Poseidon2"));
}

#[test]
fn rule10_emit_counts() {
    let mut d = all();
    d.program.retain(|i| !matches!(i, Instr::Emit { .. }));
    d_names(&d, false, "rule 10");
}

#[test]
fn rule11_degree() {
    let mut d = all();
    d.protocol.sumcheck_degree -= 1;
    let r = d_names(&d, false, "rule 11");
    let f = r.failure.unwrap();
    assert!(f.location.constraint.is_some() || f.details.iter().any(|x| x.contains("sum term")), "{:?}", f.details);
    assert!(f.suggestions[0].starts_with(&format!("set sumcheck_degree to {}", d.protocol.sumcheck_degree + 1)));
}

#[test]
fn rule12_ceiling() {
    let mut d = all();
    let pos = d.program.iter().position(|i| matches!(i, Instr::Pos2 { .. })).unwrap();
    let ins = d.program[pos].clone();
    for _ in 0..15 {
        d.program.insert(pos, ins.clone());
    }
    let r = d_names(&d, false, "rule 12");
    let f = r.failure.unwrap();
    assert!(f.cause.contains("exceeds Solana's 1,400,000 per-transaction limit; the largest contributors are 16 x POS2"), "{}", f.cause);
}

#[test]
fn rule13_counts() {
    let mut d = all();
    d.protocol.helpers -= 1;
    let r = d_names(&d, false, "rule 13");
    let f = r.failure.unwrap();
    assert_eq!(f.location.field.as_deref(), Some("protocol.helpers"));
    assert_eq!(f.suggestions, vec![format!("set helpers to {}", d.protocol.helpers + 1)]);
}

#[test]
fn s1_to_s5() {
    assert!(explain_description(&encode(&scoped(PRG, |_| {})), true).accepted);
    d_names(&scoped(PRG, |d| d.n_c1 = 2), true, "S1");
    d_names(&scoped(Prg { n_logup: 17, ..PRG }, |_| {}), true, "S2");
    d_names(&scoped(PRG, |d| d.protocol.theta = 6), true, "S3");
    d_names(&scoped(Prg { swap: true, ..PRG }, |_| {}), true, "S3");
    let r = d_names(&scoped(Prg { k: 1, ..PRG }, |_| {}), true, "S4");
    assert!(r.failure.unwrap().cause.contains("has k = 1"));
    d_names(&scoped(Prg { z_open: 1, ..PRG }, |_| {}), true, "S4");
    d_names(&scoped(PRG, |d| d.tables[0].entries[3].tag_delta = 3), true, "S4");
    let r = d_names(&scoped(PRG, |d| d.tables[0].entries[3].cond = 2), true, "S5");
    let f = r.failure.unwrap();
    assert!(f.cause.starts_with("entries 3 and 1 (tag_delta 2) carry conditions (2, 0) and (1, 0)"), "{}", f.cause);
}

#[test]
fn rule14_nearest_passing_configurations() {
    let d = scoped(PRG, |d| d.protocol.queries = 20);
    let r = d_names(&d, true, "rule 14");
    let f = r.failure.unwrap();
    assert!(f.cause.starts_with("the configuration reaches 12"), "{}", f.cause);
    assert!(f.cause.contains("the smallest change that clears 128 is 21 queries instead of 20"), "{}", f.cause);
    // Each suggestion registers when applied.
    let mut q = d.clone();
    q.protocol.queries = 21;
    assert!(solmath_stark_air::register(&encode(&q)).is_ok());
    assert!(f.suggestions.iter().any(|s| s.starts_with("log_blowup ")), "{:?}", f.suggestions);
}

#[test]
fn s8_to_s11_and_v2_features() {
    // S8: emitting a lane that depends on a challenge (dirty).
    let mut d = scoped(PRG, |_| {});
    let bad_ch = d.n_regs;
    d.n_regs += 1;
    d.program.insert(0, Instr::LdCh { d: bad_ch, i: 4 });
    d.program.insert(1, Instr::Emit { a: bad_ch });
    d.fill_counts();
    d_names(&d, true, "S8");

    // S9: removing the seven-instruction LogUp helper tail.
    let mut d = scoped(PRG, |_| {});
    d.program.pop(); // remove EMITSUM
    d.fill_counts();
    d_names(&d, true, "S9");

    // S9 helper alias: h1 and h2 loaded at identity from the same helper column.
    let mut d = scoped(PRG, |_| {});
    let pos = d.program.iter().position(|i| matches!(i, Instr::LdCols { col: 3, m: 2, open: 0, .. })).unwrap();
    let Instr::LdCols { d: reg, .. } = d.program[pos] else { unreachable!() };
    d.program.splice(pos..=pos, [
        Instr::LdCol { d: reg, col: 3, open: 0 },
        Instr::LdCol { d: reg + 1, col: 3, open: 0 },
    ]);
    d.fill_counts();
    let r = d_names(&d, true, "S9");
    assert_eq!(r.failure.unwrap().check, "scope-helper-alias");

    // S10: passing register 0 as LOGUP activity instead of 1 or SELSUM.
    let mut d = scoped(PRG, |_| {});
    replace_first(&mut d, |i| match i {
        Instr::LogUp { d, tbl, z, hi, lo, lch, .. } => Some(Instr::LogUp { d: *d, tbl: *tbl, z: *z, hi: *hi, lo: *lo, act: 0, lch: lch.clone() }),
        _ => None,
    });
    d.fill_counts();
    d_names(&d, true, "S10");

    // Masking: masked v2 description reading a reserved masking column.
    let mut d = solmath_stark_prover::demo::masked_fib(10, 13, 21);
    assert!(explain_description(&encode(&d), true).accepted);
    let reserved = d.n_base + d.n_c2 + d.n_c1 - 1;
    replace_first(&mut d, |i| match i {
        Instr::LdCol { d, open, .. } => Some(Instr::LdCol { d: *d, col: reserved, open: *open }),
        _ => None,
    });
    d_names(&d, false, "masking");

    // validate_located returns the exact error and instruction/register for rule 4 and rule 5.
    let mut d = all();
    let k = replace_first(&mut d, |i| match i {
        Instr::Add { a, b, .. } => Some(Instr::Add { d: 1, a: *a, b: *b }),
        _ => None,
    });
    let (err, loc) = solmath_stark_air::validate_located(&encode(&d)).unwrap_err();
    assert_eq!(err, solmath_stark_air::Error::ConstantRegister);
    assert_eq!(loc.section, Some("Program"));
    assert_eq!(loc.instr, Some(k as u32));
    assert_eq!(loc.register, Some(1));
}
