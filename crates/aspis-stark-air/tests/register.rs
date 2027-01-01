//! Registration rules of the proved scope (`AIR-FORMAT.md` section 5.1):
//! each of S1 to S5, S8 to S10 and rule 14 has a description that `validate`
//! accepts and `register` rejects with the rule's error; S11 is part of rule
//! 11 and rejected by `validate`. S6 adds no check beyond rules 11 and 13, and
//! S7 follows from the format's entry bound. The five descriptions F1 to F4 of
//! `proofs/v2/starkgen/BYTECODE.md` section 2 (variants 0 to 4 there) are
//! `f1_theta_cancel`, `f2_two_sums`, `f2_no_sum`, `f3_act_zero` and
//! `f4_degree_256`; each registered before S8 to S11.

mod common;
#[path = "common/lean_scope.rs"]
mod lean_scope;
use aspis_stark_air::builder::*;
use aspis_stark_air::{register, validate, Error};
use common::*;

const N: u8 = 10;

/// Knobs for the program of the scope base description.
#[derive(Clone, Copy)]
struct Prg {
    /// Column and opening of the window load.
    z_col: u16,
    z_open: u8,
    /// First helper column.
    h_col: u16,
    /// Swap lambda and chi of the first repetition.
    swap: bool,
    /// Repetitions of the one LOGUP, and the number of LOGUP instructions.
    k: usize,
    n_logup: usize,
    /// Emit both LOGUP outputs.
    emit_both: bool,
    /// The `act` operand of LOGUP.
    act: Act,
    /// The sum terms after the lanes.
    tail: Tail,
    /// F1: emit `-theta * y` and `y` for `y = col0 - 1` before the LOGUP lanes.
    theta_cancel: bool,
    /// Emit an extra lane (before the LOGUP lanes) of this kind.
    extra: Extra,
    /// Overwrite register `hi + 1` after the SELPROD (S10).
    clobber_hi: bool,
    /// Emit the LOGUP outputs before the other lanes.
    logup_first: bool,
    /// Overwrite `h1` between LOGUP and the sum term.
    clobber_h1: bool,
    /// Add lanes built from SUM, LINC and zero-selections (clean).
    mix: bool,
}

#[derive(Clone, Copy, PartialEq)]
enum Act {
    One,
    /// F3: register 0.
    Zero,
    /// SELSUM of row set 0 (it contains every entry row).
    SelSum,
    /// SELSUM of row set 1 (it misses the row of entry 3).
    SelSumMissing,
    /// SELSUM computed from blocks that are not the selector blocks, which
    /// are written afterwards.
    SelSumEarly,
}

#[derive(Clone, Copy, PartialEq)]
enum Tail {
    /// The sum term of S9.
    Proper,
    /// F2: `EMITSUM h1; EMITSUM h2`.
    TwoSums,
    /// F2: no sum term.
    NoSum,
    /// The sum term with the challenge row of theta in place of mu.
    WrongMu,
    /// The sum term with `h2`, `h1` swapped in the fourth instruction.
    Swapped,
}

#[derive(Clone, Copy, PartialEq)]
enum Extra {
    None,
    /// A helper (C2) column.
    Helper,
    /// The mask column.
    Mask,
    /// The challenge mu.
    Mu,
    /// A copy challenge.
    CopyChallenge,
    /// A base column at the successor opening times a public input (clean).
    Clean,
}

const PRG: Prg = Prg {
    z_col: 0,
    z_open: 0,
    h_col: 3,
    swap: false,
    k: 2,
    n_logup: 1,
    emit_both: true,
    act: Act::One,
    tail: Tail::Proper,
    theta_cancel: false,
    extra: Extra::None,
    clobber_hi: false,
    logup_first: false,
    clobber_h1: false,
    mix: false,
};

fn table() -> Table {
    Table {
        n_p: 1,
        n_c: 1,
        nl: 5,
        n_lanes: 2,
        tag_base: 0x100,
        windows: vec![Window::Direct { start: 0, len: 2 }],
        entries: vec![
            Entry { side: 0, block: 0, lo: 0, tag_delta: 1, window: 0, cond: 0, cond_pub: 0 },
            Entry { side: 0, block: 1, lo: 0, tag_delta: 2, window: 0, cond: 1, cond_pub: 0 },
            Entry { side: 1, block: 0, lo: 1, tag_delta: 1, window: 0, cond: 0, cond_pub: 0 },
            Entry { side: 1, block: 2, lo: 3, tag_delta: 2, window: 0, cond: 1, cond_pub: 0 },
        ],
    }
}

/// Row set 0 contains the four entry rows (0, 32, 1, 67); row set 1 misses 67.
fn rowsets() -> Vec<RowSet> {
    vec![
        RowSet { nl: 5, groups: vec![RowGroup { lo: vec![0, 1, 3], hi: vec![0, 1, 2] }] },
        RowSet { nl: 5, groups: vec![RowGroup { lo: vec![0, 1], hi: vec![0, 1, 2] }] },
    ]
}

/// Columns: 3 base, 2 C2 helpers, 1 C1 mask column. Challenges: copy pairs
/// 0..4, theta 4, zerocheck point 5..15, mu 15, eta 16.
fn desc(g: Prg, f: impl Fn(&mut Desc)) -> Desc {
    let mut p = Prog::new();
    let z = p.ldcols(g.z_col, 2, g.z_open);
    let early = if g.act == Act::SelSumEarly {
        // Clean blocks of the right sizes that are not the selector blocks.
        let a = p.ldcols(0, 1, 0);
        let hi0 = p.alloc(32);
        let lo0 = p.alloc(32);
        for i in 0..32 {
            p.instrs.push(Instr::Add { d: hi0 + i, a, b: ONE });
            p.instrs.push(Instr::Add { d: lo0 + i, a, b: a });
        }
        Some(p.selsum(0, hi0, lo0))
    } else {
        None
    };
    let hi = p.selprod(0, 5);
    let lo = p.selprod(5, 5);
    if g.clobber_hi {
        p.instrs.push(Instr::Add { d: hi + 1, a: hi, b: hi + 2 });
    }
    let act = match g.act {
        Act::One => ONE,
        Act::Zero => 0,
        Act::SelSum => p.selsum(0, hi, lo),
        Act::SelSumMissing => p.selsum(1, hi, lo),
        Act::SelSumEarly => early.unwrap(),
    };
    let ch = p.ldchs(0, 4);
    let h = p.ldcols(g.h_col, 2, 0);
    let mut reps = vec![(ch, ch + 1, h), (ch + 2, ch + 3, h + 1)];
    reps.truncate(g.k);
    if g.swap {
        reps[0] = (ch + 1, ch, h);
    }
    let lanes = |p: &mut Prog| {
        let c = p.ldcol(0, 0);
        let y = p.sub(c, ONE);
        if g.theta_cancel {
            let t = p.ldch(4);
            let ty = p.mul(t, y);
            let nty = p.sub(0, ty);
            p.emit(nty);
            p.emit(y);
        } else {
            p.emit(y);
        }
        if g.mix {
            let b = p.ldcols(0, 3, 1);
            let pb = p.ldpub(0);
            let s = p.sum(&[b, b + 1, b + 2, c]);
            let gated = p.sel(0, b + 1, ZERO);
            let other = p.sel(0, ZERO, b + 2);
            let both = p.sum(&[gated, other, s]);
            let lin = p.linc(&[(b, 7), (b + 1, pub_ref(0)), (both, 0x7fff_fffe), (c, 1 << 20)]);
            let wide = p.linc(&[(b, 0x7fff_fffe), (b + 1, 0x7fff_fffe), (b + 2, 0x7fff_fffe), (c, 0x7fff_fffe), (s, 0x7fff_fffe)]);
            let m = p.mul(lin, pb);
            let e = p.sub(m, wide);
            p.emit(e);
        }
        match g.extra {
            Extra::None => {}
            Extra::Helper => {
                let x = p.ldcol(3, 0);
                p.emit(x);
            }
            Extra::Mask => {
                let x = p.ldcol(5, 0);
                p.emit(x);
            }
            Extra::Mu => {
                let x = p.ldch(N as u16 + 5);
                let x = p.mul(x, y);
                p.emit(x);
            }
            Extra::CopyChallenge => {
                let x = p.ldch(1);
                let x = p.add(x, y);
                p.emit(x);
            }
            Extra::Clean => {
                let x = p.ldcol(1, 1);
                let x = p.mulp(x, 0);
                p.emit(x);
            }
        }
    };
    if !g.logup_first {
        lanes(&mut p);
    }
    for _ in 0..g.n_logup {
        let lg = p.logup(0, z, hi, lo, act, &reps);
        p.emit(lg);
        if g.emit_both && g.k > 1 {
            p.emit(lg + 1);
        } else {
            let other = p.add(h, h);
            p.emit(other);
        }
    }
    if g.logup_first {
        lanes(&mut p);
    }
    if g.clobber_h1 {
        p.instrs.push(Instr::Add { d: h, a: h, b: h });
    }
    match g.tail {
        Tail::Proper | Tail::WrongMu | Tail::Swapped => {
            let mu = p.ldch(if g.tail == Tail::WrongMu { 4 } else { N as u16 + 5 });
            let mu2 = p.sqr(mu);
            let na = p.sub(ONE, act);
            let coeff = p.fma(mu2, na, mu);
            let hc = if g.tail == Tail::Swapped { p.fma(mu2, h, h + 1) } else { p.fma(mu2, h + 1, h) };
            let s = p.mul(coeff, hc);
            p.emit_sum(s);
        }
        Tail::TwoSums => {
            p.emit_sum(h);
            p.emit_sum(h + 1);
        }
        Tail::NoSum => {}
    }
    let mut protocol = plain_protocol(N, 255);
    protocol.pre_c2 = 4;
    protocol.post_c2 = N + 2;
    protocol.zk = Some(5);
    protocol.zc = 5;
    protocol.theta = 4;
    let mut d = Desc {
        version: 1,
        masked: false,
        runs: false,
        log_rows: N,
        n_base: 3,
        n_c2: 2,
        n_c1: 1,
        openings: vec![IDENTITY, SUCCESSOR],
        tau: vec![0, 1, 2, 3, 4],
        protocol,
        pub_types: vec![1],
        consts: vec![],
        poseidon: None,
        rowsets: rowsets(),
        tables: vec![table()],
        n_regs: p.next,
        program: p.instrs,
    };
    f(&mut d);
    d.fill_counts();
    let info = validate(&encode(&d)).expect("variant is a valid AIR");
    d.protocol.sumcheck_degree = info.degree as u8;
    d
}

fn rej(g: Prg, f: impl Fn(&mut Desc), want: Error) {
    let b = encode(&desc(g, f));
    assert!(validate(&b).is_ok());
    assert_eq!(register(&b).err(), Some(want));
}

#[test]
fn base_registers() {
    let b = encode(&desc(PRG, |_| {}));
    register(&b).unwrap();
}

#[test]
fn s1_shape() {
    rej(PRG, |d| {
        d.protocol.zk = None;
        d.protocol.post_c2 = N + 3
    }, Error::ScopeShape);
    rej(PRG, |d| d.n_c1 = 2, Error::ScopeShape);
    rej(PRG, |d| d.protocol.zk = Some(4), Error::ScopeShape);
}

#[test]
fn s2_outputs() {
    // 17 copy checks with two repetitions each: 68 helper sums.
    rej(Prg { n_logup: 17, ..PRG }, |_| {}, Error::ScopeOutputs);
}

#[test]
fn s3_challenges() {
    rej(PRG, |d| {
        d.protocol.pre_c2 = 5;
        d.protocol.post_c2 = N + 1
    }, Error::ScopeChallenges);
    rej(PRG, |d| d.protocol.theta = 6, Error::ScopeChallenges);
    rej(PRG, |d| d.protocol.zc = 6, Error::ScopeChallenges);
    rej(PRG, |d| d.protocol.post_c2 = N + 3, Error::ScopeChallenges);
    rej(Prg { swap: true, ..PRG }, |_| {}, Error::ScopeChallenges);
}

#[test]
fn s4_copy() {
    rej(PRG, |d| d.tables.push(table()), Error::ScopeCopy);
    rej(Prg { k: 1, ..PRG }, |_| {}, Error::ScopeCopy);
    rej(Prg { n_logup: 2, ..PRG }, |_| {}, Error::ScopeCopy);
    // Window from helper columns, or from the successor opening.
    rej(Prg { z_col: 3, ..PRG }, |_| {}, Error::ScopeCopy);
    rej(Prg { z_open: 1, ..PRG }, |_| {}, Error::ScopeCopy);
    // Helper registers from base columns.
    rej(Prg { h_col: 0, ..PRG }, |_| {}, Error::ScopeCopy);
    // The second LOGUP output is not emitted.
    rej(Prg { emit_both: false, ..PRG }, |_| {}, Error::ScopeCopy);
    // A tag on two consumer entries, and a tag without a producer.
    rej(PRG, |d| d.tables[0].entries[3].tag_delta = 1, Error::ScopeCopy);
    rej(PRG, |d| d.tables[0].entries[3].tag_delta = 3, Error::ScopeCopy);
}

#[test]
fn s5_conditions() {
    rej(PRG, |d| d.tables[0].entries[3].cond = 2, Error::ScopeConditions);
    rej(PRG, |d| d.tables[0].entries[1].cond = 0, Error::ScopeConditions);
}

/// Rule 14: the Lean predicate `Config.ok128` with the M31 atoms.
#[test]
fn rule14_config_ok128() {
    rej(PRG, |d| d.protocol.queries = 20, Error::Security);
    rej(PRG, |d| d.protocol.log_blowup = 4, Error::Security);
    // More queries than configuration 1 still register.
    let mut d = desc(PRG, |_| {});
    d.protocol.queries = 64;
    d.protocol.query_draws = 64;
    register(&encode(&d)).unwrap();
}

/// F1: a lane `-theta * y` cancels the lane `y` inside the theta-combination.
#[test]
fn f1_theta_cancel() {
    rej(Prg { theta_cancel: true, ..PRG }, |_| {}, Error::ScopeLanes);
}

/// F2: the helper columns as two plain sum terms, or no sum term.
#[test]
fn f2_two_sums() {
    rej(Prg { tail: Tail::TwoSums, ..PRG }, |_| {}, Error::ScopeSums);
}

#[test]
fn f2_no_sum() {
    rej(Prg { tail: Tail::NoSum, ..PRG }, |_| {}, Error::ScopeSums);
}

/// F3: `act` is the constant 0.
#[test]
fn f3_act_zero() {
    rej(Prg { act: Act::Zero, ..PRG }, |_| {}, Error::ScopeSelectors);
}

/// F4: a sum term of degree 256 with `sumcheck_degree = 255`; the saturating
/// degree bound computed 255 before S11.
#[test]
fn f4_degree_256() {
    let mut d = desc(PRG, |_| {});
    let Some(Instr::EmitSum { .. }) = d.program.last() else { panic!() };
    d.program.pop();
    let mut x = d.n_regs;
    d.program.push(Instr::LdCol { d: x, col: 0, open: 0 });
    for _ in 0..8 {
        d.program.push(Instr::Sqr { d: x + 1, a: x });
        x += 1;
    }
    d.program.push(Instr::EmitSum { a: x });
    d.n_regs = x + 1;
    d.protocol.sumcheck_degree = 255;
    assert_eq!(validate(&encode(&d)).err(), Some(Error::DegreeSaturated));
}

#[test]
fn s8_lanes() {
    rej(Prg { extra: Extra::Helper, ..PRG }, |_| {}, Error::ScopeLanes);
    rej(Prg { extra: Extra::Mask, ..PRG }, |_| {}, Error::ScopeLanes);
    rej(Prg { extra: Extra::Mu, ..PRG }, |_| {}, Error::ScopeLanes);
    rej(Prg { extra: Extra::CopyChallenge, ..PRG }, |_| {}, Error::ScopeLanes);
    rej(Prg { logup_first: true, ..PRG }, |_| {}, Error::ScopeLanes);
    // A base column at another opening scaled by a public input is clean.
    register(&encode(&desc(Prg { extra: Extra::Clean, ..PRG }, |_| {}))).unwrap();
}

#[test]
fn s9_sums() {
    rej(Prg { tail: Tail::WrongMu, ..PRG }, |_| {}, Error::ScopeSums);
    rej(Prg { tail: Tail::Swapped, ..PRG }, |_| {}, Error::ScopeSums);
    rej(Prg { clobber_h1: true, ..PRG }, |_| {}, Error::ScopeSums);
    // A second sum term.
    rej(PRG, |d| {
        let a = d.program.len() - 1;
        d.program.insert(a, Instr::EmitSum { a: 1 });
    }, Error::ScopeSums);
}

#[test]
fn s10_selectors() {
    rej(Prg { clobber_hi: true, ..PRG }, |_| {}, Error::ScopeSelectors);
    rej(Prg { act: Act::SelSumMissing, ..PRG }, |_| {}, Error::ScopeSelectors);
    rej(Prg { act: Act::SelSumEarly, ..PRG }, |_| {}, Error::ScopeSelectors);
    register(&encode(&desc(Prg { act: Act::SelSum, ..PRG }, |_| {}))).unwrap();
    // LOGUP with hi and lo exchanged.
    rej(PRG, |d| {
        for ins in d.program.iter_mut() {
            if let Instr::LogUp { hi, lo, .. } = ins {
                core::mem::swap(hi, lo);
            }
        }
    }, Error::ScopeSelectors);
}

/// S8 to S11 against the transcribed Lean predicates on randomly mutated
/// descriptions (bases: the scope base with each activity form, in format
/// versions 1 and 2).
#[test]
fn s8_s11_differential() {
    let mut bases = vec![
        desc(PRG, |_| {}),
        desc(Prg { act: Act::SelSum, ..PRG }, |_| {}),
        desc(Prg { extra: Extra::Clean, ..PRG }, |_| {}),
        desc(Prg { act: Act::SelSumEarly, ..PRG }, |_| {}),
        desc(Prg { mix: true, ..PRG }, |_| {}),
    ];
    // The same in format version 2 (run tables, LANES).
    let v2: Vec<Desc> = bases.iter().map(v2_of).collect();
    bases.extend(v2);
    let st = lean_scope::differential(&bases, 8000, 7);
    eprintln!("{st:?}");
    assert!(st.domain > 1000 && st.accepted > 100 && st.rej.iter().all(|&x| x > 10), "{st:?}");
}

use aspis_stark_air::air::table_view;
use aspis_stark_air::field::F;
use aspis_stark_air::{evaluate, view};

/// Random run-time inputs for a description: claims, point, challenges and
/// the one bit public input.
fn inputs(d: &Desc, r: &mut Rng, bit: u32) -> (Vec<u8>, Vec<F>, Vec<F>, Vec<F>) {
    let n_cols = (d.n_base + d.n_c2 + d.n_c1) as usize;
    let b = encode(d);
    let air = view(&b).unwrap();
    let claims = (0..d.openings.len() * n_cols).map(|_| r.f()).collect();
    let alpha = (0..d.log_rows as usize).map(|_| r.f()).collect();
    let ch = (0..air.n_ch as usize).map(|_| r.f()).collect();
    (pub_bytes(&[bit]), claims, alpha, ch)
}

fn v2_of(d: &Desc) -> Desc {
    let mut e = d.to_v2();
    e.fill_counts();
    e
}

/// Version 2 of each base description registers with the same counts and
/// configuration, evaluates to the same value, encodes canonically and has
/// a different AIR id; the conversion turns SUM, LINC and zero-selections
/// into LANES where the bound allows.
#[test]
fn v2_equivalent() {
    let mut r = Rng(0x7e57_0002);
    for g in [PRG, Prg { mix: true, ..PRG }, Prg { act: Act::SelSum, mix: true, ..PRG }, Prg { extra: Extra::Clean, ..PRG }] {
        let d = desc(g, |_| {});
        let e = v2_of(&d);
        assert_eq!(e.version, 2);
        let (b1, b2) = (encode(&d), encode(&e));
        let (i1, i2) = (register(&b1).unwrap(), register(&b2).unwrap());
        assert_eq!((i1.degree, i1.n_emit, i1.n_sum), (i2.degree, i2.n_emit, i2.n_sum));
        assert_eq!(d.protocol, e.protocol);
        assert_ne!(b1, b2);
        assert_eq!(encode(&decode(&b2).unwrap()), b2);
        assert_eq!(decode(&b2).unwrap().tables, d.tables);
        let (a1, a2) = (view(&b1).unwrap(), view(&b2).unwrap());
        let c1 = aspis_stark_air::stark_config(&a1, aspis_stark::AirBinding::None);
        let c2 = aspis_stark_air::stark_config(&a2, aspis_stark::AirBinding::None);
        assert_eq!(format!("{c1:?}"), format!("{c2:?}"));
        if g.mix {
            assert!(e.program.iter().any(|i| matches!(i, Instr::Lanes { t, .. } if t.iter().any(|q| q.gate != 0))));
            // The five-term LINC of the largest constant does not fit and stays.
            assert!(e.program.iter().any(|i| matches!(i, Instr::Linc { .. })));
            assert!(!e.program.iter().any(|i| matches!(i, Instr::Sel { .. })));
        }
        for t in 0..200 {
            let (pb, cl, al, ch) = inputs(&d, &mut r, t & 1);
            assert_eq!(evaluate(&a1, &pb, &cl, &al, &ch).unwrap(), evaluate(&a2, &pb, &cl, &al, &ch).unwrap());
        }
    }
}

fn put_u16(x: &mut [u8], at: usize, v: u16) {
    x[at..at + 2].copy_from_slice(&v.to_le_bytes());
}

/// `LANES` validity (section 4.10 and rule 3): version 2 only, at least one
/// term, gates as for `DOTS`, scalar references below `P` or to base and bit
/// inputs, and the accumulator bound.
#[test]
fn v2_lanes_rules() {
    let base = desc(PRG, |_| {});
    let with = |v: u16, t: Vec<LaneTerm>| {
        let mut d = base.clone();
        d.version = v;
        let at = d.program.len() - 7;
        let x = d.n_regs;
        d.program.insert(at, Instr::Lanes { d: x, t });
        d.n_regs = x + 1;
        encode(&d)
    };
    let c = |sr: u32| LaneTerm { r: 2, sr, gate: 0, gate_pub: 0 };
    assert!(validate(&with(2, vec![c(5)])).is_ok());
    // In version 1 the LANES flag itself is invalid.
    assert_eq!(validate(&with(1, vec![c(5)])).err(), Some(Error::Reserved));
    assert_eq!(validate(&with(2, vec![])).err(), Some(Error::Operand));
    assert_eq!(validate(&with(2, vec![c(0x7fff_ffff)])).err(), Some(Error::Operand));
    assert_eq!(validate(&with(2, vec![LaneTerm { gate: 3, ..c(1) }])).err(), Some(Error::Operand));
    assert_eq!(validate(&with(2, vec![LaneTerm { gate_pub: 1, ..c(1) }])).err(), Some(Error::Operand));
    assert!(validate(&with(2, vec![LaneTerm { gate: 1, ..c(1) }, LaneTerm { gate: 2, ..c(9) }])).is_ok());
    // Four terms of the largest constant fit; five do not (4 (P-1)^2 < 2^64 < 5 (P-1)^2).
    assert!(validate(&with(2, vec![c(0x7fff_fffe); 4])).is_ok());
    assert_eq!(validate(&with(2, vec![c(0x7fff_fffe); 5])).err(), Some(Error::Operand));
    // 255 terms weighted by the bit input fit.
    assert!(validate(&with(2, vec![c(0x8000_0000); 255])).is_ok());
    // Truncated: the term count says two, the section holds one.
    let mut b = with(2, vec![c(1)]);
    let air = view(&b).unwrap();
    let code = air.code_at;
    let mut pc = code;
    while b[pc] != aspis_stark_air::format::OP_LANES {
        pc += instr_len(&b, pc);
    }
    b[pc + 3] = 2;
    assert!(validate(&b).is_err());
}

/// Length of the instruction at byte `pc` of a description.
fn instr_len(b: &[u8], pc: usize) -> usize {
    use aspis_stark_air::format::*;
    let u8_at = |o: usize| b[pc + o] as usize;
    match b[pc] {
        OP_ADD | OP_SUB | OP_MUL => 7,
        OP_SQR | OP_SQSUB | OP_LDPUB | OP_LDCH => 5,
        OP_MULC | OP_ADDC | OP_FMA | OP_SEL => 9,
        OP_PACK4 => 11,
        OP_PMA => 15,
        OP_SUM => 4 + 2 * u8_at(3),
        OP_LINC => 4 + LINC_TERM_BYTES * u8_at(3),
        OP_LDCOL => 6,
        OP_LDCOLS => 8,
        OP_LDCHS | OP_LDK | OP_MULP | OP_ROWSEL => 7,
        OP_EMIT | OP_EMITSUM => 3,
        OP_SELPROD => 5,
        OP_SELSUM => 8,
        OP_DOTS => 6 + DOTS_TERM_BYTES * u8_at(3),
        OP_POS2 => 16,
        OP_LOGUP => 13 + 6 * u8_at(4),
        OP_LANES => 4 + LANES_TERM_BYTES * u8_at(3),
        _ => panic!("opcode"),
    }
}

/// The version-2 table (section 3.8.1): the runs are the declared link set,
/// so a schedule that differs from a canonical run list is rejected, and a
/// well-formed change of the runs is a different link set with a different
/// AIR id.
#[test]
fn v2_tampered_schedule() {
    use aspis_stark_air::format::{RUN_BYTES, RUN_ENTRY_BYTES};
    let d = v2_of(&desc(PRG, |_| {}));
    let b = encode(&d);
    register(&b).unwrap();
    let air = view(&b).unwrap();
    let t = table_view(&b, air.table_at[0]).unwrap();
    assert!(t.runs);
    // Runs of the base table, in order: (side, lo, window, cond, cond_pub):
    // (0,0,0,0,0) [block 0], (0,0,0,1,0) [block 1], (1,1,0,0,0) [0], (1,3,0,1,0) [2].
    assert_eq!((t.n_entries, t.n_runs), (4, 4));
    let run = |i: usize| t.entries_at + (RUN_BYTES + RUN_ENTRY_BYTES) * i;
    let rejects = |x: &[u8]| validate(x).is_err();
    // Swap the first two runs (order violated).
    let mut x = b.clone();
    let (r0, r1) = (run(0), run(1));
    let a: Vec<u8> = x[r0..r1].to_vec();
    let c: Vec<u8> = x[r1..run(2)].to_vec();
    x[r0..r0 + c.len()].copy_from_slice(&c);
    x[r0 + c.len()..run(2)].copy_from_slice(&a);
    assert!(rejects(&x));
    // A run with count 0 (the next run's bytes then count as entries).
    let mut x = b.clone();
    put_u16(&mut x, run(1) + 6, 0);
    assert!(rejects(&x));
    // Counts that no longer sum to n_entries.
    let mut x = b.clone();
    put_u16(&mut x, t.entries_at - 4, 5);
    assert!(rejects(&x));
    let mut x = b.clone();
    put_u16(&mut x, t.entries_at - 2, 3);
    assert!(rejects(&x));
    // The second run names block 0 again: a duplicate row in group (0, 0).
    let mut x = b.clone();
    put_u16(&mut x, run(1) + RUN_BYTES, 0);
    assert!(rejects(&x));
    // The second run gets the first run's condition: two runs with one key.
    let mut x = b.clone();
    x[run(1) + 3] = 0;
    assert!(rejects(&x));
    // Well-formed change: move the consumer entry of tag 1 from lo 1 to lo 2.
    // The bytes validate as a table but describe another link set; the AIR id
    // differs, and S10's row set for act = 1 is unaffected, so it registers
    // as a different AIR.
    let mut x = b.clone();
    x[run(2) + 1] = 2;
    assert!(validate(&x).is_ok());
    assert_ne!(sha(&x), sha(&b));
    let e = decode(&x).unwrap();
    assert_ne!(e.tables, d.tables);
    // Re-encoding the decoded description gives the same bytes: one encoding
    // per link set.
    assert_eq!(encode(&e), x);
    // Blocks of a run must increase.
    let mut dd = desc(PRG, |_| {});
    dd.tables[0].entries[0].block = 3;
    dd.tables[0].entries.sort_by_key(|e| (e.side, e.lo, e.block));
    let mut v = dd.clone();
    v.tables[0].entries[1].cond = 0;
    let v = v2_of(&v);
    let vb = encode(&v);
    let vt = table_view(&vb, view(&vb).unwrap().table_at[0]).unwrap();
    // One run of two entries (blocks 1 then 3) in group (0, 0); swap them.
    let mut x = vb.clone();
    let e0 = vt.entries_at + RUN_BYTES;
    let first: Vec<u8> = x[e0..e0 + RUN_ENTRY_BYTES].to_vec();
    let second: Vec<u8> = x[e0 + RUN_ENTRY_BYTES..e0 + 2 * RUN_ENTRY_BYTES].to_vec();
    x[e0..e0 + RUN_ENTRY_BYTES].copy_from_slice(&second);
    x[e0 + RUN_ENTRY_BYTES..e0 + 2 * RUN_ENTRY_BYTES].copy_from_slice(&first);
    assert!(validate(&vb).is_ok() && rejects(&x));
}

fn sha(b: &[u8]) -> [u8; 32] {
    use sha2::Digest;
    sha2::Sha256::digest(b).into()
}
