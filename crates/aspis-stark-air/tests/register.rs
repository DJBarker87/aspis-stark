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
/// descriptions (bases: the scope base with each activity form and tail).
#[test]
fn s8_s11_differential() {
    let bases = vec![
        desc(PRG, |_| {}),
        desc(Prg { act: Act::SelSum, ..PRG }, |_| {}),
        desc(Prg { extra: Extra::Clean, ..PRG }, |_| {}),
        desc(Prg { act: Act::SelSumEarly, ..PRG }, |_| {}),
    ];
    let st = lean_scope::differential(&bases, 6000, 7);
    eprintln!("{st:?}");
    assert!(st.domain > 1000 && st.accepted > 100 && st.rej.iter().all(|&x| x > 10), "{st:?}");
}
