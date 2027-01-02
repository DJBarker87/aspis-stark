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
use solmath_stark_air::builder::*;
use solmath_stark_air::{register, validate, Error};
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
        declared: None,
        active: vec![],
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
fn s9_helper_alias() {
    // Distinct registers both loaded at identity from the same helper column (col 3).
    rej(PRG, |d| {
        let pos = d.program.iter().position(|i| matches!(i, Instr::LdCols { col: 3, m: 2, open: 0, .. })).unwrap();
        let Instr::LdCols { d: reg, .. } = d.program[pos] else { unreachable!() };
        d.program.splice(pos..=pos, [
            Instr::LdCol { d: reg, col: 3, open: 0 },
            Instr::LdCol { d: reg + 1, col: 3, open: 0 },
        ]);
    }, Error::ScopeHelperAlias);

    // Same register used for both h1 and h2 in LOGUP and in the S9 tail.
    rej(PRG, |d| {
        let mut h1_reg = 0u16;
        for ins in d.program.iter_mut() {
            if let Instr::LogUp { lch, .. } = ins {
                h1_reg = lch[0].2;
                lch[1].2 = h1_reg;
            }
        }
        let tail_fma = d.program.len() - 3;
        if let Instr::Fma { b, .. } = &mut d.program[tail_fma] {
            *b = h1_reg;
        }
    }, Error::ScopeHelperAlias);

    // LdCols followed by overwriting h2 with the same helper column as h1.
    rej(PRG, |d| {
        let pos = d.program.iter().position(|i| matches!(i, Instr::LdCols { col: 3, m: 2, open: 0, .. })).unwrap();
        let Instr::LdCols { d: reg, .. } = d.program[pos] else { unreachable!() };
        d.program.insert(pos + 1, Instr::LdCol { d: reg + 1, col: 3, open: 0 });
    }, Error::ScopeHelperAlias);

    // Reversed distinct helper columns (col 4 and col 3) still register.
    let d = desc(PRG, |d| {
        let pos = d.program.iter().position(|i| matches!(i, Instr::LdCols { col: 3, m: 2, open: 0, .. })).unwrap();
        let Instr::LdCols { d: reg, .. } = d.program[pos] else { unreachable!() };
        d.program.splice(pos..=pos, [
            Instr::LdCol { d: reg, col: 4, open: 0 },
            Instr::LdCol { d: reg + 1, col: 3, open: 0 },
        ]);
    });
    register(&encode(&d)).unwrap();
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

use solmath_stark_air::air::table_view;
use solmath_stark_air::field::F;
use solmath_stark_air::{evaluate, view};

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
        let c1 = solmath_stark_air::stark_config(&a1, solmath_stark::AirBinding::None);
        let c2 = solmath_stark_air::stark_config(&a2, solmath_stark::AirBinding::None);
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
    while b[pc] != solmath_stark_air::format::OP_LANES {
        pc += instr_len(&b, pc);
    }
    b[pc + 3] = 2;
    assert!(validate(&b).is_err());
}

/// Length of the instruction at byte `pc` of a description.
fn instr_len(b: &[u8], pc: usize) -> usize {
    use solmath_stark_air::format::*;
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
    use solmath_stark_air::format::{RUN_BYTES, RUN_ENTRY_BYTES};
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

/// B3: `register` enforces `public_buffer_len(air) <= MAX_PUBLIC_INPUT_BYTES` (10,239 B),
/// making Rust registration strictly narrower than the Lean bytecode predicate (which bounds
/// only `n_pub <= 4096`). Both boundary vectors (10,236 B) and over-limit divergence vectors
/// (10,240 B, 10,412 B, 81,920 B) are checked against the transcribed Lean predicates and
/// against `tests/vectors/b3_public_input_delta.tsv`.
#[test]
fn b3_public_input_buffer_limit_stricter_than_lean() {
    use solmath_stark_air::format::{MAX_PUBLIC_INPUT_BYTES, PUB_BASE, PUB_BIT, PUB_EXT};
    use solmath_stark_air::{config_ok128, view};

    let mut no_table = desc(PRG, |_| {});
    no_table.tables.clear();
    no_table.rowsets.clear();
    let mut p = Prog::new();
    let c = p.ldcol(0, 0);
    p.emit(c);
    no_table.n_regs = p.next;
    no_table.program = p.instrs;
    no_table.fill_counts();

    let make_case = |n_bit: usize, n_base: usize, n_ext: usize| -> Vec<u8> {
        let mut d = if n_bit > 0 {
            desc(PRG, |_| {})
        } else {
            no_table.clone()
        };
        d.pub_types.clear();
        d.pub_types.resize(n_bit, PUB_BIT);
        d.pub_types.extend(std::iter::repeat(PUB_BASE).take(n_base));
        d.pub_types.extend(std::iter::repeat(PUB_EXT).take(n_ext));
        d.fill_counts();
        encode(&d)
    };

    // (n_bit, n_base, n_ext, expected_pub_bytes, expected_lean_accept, expected_rust_accept)
    let cases: &[(usize, usize, usize, usize, bool, bool)] = &[
        // Boundary accepted by both Lean and Rust (largest multiple of 4 <= 10,239).
        (1, 2_558, 0, 10_236, true, true),
        // Mixed boundary accepted by both Lean and Rust: 1 bit + 3 base + 511 ext = 10,236 B.
        (1, 3, 511, 10_236, true, true),
        // 1 byte past CPI limit (4 B granularity): 2,560 small inputs = 10,240 B.
        (1, 2_559, 0, 10_240, true, false),
        // Extension-only over limit: 512 ext inputs = 10,240 B.
        (0, 0, 512, 10_240, true, false),
        // Mixed over limit: 1 bit + 4 base + 511 ext = 10,240 B.
        (1, 4, 511, 10_240, true, false),
        // Review-B finding case: 2,603 small inputs = 10,412 B.
        (1, 2_602, 0, 10_412, true, false),
        // Format maximum (4,096 ext inputs = 81,920 B).
        (0, 0, 4_096, 81_920, true, false),
    ];

    let mut tsv = String::new();
    for (idx, &(n_bit, n_base, n_ext, pub_bytes, lean_ok, rust_ok)) in cases.iter().enumerate() {
        let bytes = make_case(n_bit, n_base, n_ext);
        assert_eq!(pub_bytes, 4 * (n_bit + n_base) + 20 * n_ext);
        assert_eq!(pub_bytes <= MAX_PUBLIC_INPUT_BYTES, rust_ok);

        // `validate`, `config_ok128`, and Lean scope predicates `s8..s11` all accept.
        assert!(validate(&bytes).is_ok(), "case {idx}: validate failed");
        let air = view(&bytes).unwrap();
        assert_eq!(solmath_stark_air::air::public_buffer_len(&air), pub_bytes);
        assert!(config_ok128(&air), "case {idx}: config_ok128 failed");
        let dd = decode(&bytes).unwrap();
        let lean = lean_scope::s8(&dd)
            && lean_scope::s9(&dd)
            && lean_scope::s10(&dd)
            && lean_scope::s11(&dd);
        assert_eq!(lean, lean_ok, "case {idx}: lean scope mismatch");

        let got = register(&bytes);
        if rust_ok {
            assert!(got.is_ok(), "case {idx}: expected register Ok, got {got:?}");
        } else {
            assert_eq!(
                got,
                Err(Error::PublicTypes),
                "case {idx}: expected Err(Error::PublicTypes)"
            );
        }

        let hex: String = bytes.iter().map(|b| format!("{b:02x}")).collect();
        tsv.push_str(&format!("{idx}\t{lean_ok}\t{rust_ok}\t{pub_bytes}\t{hex}\n"));
    }

    let path = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("tests/vectors/b3_public_input_delta.tsv");
    if std::env::var_os("UPDATE_B3_VECTORS").is_some() {
        std::fs::create_dir_all(path.parent().unwrap()).unwrap();
        std::fs::write(&path, &tsv).unwrap();
    }
    let stored = std::fs::read_to_string(&path).expect("read b3_public_input_delta.tsv");
    assert_eq!(stored, tsv, "b3_public_input_delta.tsv out of sync");
}

/// Build a description for S12 testing where `sumcheck_degree` is set to the
/// base valid degree before applying the domain mutation `f`.
fn desc_s12(f: impl Fn(&mut Desc)) -> Desc {
    let mut d = desc(PRG, |_| {});
    f(&mut d);
    d.fill_counts();
    d
}

fn rej_s12(f: impl Fn(&mut Desc)) {
    let b = encode(&desc_s12(f));
    assert_eq!(validate(&b).err(), Some(Error::ScopeDomains));
    assert_eq!(register(&b).err(), Some(Error::ScopeDomains));
}

/// Rule S12: bad transcript domains are rejected with `Error::ScopeDomains` by
/// both `validate` and `register`.
#[test]
fn s12_bad_domains_refused() {
    // Opening domain matching Merkle parent: 33 bytes starting with [0x52, 2].
    let mut parent_open = vec![0u8; 33];
    parent_open[0] = 0x52;
    parent_open[1] = 2;
    rej_s12(|d| d.protocol.opening_domain = parent_open.clone());

    // Opening domain too short (1..=4 bytes -> opening_size 34..=37 overlaps short requests).
    for len in 1..=4 {
        rej_s12(|d| d.protocol.opening_domain = vec![0x41; len]);
    }

    // Opening domain matching Merkle leaves: C1 (162), C2 (194), folded (194).
    let leaf_cases: &[(usize, [u8; 2])] = &[
        (34 + 16 * 3 + 80 * 1 - 33, [0x10, 0x71]),
        (34 + 80 * 2 - 33, [0x10, 0xf1]),
        (194 - 33, [0x10, 0x72]),
    ];
    for &(olen, tag) in leaf_cases {
        let mut dom = vec![0x33u8; olen];
        dom[0] = tag[0];
        dom[1] = tag[1];
        rej_s12(|d| d.protocol.opening_domain = dom.clone());
    }

    // Opening domain matching framed row lengths (38, 39, 59, 71, 78, 118, 278).
    for &flen in &[38usize, 39, 59, 71, 78, 118, 278] {
        rej_s12(|d| d.protocol.opening_domain = vec![0x42; flen - 33]);
    }

    // Seed domain over 160 bytes is already rejected by rule 2 (`Error::Protocol`).
    let over_seed = encode(&desc_s12(|d| d.protocol.seed_domain = vec![0x43; 161]));
    assert_eq!(validate(&over_seed).err(), Some(Error::Protocol));
    assert_eq!(register(&over_seed).err(), Some(Error::Protocol));

    // Bound seed matching a framed length (pub_bytes = 4 -> 118 - 69 - 4 = 45).
    rej_s12(|d| d.protocol.seed_domain = vec![0x44; 45]);

    // Unbound seed matching a framed length (pub_bytes = 4 -> 78 - 37 - 4 = 37).
    rej_s12(|d| d.protocol.seed_domain = vec![0x44; 37]);

    // Unbound seed matching Merkle parent (66 - 37 - 4 = 25, prefix [0x52, 2]).
    let mut parent_seed = vec![0u8; 25];
    parent_seed[0] = 0x52;
    parent_seed[1] = 2;
    rej_s12(|d| d.protocol.seed_domain = parent_seed.clone());

    // Bound seed matching C1 leaf (162 - 69 - 4 = 89, prefix [0x10, 0x71]).
    let mut c1_seed = vec![0u8; 89];
    c1_seed[0] = 0x10;
    c1_seed[1] = 0x71;
    rej_s12(|d| d.protocol.seed_domain = c1_seed.clone());

    // Bound seed colliding with opening (same length and first two bytes).
    // seed_len = 25, pub_bytes = 4 -> bound_seed_size = 98 -> opening_len = 65.
    rej_s12(|d| {
        d.protocol.seed_domain = b"AA_bound_seed_domain_25__".to_vec();
        d.protocol.opening_domain = vec![b'A'; 65];
    });

    // Unbound seed colliding with opening (same length and first two bytes).
    // seed_len = 25, pub_bytes = 4 -> unbound_seed_size = 66 -> opening_len = 33.
    rej_s12(|d| {
        d.protocol.seed_domain = b"BB_unbound_seed_domain25_".to_vec();
        d.protocol.opening_domain = vec![b'B'; 33];
    });

    // One-byte seed domain: second byte is the binding flag (0 for unbound, 1 for bound).
    // With pub_bytes = 28 (7 small publics), unbound_seed_size = 1 + 37 + 28 = 66.
    // Prefix [0x52, 0] != [0x52, 2], so that is allowed; set opening to 33 bytes starting [0x52, 0].
    rej_s12(|d| {
        d.pub_types = vec![1; 7];
        d.protocol.seed_domain = vec![0x52];
        let mut o = vec![0u8; 33];
        o[0] = 0x52;
        o[1] = 0;
        d.protocol.opening_domain = o;
    });
}

/// Rule S12 accepts payments, fixtures, and all four ready-made circuit domain sets,
/// and agrees with the Lean `s12` predicate on the committed S12 vector corpus.
#[test]
fn s12_accepted_domains_and_vectors() {
    // 33-byte opening domain starting with 0x55 (payment prefix) is accepted.
    let mut d = desc(PRG, |d| {
        d.protocol.seed_domain = b"UNPROVED:R1:PRIVATE-SALTED:SEMANTIC:FEE:V2v2-f5h-a2t-gaff-b21-q21-nk1".to_vec();
        d.protocol.opening_domain = b"UNPROVED:V2:F5G:PRIVATE-SALTED:P3".to_vec();
        d.protocol.variant = 2;
    });
    let bytes = encode(&d);
    register(&bytes).unwrap();
    let dec = decode(&bytes).unwrap();
    assert_eq!(dec.protocol.seed_domain, d.protocol.seed_domain);
    assert_eq!(dec.protocol.opening_domain, d.protocol.opening_domain);
    assert_eq!(dec.protocol.variant, 2);

    // Test fixture domains (Fibonacci / Poseidon2 chain).
    d.protocol.seed_domain = b"ASPIS-STARK:TEST:SEED".to_vec();
    d.protocol.opening_domain = b"ASPIS-STARK:TEST:OPENING".to_vec();
    d.protocol.variant = 1;
    let bytes = encode(&d);
    register(&bytes).unwrap();

    // Four ready-made circuit templates (preimage=10, range_check=12, allowlist=10, claim=29 public inputs).
    for &(name, n_pub) in &[("preimage", 10usize), ("range_check", 12), ("allowlist", 10), ("claim", 29)] {
        let b = encode(&desc(PRG, |d| {
            d.pub_types = vec![1; n_pub];
            d.protocol.seed_domain = b"ASPIS-STARK:CIRCUIT:SEED".to_vec();
            d.protocol.opening_domain = b"ASPIS-STARK:CIRCUIT:OPENING".to_vec();
            d.protocol.variant = 1;
        }));
        register(&b).unwrap_or_else(|e| panic!("ready-made circuit {name} rejected: {e:?}"));
    }

    // Committed Rust-vs-Lean S12 vector corpus (`tests/vectors/s12_domains.tsv`).
    let make_tag = |len: usize, b0: u8, b1: u8| {
        let mut v = vec![0x33u8; len];
        v[0] = b0;
        v[1] = b1;
        v
    };
    let vectors: Vec<(&str, usize, Vec<u8>, Vec<u8>, bool)> = vec![
        ("default_test_domains", 1, b"aspis-stark-air test seed".to_vec(), b"aspis-stark-air test opening".to_vec(), true),
        ("payment_domains", 1, b"UNPROVED:R1:PRIVATE-SALTED:SEMANTIC:FEE:V2v2-f5h-a2t-gaff-b21-q21-nk1".to_vec(), b"UNPROVED:V2:F5G:PRIVATE-SALTED:P3".to_vec(), true),
        ("fixture_domains", 1, b"ASPIS-STARK:TEST:SEED".to_vec(), b"ASPIS-STARK:TEST:OPENING".to_vec(), true),
        ("template_preimage_domains", 10, b"ASPIS-STARK:CIRCUIT:SEED".to_vec(), b"ASPIS-STARK:CIRCUIT:OPENING".to_vec(), true),
        ("template_range_check_domains", 12, b"ASPIS-STARK:CIRCUIT:SEED".to_vec(), b"ASPIS-STARK:CIRCUIT:OPENING".to_vec(), true),
        ("template_claim_domains", 29, b"ASPIS-STARK:CIRCUIT:SEED".to_vec(), b"ASPIS-STARK:CIRCUIT:OPENING".to_vec(), true),
        ("equal_len_distinct_prefix", 1, b"AA_bound_seed_domain_25__".to_vec(), vec![b'B'; 65], true),
        ("open_33_non_parent_prefix", 1, b"aspis-stark-air test seed".to_vec(), make_tag(33, 0x55, 2), true),
        ("open_len_7_past_frames", 1, b"aspis-stark-air test seed".to_vec(), b"1234567".to_vec(), true),
        ("seed_25_non_parent_prefix", 1, vec![0x52; 25], b"aspis-stark-air test opening".to_vec(), true),
        ("seed_1byte_non_colliding", 7, vec![0x52], make_tag(33, 0x52, 1), true),
        ("seed_len_160_max", 1, vec![b'x'; 160], b"aspis-stark-air test opening".to_vec(), true),
        ("open_merkle_parent_66", 1, b"aspis-stark-air test seed".to_vec(), make_tag(33, 0x52, 2), false),
        ("open_short_len_1", 1, b"aspis-stark-air test seed".to_vec(), vec![0x41; 1], false),
        ("open_short_len_4", 1, b"aspis-stark-air test seed".to_vec(), vec![0x41; 4], false),
        ("open_frame_38", 1, b"aspis-stark-air test seed".to_vec(), b"12345".to_vec(), false),
        ("open_frame_39", 1, b"aspis-stark-air test seed".to_vec(), b"123456".to_vec(), false),
        ("open_frame_59", 1, b"aspis-stark-air test seed".to_vec(), vec![0x42; 26], false),
        ("open_frame_71", 1, b"aspis-stark-air test seed".to_vec(), vec![0x42; 38], false),
        ("open_frame_78", 1, b"aspis-stark-air test seed".to_vec(), vec![0x42; 45], false),
        ("open_frame_118", 1, b"aspis-stark-air test seed".to_vec(), vec![0x42; 85], false),
        ("open_frame_278", 1, b"aspis-stark-air test seed".to_vec(), vec![0x42; 245], false),
        ("open_c1_leaf_162", 1, b"aspis-stark-air test seed".to_vec(), make_tag(129, 0x10, 0x71), false),
        ("open_c2_leaf_194", 1, b"aspis-stark-air test seed".to_vec(), make_tag(161, 0x10, 0xf1), false),
        ("open_folded_leaf_194", 1, b"aspis-stark-air test seed".to_vec(), make_tag(161, 0x10, 0x72), false),
        ("bound_seed_frame_118", 1, vec![0x44; 45], b"aspis-stark-air test opening".to_vec(), false),
        ("unbound_seed_frame_78", 1, vec![0x44; 37], b"aspis-stark-air test opening".to_vec(), false),
        ("unbound_seed_parent_66", 1, make_tag(25, 0x52, 2), b"aspis-stark-air test opening".to_vec(), false),
        ("bound_seed_c1_leaf_162", 1, make_tag(89, 0x10, 0x71), b"aspis-stark-air test opening".to_vec(), false),
        ("bound_seed_eq_open", 1, b"AA_bound_seed_domain_25__".to_vec(), vec![b'A'; 65], false),
        ("unbound_seed_eq_open", 1, b"BB_unbound_seed_domain25_".to_vec(), vec![b'B'; 33], false),
        ("seed_1byte_unbound_eq_open", 7, vec![0x52], make_tag(33, 0x52, 0), false),
        ("seed_1byte_bound_eq_open", 1, vec![0x52], make_tag(37 + 4, 0x52, 1), false),
    ];

    let mut tsv = String::new();
    for (idx, (label, n_pub, s, o, want)) in vectors.into_iter().enumerate() {
        let cand = desc_s12(|d| {
            d.pub_types = vec![1; n_pub];
            d.protocol.seed_domain = s.clone();
            d.protocol.opening_domain = o.clone();
        });
        assert_eq!(lean_scope::s12(&cand), want, "vector {idx} ({label}) lean s12 mismatch");
        let enc = encode(&cand);
        let dec = decode(&enc).unwrap();
        assert_eq!(dec.protocol.seed_domain, s, "vector {idx} ({label}) seed decode");
        assert_eq!(dec.protocol.opening_domain, o, "vector {idx} ({label}) opening decode");
        let got = register(&enc);
        if want {
            assert!(got.is_ok(), "vector {idx} ({label}) expected Ok, got {got:?}");
        } else {
            assert_eq!(got, Err(Error::ScopeDomains), "vector {idx} ({label}) expected ScopeDomains");
            assert_eq!(validate(&enc), Err(Error::ScopeDomains), "vector {idx} ({label}) validate expected ScopeDomains");
        }
        let hex: String = enc.iter().map(|b| format!("{b:02x}")).collect();
        tsv.push_str(&format!("{idx}\t{want}\t{label}\t{hex}\n"));
    }

    let path = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("tests/vectors/s12_domains.tsv");
    if std::env::var_os("UPDATE_S12_VECTORS").is_some() {
        std::fs::create_dir_all(path.parent().unwrap()).unwrap();
        std::fs::write(&path, &tsv).unwrap();
    }
    let stored = std::fs::read_to_string(&path).expect("read s12_domains.tsv");
    assert_eq!(stored, tsv, "s12_domains.tsv out of sync");
}

fn sha(b: &[u8]) -> [u8; 32] {
    use sha2::Digest;
    sha2::Sha256::digest(b).into()
}
