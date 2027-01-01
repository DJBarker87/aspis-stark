//! Registration rules of the proved scope (`AIR-FORMAT.md` section 5.1):
//! each of S1 to S5 and rule 14 has a description that `validate` accepts
//! and `register` rejects with the rule's error. S6 adds no check beyond
//! rules 11 and 13, and S7 follows from the format's entry bound.

mod common;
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
}

const PRG: Prg = Prg { z_col: 0, z_open: 0, h_col: 3, swap: false, k: 2, n_logup: 1, emit_both: true };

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

/// Columns: 3 base, 2 C2 helpers, 1 C1 mask column. Challenges: copy pairs
/// 0..4, theta 4, zerocheck point 5..15, mu 15, eta 16.
fn desc(g: Prg, f: impl Fn(&mut Desc)) -> Desc {
    let mut p = Prog::new();
    let z = p.ldcols(g.z_col, 2, g.z_open);
    let hi = p.selprod(0, 5);
    let lo = p.selprod(5, 5);
    let ch = p.ldchs(0, 4);
    let h = p.ldcols(g.h_col, 2, 0);
    let mut reps = vec![(ch, ch + 1, h), (ch + 2, ch + 3, h + 1)];
    reps.truncate(g.k);
    if g.swap {
        reps[0] = (ch + 1, ch, h);
    }
    for _ in 0..g.n_logup {
        let lg = p.logup(0, z, hi, lo, ONE, &reps);
        p.emit(lg);
        if g.emit_both && g.k > 1 {
            p.emit(lg + 1);
        } else {
            let other = p.add(h, h);
            p.emit(other);
        }
    }
    p.emit_sum(h);
    p.emit_sum(h + 1);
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
        rowsets: vec![],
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
