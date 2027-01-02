//! Valid descriptions used by the description tests: one that uses every section and
//! instruction, one in the registration scope with a copy table, and the demo circuits.
#![allow(dead_code)]

use solmath_stark_air::builder::*;
use solmath_stark_prover::poseidon24::{FINAL, INITIAL, INTERNAL, SHIFTS};

pub const N: u8 = 8;

pub fn poseidon() -> Poseidon2Params {
    Poseidon2Params { rc_initial: INITIAL, rc_final: FINAL, rc_internal: INTERNAL, shifts: SHIFTS }
}

pub fn plain_protocol(log_rows: u8, sumcheck_degree: u8) -> Protocol {
    Protocol {
        log_blowup: 13,
        queries: 21,
        query_blocks: 8,
        query_draws: 64,
        ood_points: 3,
        ood_max_attempts: 16,
        sumcheck_degree,
        pre_c2: 0,
        post_c2: log_rows + 1,
        zk: None,
        zc: 0,
        theta: log_rows as u16,
        slot_nodes: [347, 347, 307],
        fold_log_arity: [2, 2],
        magic: *b"ASPISAIR",
        variant: 1,
        lanes: 0,
        helpers: 0,
        links: 0,
        link_degree: 0,
        seed_domain: b"explain test seed".to_vec(),
        opening_domain: b"explain test opening".to_vec(),
    }
}

/// Uses every section and every instruction (publics: 0 bit, 1 base, 2 extension).
pub fn all_uncounted() -> Desc {
    let mut p = Prog::new();
    let z = p.ldcols(0, 24, 0);
    let u = p.ldcols(24, 3, 0);
    let s = p.ldcols(0, 24, 1);
    let h = p.ldcol(27, 0);
    let hi = p.selprod(0, 4);
    let lo = p.selprod(4, 4);
    let pos = p.pos2(z, s, z, u, ONE, lo, 14);
    let act = p.selsum(0, hi, lo);
    let lc = p.ldchs(0, 2);
    let lg = p.logup(0, z, hi, lo, act, &[(lc, lc + 1, h)]);
    let a = p.add(z, s);
    let b = p.sub(a, u);
    let c = p.mul(b, a);
    let d = p.sqr(c);
    let e = p.mulc(d, 7);
    let f = p.addc(e, 9);
    let g = p.fma(f, a, b);
    let q = p.sqsub(g);
    let pk = p.pack4([q, a, b, c]);
    let pm = p.pma(pk, d, [e, f, g, q]);
    let sm = p.sum(&[pm, pos, pos + 6]);
    let li = p.linc(&[(sm, 3), (lg, 5)]);
    let pb = p.ldpub(1);
    let pe = p.ldpub(2);
    let ch = p.ldch(3);
    let k = p.ldk(11);
    let mp = p.mulp(li, 1);
    let se = p.sel(0, mp, k);
    let rs = p.rowsel(5);
    let dt = p.dots(2, true, &[DotTerm { src: rs, br: 0, gate: 0, gate_pub: 0 }, DotTerm { src: se, br: pub_ref(0), gate: 1, gate_pub: 0 }]);
    let x = p.sum(&[dt, dt + 1, dt + 2, pb, pe, ch]);
    let y = p.mul(x, act);
    p.emit(y);
    p.emit(lg);
    let hs = p.mul(h, ch);
    p.emit_sum(hs);
    Desc {
        version: 1,
        masked: false,
        declared: None,
        active: vec![],
        runs: false,
        log_rows: N,
        n_base: 27,
        n_c2: 1,
        n_c1: 0,
        openings: vec![IDENTITY, SUCCESSOR],
        tau: vec![1, 0, 3, 2],
        protocol: plain_protocol(N, 255),
        pub_types: vec![1, 0, 2],
        consts: vec![1, 2, 3, 4],
        poseidon: Some(poseidon()),
        rowsets: vec![RowSet { nl: 4, groups: vec![RowGroup { lo: vec![0, 1], hi: vec![0, 2] }, RowGroup { lo: vec![3], hi: vec![1, 2, 15] }] }],
        tables: vec![Table {
            n_p: 1,
            n_c: 1,
            nl: 4,
            n_lanes: 4,
            tag_base: 0x4400_0000,
            windows: vec![Window::Direct { start: 0, len: 2 }, Window::Direct { start: 2, len: 2 }, Window::Concat { a: 0, b: 1 }],
            entries: vec![
                Entry { side: 0, block: 0, lo: 0, tag_delta: 1, window: 2, cond: 0, cond_pub: 0 },
                Entry { side: 0, block: 3, lo: 0, tag_delta: 2, window: 0, cond: 1, cond_pub: 0 },
                Entry { side: 1, block: 1, lo: 4, tag_delta: 1, window: 2, cond: 0, cond_pub: 0 },
                Entry { side: 1, block: 2, lo: 7, tag_delta: 2, window: 0, cond: 2, cond_pub: 0 },
            ],
        }],
        n_regs: p.next,
        program: p.instrs,
    }
}

/// [`all_uncounted`] with its counts filled and its degree equal to the bound.
pub fn all() -> Desc {
    let mut d = all_uncounted();
    d.fill_counts();
    let info = solmath_stark_air::validate(&encode(&d)).expect("valid");
    d.protocol.sumcheck_degree = info.degree as u8;
    d
}

pub const SN: u8 = 10;

/// Knobs of the registration-scope description.
#[derive(Clone, Copy)]
pub struct Prg {
    pub z_col: u16,
    pub z_open: u8,
    pub h_col: u16,
    pub swap: bool,
    pub k: usize,
    pub n_logup: usize,
    pub emit_both: bool,
}

pub const PRG: Prg = Prg { z_col: 0, z_open: 0, h_col: 3, swap: false, k: 2, n_logup: 1, emit_both: true };

pub fn table() -> Table {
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

/// Registration-scope description: 3 base, 2 C2 helpers, 1 C1 mask column; copy pairs at
/// challenges 0..4, theta 4, zerocheck point 5..15.
pub fn scoped(g: Prg, f: impl Fn(&mut Desc)) -> Desc {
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
    // S9 LogUp helper tail: LDCH m(n+5); SQR m2 m; SUB na 1 act; FMA c m2 na m; FMA hc m2 h2 h1; MUL s c hc; EMITSUM s.
    let m = p.ldch((SN + 5) as u16);
    let m2 = p.sqr(m);
    let na = p.sub(ONE, ONE);
    let c = p.fma(m2, na, m);
    let hc = p.fma(m2, h + 1, h);
    let s = p.mul(c, hc);
    p.emit_sum(s);
    let mut protocol = plain_protocol(SN, 255);
    protocol.pre_c2 = 4;
    protocol.post_c2 = SN + 2;
    protocol.zk = Some(5);
    protocol.zc = 5;
    protocol.theta = 4;
    let mut d = Desc {
        version: 1,
        masked: false,
        declared: None,
        active: vec![],
        runs: false,
        log_rows: SN,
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
    let info = solmath_stark_air::validate(&encode(&d)).expect("valid AIR");
    d.protocol.sumcheck_degree = info.degree as u8;
    d
}

/// Every valid description the tests start from, encoded (both v1 and v2).
pub fn corpus() -> Vec<(String, Vec<u8>)> {
    use solmath_stark_prover::demo::{chain_air_tight, fib_air, masked_fib};
    let mut v2_runs_lanes = scoped(PRG, |_| {});
    v2_runs_lanes.version = 2;
    v2_runs_lanes.runs = true;
    // Also include a LANES instruction in a v2 corpus entry.
    let mut p = Prog::new();
    let z = p.ldcols(0, 2, 0);
    let ln = p.lanes(&[LaneTerm { r: z, sr: 1, gate: 0, gate_pub: 0 }, LaneTerm { r: z + 1, sr: 2, gate: 0, gate_pub: 0 }]);
    let hi = p.selprod(0, 5);
    let lo = p.selprod(5, 5);
    let ch = p.ldchs(0, 4);
    let h = p.ldcols(3, 2, 0);
    let lg = p.logup(0, z, hi, lo, ONE, &[(ch, ch + 1, h), (ch + 2, ch + 3, h + 1)]);
    p.emit(ln);
    p.emit(lg);
    p.emit(lg + 1);
    let m = p.ldch((SN + 5) as u16);
    let m2 = p.sqr(m);
    let na = p.sub(ONE, ONE);
    let c = p.fma(m2, na, m);
    let hc = p.fma(m2, h + 1, h);
    let s = p.mul(c, hc);
    p.emit_sum(s);
    v2_runs_lanes.n_regs = p.next;
    v2_runs_lanes.program = p.instrs;
    v2_runs_lanes.fill_counts();
    v2_runs_lanes.protocol.sumcheck_degree = solmath_stark_air::validate(&encode(&v2_runs_lanes)).expect("v2 valid").degree as u8;
    vec![
        ("all".into(), encode(&all())),
        ("scoped".into(), encode(&scoped(PRG, |_| {}))),
        ("v2-lanes-runs".into(), encode(&v2_runs_lanes)),
        ("v2-masked-fib".into(), encode(&masked_fib(10, 13, 21))),
        ("fib-n12-b13".into(), encode(&fib_air(12, 13, 21, true))),
        ("fib-n8-nozk".into(), encode(&fib_air(8, 8, 20, false))),
        ("chain-n10-b14".into(), encode(&chain_air_tight(10, 14, 21, true))),
    ]
}
