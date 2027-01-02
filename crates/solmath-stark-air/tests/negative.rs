//! Negative tests: every static validity rule of `AIR-FORMAT.md` section 5
//! has a description that breaks only that rule and is rejected with the
//! matching error; plus truncated, over-long and non-canonical encodings and
//! the AIR identifier.

mod common;
use solmath_stark_air::builder::*;
use solmath_stark_air::{validate, Error};
use common::p2::{EXTERNAL_FINAL_24, EXTERNAL_INITIAL_24, INTERNAL_24, INTERNAL_SHIFTS_24};
use common::*;
use sha2::{Digest, Sha256};

const N: u8 = 8;

fn poseidon() -> Poseidon2Params {
    Poseidon2Params {
        rc_initial: EXTERNAL_INITIAL_24,
        rc_final: EXTERNAL_FINAL_24,
        rc_internal: INTERNAL_24,
        shifts: INTERNAL_SHIFTS_24,
    }
}

/// A description that uses every section and every instruction.
/// Publics: 0 bit, 1 base, 2 extension. Columns: 24 state, 3 witnesses, 1 C2 helper.
fn base_uncounted() -> Desc {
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
    let dt = p.dots(
        2,
        true,
        &[
            DotTerm { src: rs, br: 0, gate: 0, gate_pub: 0 },
            DotTerm { src: se, br: pub_ref(0), gate: 1, gate_pub: 0 },
        ],
    );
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
        rowsets: vec![RowSet {
            nl: 4,
            groups: vec![
                RowGroup { lo: vec![0, 1], hi: vec![0, 2] },
                RowGroup { lo: vec![3], hi: vec![1, 2, 15] },
            ],
        }],
        tables: vec![Table {
            n_p: 1,
            n_c: 1,
            nl: 4,
            n_lanes: 4,
            tag_base: 0x4400_0000,
            windows: vec![
                Window::Direct { start: 0, len: 2 },
                Window::Direct { start: 2, len: 2 },
                Window::Concat { a: 0, b: 1 },
            ],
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

/// The base description with its counts filled and its declared degree equal to the bound.
fn base() -> Desc {
    let mut d = base_uncounted();
    d.fill_counts();
    let info = validate(&encode(&d)).expect("base description is valid");
    d.protocol.sumcheck_degree = info.degree as u8;
    d
}

fn rej(d: &Desc, want: Error) {
    assert_eq!(validate(&encode(d)).err(), Some(want));
}

fn rej_bytes(b: &[u8], want: Error) {
    assert_eq!(validate(b).err(), Some(want));
}

fn put16(b: &mut [u8], at: usize, v: u16) {
    b[at..at + 2].copy_from_slice(&v.to_le_bytes());
}
fn put32(b: &mut [u8], at: usize, v: u32) {
    b[at..at + 4].copy_from_slice(&v.to_le_bytes());
}

#[test]
fn base_is_valid_and_round_trips() {
    let d = base();
    let b = encode(&d);
    validate(&b).unwrap();
    assert_eq!(decode(&b).unwrap(), d);
    assert_eq!(encode(&decode(&b).unwrap()), b);
}

// Rule 1: framing.
#[test]
fn rule1_framing() {
    let b = encode(&base());
    let mut x = b.clone();
    x[0] ^= 1;
    rej_bytes(&x, Error::Magic);
    let mut x = b.clone();
    put16(&mut x, 8, 3);
    rej_bytes(&x, Error::Version);
    let mut x = b.clone();
    put16(&mut x, 8, 0);
    rej_bytes(&x, Error::Version);
    let mut x = b.clone();
    put16(&mut x, 10, 1);
    rej_bytes(&x, Error::Reserved);
    // Version 2 needs at least one known flag.
    let mut x = b.clone();
    put16(&mut x, 8, 2);
    rej_bytes(&x, Error::Reserved);
    let mut x = b.clone();
    put16(&mut x, 8, 2);
    put16(&mut x, 10, 8);
    rej_bytes(&x, Error::Reserved);
    let mut x = b.clone();
    put32(&mut x, 12, b.len() as u32 + 1);
    rej_bytes(&x, Error::TotalLen);
    let mut x = b.clone();
    put32(&mut x, 12, 70000);
    x.resize(70000, 0);
    rej_bytes(&x, Error::TotalLen);
    // Directory: Shape one byte longer, Protocol one byte shorter (same total).
    let mut x = b.clone();
    let sl = u32::from_le_bytes(x[16..20].try_into().unwrap());
    let pl = u32::from_le_bytes(x[20..24].try_into().unwrap());
    put32(&mut x, 16, sl + 1);
    put32(&mut x, 20, pl - 1);
    assert!(validate(&x).is_err());
    // Directory sum differs from the total length.
    let mut x = b.clone();
    let cl = u32::from_le_bytes(x[28..32].try_into().unwrap());
    put32(&mut x, 28, cl + 4);
    rej_bytes(&x, Error::Length);
}

#[test]
fn truncated_and_over_long_encodings() {
    let b = encode(&base());
    for cut in [0, 1, 15, 16, 47, 48, 60, b.len() / 2, b.len() - 1] {
        assert!(validate(&b[..cut]).is_err(), "prefix of {cut} bytes accepted");
    }
    let mut x = b.clone();
    x.push(0);
    assert!(validate(&x).is_err());
    // Over-long with total_len updated: the trailing byte belongs to no section.
    let xl = x.len() as u32;
    put32(&mut x, 12, xl);
    rej_bytes(&x, Error::Length);
    // Over-long Program section: one extra byte after the last instruction.
    let mut x = b.clone();
    x.push(0);
    let xl = x.len() as u32;
    put32(&mut x, 12, xl);
    let pg = 16 + 4 * 7;
    let l = u32::from_le_bytes(x[pg..pg + 4].try_into().unwrap());
    put32(&mut x, pg, l + 1);
    assert!(validate(&x).is_err());
}

// Rule 2: field rules of sections 3.2 to 3.9.
#[test]
fn rule2_shape() {
    for n in [6u8, 9, 22] {
        let mut d = base();
        d.log_rows = n;
        d.tau = (0..n / 2).collect();
        assert!(validate(&encode(&d)).is_err(), "log_rows {n}");
    }
    let mut d = base();
    d.log_rows = 7;
    d.tau = vec![0, 1, 2];
    rej(&d, Error::Shape);
    let mut d = base();
    d.n_c2 = 0;
    rej(&d, Error::Shape);
    let mut d = base();
    d.n_c1 = 228;
    rej(&d, Error::Shape);
    let mut d = base();
    d.openings = vec![SUCCESSOR, IDENTITY];
    rej(&d, Error::Shape);
    let mut d = base();
    d.openings = vec![IDENTITY, SUCCESSOR, SUCCESSOR];
    rej(&d, Error::Shape);
    let mut d = base();
    d.openings = vec![IDENTITY, xor(256)];
    rej(&d, Error::Shape);
    let mut d = base();
    d.openings = vec![IDENTITY, Opening { kind: 1, param: 3 }];
    rej(&d, Error::Shape);
    let mut d = base();
    d.openings = vec![IDENTITY, Opening { kind: 3, param: 0 }];
    rej(&d, Error::Shape);
    let mut d = base();
    d.openings = vec![IDENTITY, SUCCESSOR, xor(1), xor(2), xor(3)];
    rej(&d, Error::Shape);
    let mut d = base();
    d.tau = vec![0, 0, 3, 2];
    rej(&d, Error::Shape);
    let mut d = base();
    d.tau = vec![0, 1, 2, 4];
    rej(&d, Error::Shape);
}

/// The limits of verifier INTERFACE v4 are admitted at their boundary.
#[test]
fn rule2_protocol_boundaries() {
    let mut d = base();
    d.protocol.log_blowup = 20; // n + b = 28
    validate(&encode(&d)).unwrap();
    let mut d = base();
    d.protocol.pre_c2 = 46; // n_ch + n + 1 = 64
    validate(&encode(&d)).unwrap();
    let mut d = base();
    d.protocol.seed_domain = vec![7; 160];
    validate(&encode(&d)).unwrap();
}

#[test]
fn rule2_protocol() {
    let cases: Vec<(&str, Box<dyn Fn(&mut Protocol)>)> = vec![
        ("log_blowup 0", Box::new(|p| p.log_blowup = 0)),
        ("domain over 2^28", Box::new(|p| p.log_blowup = 21)),
        ("queries 0", Box::new(|p| p.queries = 0)),
        ("queries 65", Box::new(|p| {
            p.queries = 65;
            p.query_draws = 65;
            p.query_blocks = 9
        })),
        ("query_blocks 0", Box::new(|p| p.query_blocks = 0)),
        ("draws over 8 blocks", Box::new(|p| p.query_draws = 65)),
        ("draws below queries", Box::new(|p| p.query_draws = 20)),
        ("ood 0", Box::new(|p| p.ood_points = 0)),
        ("ood 5", Box::new(|p| p.ood_points = 5)),
        ("ood attempts 0", Box::new(|p| p.ood_max_attempts = 0)),
        ("sumcheck degree 1", Box::new(|p| p.sumcheck_degree = 1)),
        ("post_c2 0", Box::new(|p| {
            p.pre_c2 = 9;
            p.post_c2 = 0
        })),
        ("semantic rows over 64", Box::new(|p| p.pre_c2 = 47)),
        ("mask column out of range", Box::new(|p| p.zk = Some(28))),
        ("zerocheck point out of range", Box::new(|p| p.zc = 2)),
        ("theta out of range", Box::new(|p| p.theta = 9)),
        ("slot nodes 0", Box::new(|p| p.slot_nodes[1] = 0)),
        ("fold arity", Box::new(|p| p.fold_log_arity = [3, 2])),
        ("empty seed domain", Box::new(|p| p.seed_domain.clear())),
        ("seed domain over 160", Box::new(|p| p.seed_domain = vec![7; 161])),
        ("C1 and C2 slot sizes differ", Box::new(|p| p.slot_nodes[1] = p.slot_nodes[0] + 1)),
        ("empty opening domain", Box::new(|p| p.opening_domain.clear())),
    ];
    for (name, f) in cases {
        let mut d = base();
        f(&mut d.protocol);
        assert_eq!(validate(&encode(&d)).err(), Some(Error::Protocol), "{name}");
    }
    // zk = 0 with a nonzero mask column; zk byte 2.
    let b = encode(&base());
    let pr = 48 + u32::from_le_bytes(b[16..20].try_into().unwrap()) as usize;
    let mut x = b.clone();
    put16(&mut x, pr + 11, 3);
    rej_bytes(&x, Error::Protocol);
    let mut x = b.clone();
    x[pr + 10] = 2;
    rej_bytes(&x, Error::Protocol);
    // Domain length that overruns the section.
    let mut x = b.clone();
    put16(&mut x, pr + 41, 0x7fff);
    assert!(validate(&x).is_err());
}

#[test]
fn rule2_public_inputs_and_constants() {
    let mut d = base();
    d.pub_types = vec![1, 3, 2];
    rej(&d, Error::PublicTypes);
    let mut d = base();
    d.pub_types = vec![1, 2, 0];
    rej(&d, Error::PublicTypes);
    let mut d = base();
    d.pub_types = vec![0; 4097];
    rej(&d, Error::PublicTypes);
    let mut d = base();
    d.consts[2] = P;
    rej(&d, Error::Constant);
    let mut d = base();
    d.consts = vec![0; 4097];
    rej(&d, Error::Constant);
}

#[test]
fn rule2_poseidon() {
    let mut d = base();
    d.poseidon.as_mut().unwrap().rc_initial[1][3] = P;
    rej(&d, Error::Poseidon);
    let mut d = base();
    d.poseidon.as_mut().unwrap().rc_internal[21] = P;
    rej(&d, Error::Poseidon);
    let mut d = base();
    d.poseidon.as_mut().unwrap().shifts[4] = 33;
    rej(&d, Error::Poseidon);
    let b = encode(&base());
    let dir = |i: usize| u32::from_le_bytes(b[16 + 4 * i..20 + 4 * i].try_into().unwrap()) as usize;
    let po = 48 + dir(0) + dir(1) + dir(2) + dir(3);
    let mut x = b.clone();
    x[po] = 2;
    assert!(validate(&x).is_err());
}

#[test]
fn rule2_row_sets() {
    let muts: Vec<(&str, Box<dyn Fn(&mut RowSet)>)> = vec![
        ("nl 0 leaves 8 high bits", Box::new(|s| s.nl = 11)),
        ("no groups", Box::new(|s| s.groups.clear())),
        ("empty lo", Box::new(|s| s.groups[0].lo.clear())),
        ("lo not increasing", Box::new(|s| s.groups[0].lo = vec![1, 0])),
        ("lo out of range", Box::new(|s| s.groups[1].lo = vec![16])),
        ("empty hi", Box::new(|s| s.groups[0].hi.clear())),
        ("hi not increasing", Box::new(|s| s.groups[0].hi = vec![2, 2])),
        ("hi out of range", Box::new(|s| s.groups[1].hi = vec![16])),
        ("groups out of order", Box::new(|s| s.groups.swap(0, 1))),
        ("overlapping groups", Box::new(|s| s.groups[1].lo = vec![1, 3])),
        ("65 groups", Box::new(|s| {
            s.groups = (0..65u16).map(|h| RowGroup { lo: vec![0], hi: vec![h % 16] }).collect()
        })),
    ];
    for (name, f) in muts {
        let mut d = base();
        f(&mut d.rowsets[0]);
        assert_eq!(validate(&encode(&d)).err(), Some(Error::RowSet), "{name}");
    }
    let mut d = base();
    d.rowsets = (0..17).map(|_| d.rowsets[0].clone()).collect();
    rej(&d, Error::RowSet);
}

#[test]
fn rule2_logup_tables() {
    let muts: Vec<(&str, Box<dyn Fn(&mut Table)>)> = vec![
        ("n_p 0", Box::new(|t| t.n_p = 0)),
        ("n_c 5", Box::new(|t| t.n_c = 5)),
        ("nl 11", Box::new(|t| t.nl = 11)),
        ("n_lanes 0", Box::new(|t| t.n_lanes = 0)),
        ("n_lanes 65", Box::new(|t| t.n_lanes = 65)),
        ("tag_base not M31", Box::new(|t| t.tag_base = P)),
        ("no windows", Box::new(|t| t.windows.clear())),
        ("direct window empty", Box::new(|t| t.windows[0] = Window::Direct { start: 0, len: 0 })),
        ("direct window past lanes", Box::new(|t| t.windows[1] = Window::Direct { start: 3, len: 2 })),
        ("concat forward reference", Box::new(|t| t.windows[2] = Window::Concat { a: 0, b: 2 })),
        ("concat not adjacent", Box::new(|t| t.windows[2] = Window::Concat { a: 1, b: 0 })),
        ("no entries", Box::new(|t| t.entries.clear())),
        ("entries out of order", Box::new(|t| t.entries.swap(0, 1))),
        ("duplicate entry", Box::new(|t| t.entries[1] = t.entries[0])),
        ("side out of range", Box::new(|t| t.entries[3].side = 2)),
        ("block out of range", Box::new(|t| t.entries[3].block = 16)),
        ("lo out of range", Box::new(|t| t.entries[3].lo = 16)),
        ("tag delta 2^24", Box::new(|t| t.entries[0].tag_delta = 1 << 24)),
        ("tag overflows P", Box::new(|t| {
            t.tag_base = P - 2;
            t.entries[0].tag_delta = 3
        })),
        ("window out of range", Box::new(|t| t.entries[0].window = 3)),
        ("condition kind 3", Box::new(|t| t.entries[1].cond = 3)),
        ("cond_pub nonzero when unconditional", Box::new(|t| t.entries[0].cond_pub = 1)),
        ("condition on a base input", Box::new(|t| t.entries[1].cond_pub = 1)),
        ("condition on a missing input", Box::new(|t| t.entries[1].cond_pub = 3)),
        ("257 entries in one (side, lo) group", Box::new(|t| {
            t.nl = 0;
            t.entries = (0..257u16)
                .map(|b| Entry { side: 0, block: b, lo: 0, tag_delta: 0, window: 0, cond: 0, cond_pub: 0 })
                .collect();
            t.entries.push(Entry { side: 1, block: 0, lo: 0, tag_delta: 0, window: 0, cond: 0, cond_pub: 0 });
        })),
    ];
    for (name, f) in muts {
        let mut d = base();
        f(&mut d.tables[0]);
        d.fill_counts();
        let got = validate(&encode(&d)).err();
        assert!(got == Some(Error::LogUp), "{name}: {got:?}");
    }
    let mut d = base();
    d.tables = (0..5).map(|_| d.tables[0].clone()).collect();
    rej(&d, Error::LogUp);
}

#[test]
fn rule2_program_header() {
    let mut d = base();
    d.n_regs = 1025;
    rej(&d, Error::ProgramHeader);
    let mut d = base();
    d.program.clear();
    rej(&d, Error::ProgramHeader);
    // n_instr larger than the code holds.
    let b = encode(&base());
    let mut x = b.clone();
    let pg = b.len() - u32::from_le_bytes(b[44..48].try_into().unwrap()) as usize;
    let ni = u16::from_le_bytes(x[pg + 2..pg + 4].try_into().unwrap());
    put16(&mut x, pg + 2, ni + 1);
    rej_bytes(&x, Error::Truncated);
    put16(&mut x, pg + 2, ni - 1);
    rej_bytes(&x, Error::Length);
}

// Rule 3: unknown opcode, operands past the end.
#[test]
fn rule3_opcodes() {
    let b = encode(&base());
    let pg = b.len() - u32::from_le_bytes(b[44..48].try_into().unwrap()) as usize;
    for op in [0x00u8, 0x0D, 0x16, 0x1E, 0x26, 0xff] {
        let mut x = b.clone();
        x[pg + 4] = op;
        assert!(validate(&x).is_err(), "opcode {op:#x}");
    }
    let mut x = b.clone();
    x[pg + 4] = 0x0D;
    rej_bytes(&x, Error::Opcode);
    // The last instruction cut short (section and totals adjusted).
    let mut x = b[..b.len() - 1].to_vec();
    let xl = x.len() as u32;
    put32(&mut x, 12, xl);
    let l = u32::from_le_bytes(x[44..48].try_into().unwrap());
    put32(&mut x, 44, l - 1);
    rej_bytes(&x, Error::Truncated);
}

fn replace_first(d: &mut Desc, f: impl Fn(&Instr) -> Option<Instr>) {
    for i in d.program.iter_mut() {
        if let Some(n) = f(i) {
            *i = n;
            return;
        }
    }
    panic!("no instruction matched");
}

// Rule 4: register operands in range.
#[test]
fn rule4_register_range() {
    let mut d = base();
    let nr = d.n_regs;
    replace_first(&mut d, |i| match i {
        Instr::Add { d, a, .. } => Some(Instr::Add { d: *d, a: *a, b: nr }),
        _ => None,
    });
    rej(&d, Error::Register);
    let mut d = base();
    let nr = d.n_regs;
    replace_first(&mut d, |i| match i {
        Instr::LdCols { d: _, col, m, open } => Some(Instr::LdCols { d: nr - 2, col: *col, m: *m, open: *open }),
        _ => None,
    });
    rej(&d, Error::Register);
}

// Rule 5: registers 0 and 1 are read-only.
#[test]
fn rule5_constant_registers() {
    for r in [0u16, 1] {
        let mut d = base();
        replace_first(&mut d, |i| match i {
            Instr::Sqr { a, .. } => Some(Instr::Sqr { d: r, a: *a }),
            _ => None,
        });
        rej(&d, Error::ConstantRegister);
    }
}

// Rule 6: no read before write.
#[test]
fn rule6_read_before_write() {
    let mut d = base();
    let last = d.n_regs - 1;
    d.n_regs += 1;
    replace_first(&mut d, |i| match i {
        Instr::Sub { d, a, .. } => Some(Instr::Sub { d: *d, a: *a, b: last + 1 }),
        _ => None,
    });
    rej(&d, Error::Undefined);
    // Reading a register that is written only later.
    let mut d = base();
    replace_first(&mut d, |i| match i {
        Instr::Pos2 { d, z, s, x, u, loc, rate, .. } => Some(Instr::Pos2 { d: *d, z: *z, s: *s, x: *x, u: *u, blk: d + 20, loc: *loc, rate: *rate }),
        _ => None,
    });
    rej(&d, Error::Undefined);
}

// Rule 7: multi-output blocks disjoint from their inputs.
#[test]
fn rule7_aliasing() {
    let mut d = base();
    replace_first(&mut d, |i| match i {
        Instr::Pos2 { d, s, x, u, blk, loc, rate, .. } => Some(Instr::Pos2 { d: *d, z: *d, s: *s, x: *x, u: *u, blk: *blk, loc: *loc, rate: *rate }),
        _ => None,
    });
    // `z` becomes the (not yet written) output block: rule 6 or 7.
    assert!(validate(&encode(&d)).is_err());
    let mut d = base();
    replace_first(&mut d, |i| match i {
        Instr::LogUp { tbl, z, hi, lo, act, lch, .. } => Some(Instr::LogUp { d: *z, tbl: *tbl, z: *z, hi: *hi, lo: *lo, act: *act, lch: lch.clone() }),
        _ => None,
    });
    rej(&d, Error::Alias);
    let mut d = base();
    replace_first(&mut d, |i| match i {
        Instr::Dots { k, flags, t, .. } => Some(Instr::Dots { d: t[0].src, k: *k, flags: *flags, t: t.clone() }),
        _ => None,
    });
    rej(&d, Error::Alias);
}

// Rule 8: column, opening, challenge, public, set, table, constant and row indices.
#[test]
fn rule8_indices() {
    let muts: Vec<(&str, Box<dyn Fn(&Instr) -> Option<Instr>>)> = vec![
        ("column", Box::new(|i| match i { Instr::LdCol { d, open, .. } => Some(Instr::LdCol { d: *d, col: 28, open: *open }), _ => None })),
        ("column block", Box::new(|i| match i { Instr::LdCols { d, open, m: 3, .. } => Some(Instr::LdCols { d: *d, col: 26, m: 3, open: *open }), _ => None })),
        ("opening", Box::new(|i| match i { Instr::LdCol { d, col, .. } => Some(Instr::LdCol { d: *d, col: *col, open: 2 }), _ => None })),
        ("challenge", Box::new(|i| match i { Instr::LdCh { d, .. } => Some(Instr::LdCh { d: *d, i: 9 }), _ => None })),
        ("challenge block", Box::new(|i| match i { Instr::LdChs { d, .. } => Some(Instr::LdChs { d: *d, i: 8, m: 2 }), _ => None })),
        ("public", Box::new(|i| match i { Instr::LdPub { d, p: 1 } => Some(Instr::LdPub { d: *d, p: 3 }), _ => None })),
        ("MULP on an extension input", Box::new(|i| match i { Instr::MulP { d, a, .. } => Some(Instr::MulP { d: *d, a: *a, p: 2 }), _ => None })),
        ("SEL on a base input", Box::new(|i| match i { Instr::Sel { d, a, b, .. } => Some(Instr::Sel { d: *d, p: 1, a: *a, b: *b }), _ => None })),
        ("row set", Box::new(|i| match i { Instr::SelSum { d, hi, lo, .. } => Some(Instr::SelSum { d: *d, set: 1, hi: *hi, lo: *lo }), _ => None })),
        ("table", Box::new(|i| match i { Instr::LogUp { d, z, hi, lo, act, lch, .. } => Some(Instr::LogUp { d: *d, tbl: 1, z: *z, hi: *hi, lo: *lo, act: *act, lch: lch.clone() }), _ => None })),
        ("row", Box::new(|i| match i { Instr::RowSel { d, .. } => Some(Instr::RowSel { d: *d, row: 256 }), _ => None })),
        ("constant block", Box::new(|i| match i {
            Instr::Dots { d, k, flags, t } => {
                let mut t = t.clone();
                t[0].br = 3;
                Some(Instr::Dots { d: *d, k: *k, flags: *flags, t })
            }
            _ => None,
        })),
        ("dot gate on a base input", Box::new(|i| match i {
            Instr::Dots { d, k, flags, t } => {
                let mut t = t.clone();
                t[1].gate_pub = 1;
                Some(Instr::Dots { d: *d, k: *k, flags: *flags, t })
            }
            _ => None,
        })),
    ];
    for (name, f) in muts {
        let mut d = base();
        replace_first(&mut d, |i| f(i));
        assert_eq!(validate(&encode(&d)).err(), Some(Error::Index), "{name}");
    }
}

#[test]
fn rule8_operands() {
    let muts: Vec<(&str, Box<dyn Fn(&Instr) -> Option<Instr>>)> = vec![
        ("MULC constant", Box::new(|i| match i { Instr::MulC { d, a, .. } => Some(Instr::MulC { d: *d, a: *a, k: P }), _ => None })),
        ("LDK constant", Box::new(|i| match i { Instr::LdK { d, .. } => Some(Instr::LdK { d: *d, k: P }), _ => None })),
        ("LINC constant", Box::new(|i| match i {
            Instr::Linc { d, t } => {
                let mut t = t.clone();
                t[1].1 = P;
                Some(Instr::Linc { d: *d, t })
            }
            _ => None,
        })),
        ("empty SUM", Box::new(|i| match i { Instr::Sum { d, .. } => Some(Instr::Sum { d: *d, r: vec![] }), _ => None })),
        ("DOTS k 0", Box::new(|i| match i { Instr::Dots { d, flags, t, .. } => Some(Instr::Dots { d: *d, k: 0, flags: *flags, t: t.clone() }), _ => None })),
        ("DOTS flags 2", Box::new(|i| match i { Instr::Dots { d, k, t, .. } => Some(Instr::Dots { d: *d, k: *k, flags: 2, t: t.clone() }), _ => None })),
        ("DOTS gate 3", Box::new(|i| match i {
            Instr::Dots { d, k, flags, t } => {
                let mut t = t.clone();
                t[1].gate = 3;
                Some(Instr::Dots { d: *d, k: *k, flags: *flags, t })
            }
            _ => None,
        })),
        ("POS2 rate 25", Box::new(|i| match i {
            Instr::Pos2 { d, z, s, x, u, blk, loc, .. } => Some(Instr::Pos2 { d: *d, z: *z, s: *s, x: *x, u: *u, blk: *blk, loc: *loc, rate: 25 }),
            _ => None,
        })),
        ("LOGUP k 0", Box::new(|i| match i { Instr::LogUp { d, tbl, z, hi, lo, act, .. } => Some(Instr::LogUp { d: *d, tbl: *tbl, z: *z, hi: *hi, lo: *lo, act: *act, lch: vec![] }), _ => None })),
        ("selector bits past n", Box::new(|i| match i { Instr::SelProd { d, first: 4, .. } => Some(Instr::SelProd { d: *d, first: 5, len: 4 }), _ => None })),
        ("SELPROD len 0", Box::new(|i| match i { Instr::SelProd { d, first: 4, .. } => Some(Instr::SelProd { d: *d, first: 4, len: 0 }), _ => None })),
    ];
    for (name, f) in muts {
        let mut d = base();
        replace_first(&mut d, |i| f(i));
        let got = validate(&encode(&d)).err();
        assert!(matches!(got, Some(Error::Operand) | Some(Error::Index)), "{name}: {got:?}");
    }
}

// Rule 9: POS2 needs the Poseidon2 section.
#[test]
fn rule9_pos2_without_parameters() {
    let mut d = base();
    d.poseidon = None;
    rej(&d, Error::NoPoseidon);
}

// Rule 10: emit counts.
#[test]
fn rule10_emit_counts() {
    let mut d = base();
    d.program.retain(|i| !matches!(i, Instr::Emit { .. }));
    d.fill_counts();
    rej(&d, Error::EmitCount);
    let mut d = base();
    let a = match d.program.iter().find(|i| matches!(i, Instr::Emit { .. })) { Some(Instr::Emit { a }) => *a, _ => unreachable!() };
    for _ in 0..1023 {
        d.program.push(Instr::Emit { a });
    }
    d.fill_counts();
    rej(&d, Error::EmitCount);
    let mut d = base();
    for _ in 0..64 {
        d.program.push(Instr::EmitSum { a });
    }
    rej(&d, Error::EmitCount);
}

// Rule 11: declared sumcheck degree below the bound.
#[test]
fn rule11_degree() {
    let mut d = base();
    d.protocol.sumcheck_degree -= 1;
    rej(&d, Error::Degree);
}

// Rule 12: CU ceiling.
#[test]
fn rule12_ceiling() {
    let mut d = base();
    let pos = d.program.iter().position(|i| matches!(i, Instr::Pos2 { .. })).unwrap();
    let ins = d.program[pos].clone();
    // Each repeat rewrites the same outputs; fifteen Poseidon2 blocks exceed 1.4M CU.
    for _ in 0..15 {
        d.program.insert(pos, ins.clone());
    }
    rej(&d, Error::Ceiling);
}

// Rule 13: declared soundness counts.
#[test]
fn rule13_counts() {
    let cases: Vec<(&str, Box<dyn Fn(&mut Protocol)>)> = vec![
        ("lanes", Box::new(|p| p.lanes += 1)),
        ("helpers", Box::new(|p| p.helpers -= 1)),
        ("links", Box::new(|p| p.links += 1)),
        ("link degree", Box::new(|p| p.link_degree = 5)),
    ];
    for (name, f) in cases {
        let mut d = base();
        f(&mut d.protocol);
        assert_eq!(validate(&encode(&d)).err(), Some(Error::Counts), "{name}");
    }
    let d = base();
    assert_eq!((d.protocol.lanes, d.protocol.helpers, d.protocol.links, d.protocol.link_degree), (2, 2, 2, 4));
}

// Section 8: canonical encodings only.
#[test]
fn non_canonical_encodings() {
    let b = encode(&base());
    // A base-typed public declared with a nonzero high byte in a u16 count is a length change;
    // instead, try every single-byte change and check that no accepted variant decodes to
    // a different byte string.
    let mut accepted = 0usize;
    for i in 0..b.len() {
        for delta in [1u8, 0x80] {
            let mut x = b.clone();
            x[i] ^= delta;
            if validate(&x).is_ok() {
                accepted += 1;
                let back = encode(&decode(&x).unwrap());
                assert_eq!(back, x, "byte {i} gives a non-canonical accepted encoding");
            }
        }
    }
    assert!(accepted > 0);
    // Non-canonical field: an M31 equal to P in the constants.
    let mut d = base();
    d.consts[0] = P;
    rej(&d, Error::Constant);
}

#[test]
fn air_id_changes_with_one_byte() {
    let b = encode(&base());
    let id = Sha256::digest(&b);
    // Change one round constant (still valid): a different description, a different id.
    let mut d = base();
    d.poseidon.as_mut().unwrap().rc_final[0][0] ^= 1;
    let b2 = encode(&d);
    validate(&b2).unwrap();
    assert_eq!(b.len(), b2.len());
    assert_eq!(b.iter().zip(&b2).filter(|(x, y)| x != y).count(), 1);
    assert_ne!(Sha256::digest(&b2), id);
}

/// Version-2 flags have one meaning each: `FLAG_LANES` exactly when the
/// program has a `LANES`; tables may be run-encoded or not, independently.
#[test]
fn v2_flag_canonicality() {
    use solmath_stark_air::format::*;
    let mut d = base();
    d.version = 2;
    d.runs = true;
    let b = encode(&d);
    assert_eq!(u16::from_le_bytes([b[10], b[11]]), FLAG_RUNS);
    validate(&b).unwrap();
    let mut x = b.clone();
    put16(&mut x, 10, FLAG_RUNS | FLAG_LANES);
    rej_bytes(&x, Error::Reserved);
    // LANES with entry-encoded tables.
    let mut e = base();
    e.version = 2;
    let lane = e.n_regs;
    e.program.insert(0, Instr::Lanes { d: lane, t: vec![LaneTerm { r: 1, sr: 3, gate: 0, gate_pub: 0 }] });
    e.n_regs += 1;
    let b = encode(&e);
    assert_eq!(u16::from_le_bytes([b[10], b[11]]), FLAG_LANES);
    validate(&b).unwrap();
    assert_eq!(decode(&b).unwrap(), e);
}
