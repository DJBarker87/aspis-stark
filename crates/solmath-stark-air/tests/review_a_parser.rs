//! Independent pre-release review A, Step 4 (AIR parser robustness):
//! Truncation at every byte, huge counts, deterministic random mutation loop
//! with overflow checks on, plus reproducing test for `table_view` OOB panic.
#![cfg(feature = "builder")]

use solmath_stark_air::air::{rowset_len, table_view, Error};
use solmath_stark_air::builder::*;
use solmath_stark_air::format::*;
use solmath_stark_air::{register, validate, validate_located, view};
use std::panic::catch_unwind;

struct Rng(u64);
impl Rng {
    fn next(&mut self) -> u64 {
        self.0 = self.0.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
        let mut x = self.0;
        x ^= x >> 29;
        x = x.wrapping_mul(0xbf58476d1ce4e5b9);
        x ^ (x >> 32)
    }
    fn usize(&mut self, n: usize) -> usize {
        (self.next() % n.max(1) as u64) as usize
    }
    fn u8(&mut self) -> u8 {
        self.next() as u8
    }
}

fn sample_poseidon() -> Poseidon2Params {
    Poseidon2Params {
        rc_initial: [[1u32; 24]; 4],
        rc_final: [[2u32; 24]; 4],
        rc_internal: [3u32; 22],
        shifts: [1u8; 23],
    }
}

/// Build a corpus of rich valid descriptions exercising every section and feature flag.
fn seed_corpus() -> Vec<Vec<u8>> {
    let n: u8 = 10;
    let make_base = || -> Desc {
        let mut p = Prog::new();
        let z = p.ldcols(0, 2, 0);
        let hi = p.selprod(0, 5);
        let lo = p.selprod(5, 5);
        let act = p.selsum(0, hi, lo);
        let ch = p.ldchs(0, 4);
        let h = p.ldcols(3, 2, 0);
        let lu = p.logup(0, z, hi, lo, act, &[(ch, ch + 1, h), (ch + 2, ch + 3, h + 1)]);
        let c0 = p.ldcol(0, 0);
        let l1 = p.lanes(&[LaneTerm { r: c0, sr: 7, gate: 1, gate_pub: 0 }]);
        let rs = p.rowsel(3);
        let k = p.ldk(42);
        let dt = p.dots(2, true, &[DotTerm { src: c0, br: 0, gate: 0, gate_pub: 0 }]);
        let s1 = p.sum(&[l1, rs, k, dt]);
        p.emit(s1);
        p.emit(lu);
        p.emit(lu + 1);
        let m = p.ldch(n as u16 + 5);
        let m2 = p.sqr(m);
        let na = p.sub(ONE, act);
        let c = p.fma(m2, na, m);
        let hc = p.fma(m2, h + 1, h);
        let s = p.mul(c, hc);
        p.emit_sum(s);

        let tbl = Table {
            n_p: 1,
            n_c: 1,
            nl: 5,
            n_lanes: 2,
            tag_base: 0x100,
            windows: vec![Window::Direct { start: 0, len: 1 }, Window::Direct { start: 1, len: 1 }, Window::Concat { a: 0, b: 1 }],
            entries: vec![
                Entry { side: 0, block: 0, lo: 0, tag_delta: 1, window: 2, cond: 0, cond_pub: 0 },
                Entry { side: 0, block: 1, lo: 0, tag_delta: 2, window: 0, cond: 1, cond_pub: 0 },
                Entry { side: 1, block: 0, lo: 1, tag_delta: 1, window: 2, cond: 0, cond_pub: 0 },
                Entry { side: 1, block: 2, lo: 3, tag_delta: 2, window: 0, cond: 1, cond_pub: 0 },
            ],
        };
        let rowset = RowSet { nl: 5, groups: vec![RowGroup { lo: vec![0, 1, 3], hi: vec![0, 1, 2] }] };
        let mut d = Desc {
            declared: None,
            version: VERSION_2,
            masked: false,
            active: vec![],
            runs: true,
            log_rows: n,
            n_base: 3,
            n_c2: 4,
            n_c1: 1,
            openings: vec![IDENTITY, SUCCESSOR],
            tau: (0..n / 2).collect(),
            protocol: Protocol {
                log_blowup: 13,
                queries: 21,
                query_blocks: 8,
                query_draws: 64,
                ood_points: 3,
                ood_max_attempts: 16,
                sumcheck_degree: 27,
                pre_c2: 4,
                post_c2: n + 2,
                zk: Some(7),
                zc: 5,
                theta: 4,
                slot_nodes: [347, 347, 307],
                fold_log_arity: [2, 2],
                magic: *b"ASPISAIR",
                variant: 1,
                lanes: 0,
                helpers: 0,
                links: 0,
                link_degree: 0,
                seed_domain: b"fuzz-seed".to_vec(),
                opening_domain: b"fuzz-open".to_vec(),
            },
            pub_types: vec![PUB_BIT, PUB_BASE, PUB_EXT],
            consts: vec![1, 2, 3, 4],
            poseidon: Some(sample_poseidon()),
            rowsets: vec![rowset],
            tables: vec![tbl],
            n_regs: p.next,
            program: p.instrs,
        };
        d.fill_counts();
        d
    };

    let mut out = Vec::new();
    // 1. v2 with RUNS + LANES + Poseidon2 + RowSet
    let d1 = make_base();
    let b1 = encode(&d1);
    assert!(register(&b1).is_ok());
    out.push(b1);

    // 2. v2 with PREFIX + INTERVAL + RUNS + LANES
    let mut d2 = make_base();
    d2.masked = true;
    d2.active = vec![(0, 128)];
    let b2 = encode(&d2);
    assert!(register(&b2).is_ok());
    out.push(b2);

    // 3. v2 with PREFIX + ACTIVE_RUNS + RUNS + LANES
    let mut d3 = make_base();
    d3.masked = true;
    d3.active = vec![(0, 40), (64, 96)];
    let b3 = encode(&d3);
    assert!(register(&b3).is_ok());
    out.push(b3);

    // 4. v2 with DECLARED (Pairs) + RUNS + LANES
    let mut d4 = make_base();
    let mut bnd = vec![0u16; 64];
    bnd[0] = 0x00ff;
    d4.declared = Some(DeclaredMask { positions: Positions::Pairs(vec![(0, 2, 10)]), boundary: bnd });
    let b4 = encode(&d4);
    assert!(register(&b4).is_ok());
    out.push(b4);

    // 5. v2 with DECLARED (Table)
    let mut d5 = make_base();
    d5.poseidon = None;
    let mut bnd2 = vec![0u16; 64];
    bnd2[1] = 0x0001;
    let js: Vec<u16> = (0..(10 * 28) as u16).collect();
    d5.declared = Some(DeclaredMask { positions: Positions::Table(js), boundary: bnd2 });
    let b5 = encode(&d5);
    assert!(register(&b5).is_ok());
    out.push(b5);

    out
}

fn exercise_all_parsers(bytes: &[u8]) {
    let _ = view(bytes);
    let _ = validate(bytes);
    let _ = validate_located(bytes);
    let _ = register(bytes);
    let _ = decode(bytes);
}

#[test]
fn truncation_at_every_byte_never_panics() {
    for (idx, desc) in seed_corpus().iter().enumerate() {
        for len in 0..desc.len() {
            let slice = &desc[..len];
            let res = catch_unwind(|| exercise_all_parsers(slice));
            assert!(res.is_ok(), "panic on corpus[{idx}] truncated to {len}/{}", desc.len());
            assert!(register(slice).is_err(), "truncated corpus[{idx}] at {len} must not register");
            // Also test with total_len patched to match the truncated slice length (if len >= 16).
            if len >= 16 {
                let mut patched = slice.to_vec();
                patched[12..16].copy_from_slice(&(len as u32).to_le_bytes());
                let res2 = catch_unwind(|| exercise_all_parsers(&patched));
                assert!(res2.is_ok(), "panic on length-patched corpus[{idx}] at {len}");
            }
        }
    }
}

#[test]
fn huge_counts_and_lengths_never_panic() {
    let corpus = seed_corpus();
    let base = &corpus[0];
    let air = view(base).unwrap();

    // 1. Huge total_len and huge individual section lengths.
    for off in [12usize, 16, 20, 24, 28, 32, 36, 40, 44] {
        for val in [u32::MAX, 0x8000_0000, 65537, 65536, 0] {
            let mut b = base.clone();
            b[off..off + 4].copy_from_slice(&val.to_le_bytes());
            assert!(catch_unwind(|| exercise_all_parsers(&b)).is_ok(), "off={off} val={val:#x}");
            assert!(register(&b).is_err());
        }
    }

    // 2. Huge counts inside every section (with valid outer framing).
    let huge_u16 = [u16::MAX, 0x8000, 4097, 1025, 0];
    let huge_u8 = [255u8, 128, 65, 17, 0];
    let targets: &[(usize, bool)] = &[
        (air.sec_start[SEC_SHAPE], false),         // log_rows
        (air.sec_start[SEC_SHAPE] + 1, true),      // n_base
        (air.sec_start[SEC_SHAPE] + 3, true),      // n_c2
        (air.sec_start[SEC_SHAPE] + 5, true),      // n_c1
        (air.sec_start[SEC_SHAPE] + 7, false),     // n_open
        (air.sec_start[SEC_PROTOCOL] + 41, true),  // seed_len
        (air.sec_start[SEC_PUBLIC], true),         // n_pub
        (air.sec_start[SEC_CONST], true),          // n_const
        (air.sec_start[SEC_POSEIDON], false),      // poseidon present
        (air.sec_start[SEC_ROWSETS], false),       // n_sets
        (air.sec_start[SEC_ROWSETS] + 2, false),   // n_groups
        (air.sec_start[SEC_LOGUP], false),         // n_tables
        (air.sec_start[SEC_LOGUP] + 9, false),     // n_windows
        (air.sec_start[SEC_PROGRAM], true),        // n_regs
        (air.sec_start[SEC_PROGRAM] + 2, true),    // n_instr
    ];
    for &(off, is_u16) in targets {
        if is_u16 {
            for val in huge_u16 {
                let mut b = base.clone();
                b[off..off + 2].copy_from_slice(&val.to_le_bytes());
                assert!(catch_unwind(|| exercise_all_parsers(&b)).is_ok(), "u16 off={off} val={val}");
            }
        } else {
            for val in huge_u8 {
                let mut b = base.clone();
                b[off] = val;
                assert!(catch_unwind(|| exercise_all_parsers(&b)).is_ok(), "u8 off={off} val={val}");
            }
        }
    }

    // 3. Declared mask huge group count = 255.
    let decl_base = &corpus[3];
    let dair = view(decl_base).unwrap();
    let suffix_at = dair.sec_start[SEC_SHAPE] + SHAPE_FIXED + 5 * dair.n_open as usize + (dair.log_rows / 2) as usize;
    for kind in [0u8, 1, 2, 255] {
        for groups in [0u8, 17, 255] {
            let mut b = decl_base.clone();
            b[suffix_at] = kind;
            b[suffix_at + 1] = groups;
            assert!(catch_unwind(|| exercise_all_parsers(&b)).is_ok(), "decl kind={kind} groups={groups}");
            assert!(register(&b).is_err());
        }
    }
}

#[test]
fn deterministic_random_mutation_loop_never_panics() {
    let corpus = seed_corpus();
    let mut rng = Rng(0x5245_5649_4557_4134);
    let mut iters = 0usize;

    // 15,000 deterministic mutations across the corpus (preserving and breaking lengths).
    for i in 0..15_000usize {
        let mut buf = if i % 10 == 0 {
            // Pure random bytes (length 0..300), occasionally prefixed with ASPISAIR + v1/v2 + exact total_len.
            let len = rng.usize(300);
            let mut v = vec![0u8; len];
            for x in &mut v {
                *x = rng.u8();
            }
            if len >= 48 && rng.usize(2) == 0 {
                v[0..8].copy_from_slice(&MAGIC);
                let ver: u16 = if rng.usize(2) == 0 { 1 } else { 2 };
                v[8..10].copy_from_slice(&ver.to_le_bytes());
                let fl: u16 = if ver == 1 { 0 } else { (rng.next() % 64) as u16 };
                v[10..12].copy_from_slice(&fl.to_le_bytes());
                v[12..16].copy_from_slice(&(len as u32).to_le_bytes());
            }
            v
        } else {
            let mut v = corpus[rng.usize(corpus.len())].clone();
            let k = 1 + rng.usize(6);
            for _ in 0..k {
                match rng.usize(5) {
                    0 => {
                        // Single-byte flip (bias toward body after header to penetrate deeper).
                        if !v.is_empty() {
                            let off = if v.len() <= 48 || rng.usize(4) == 0 {
                                rng.usize(v.len())
                            } else {
                                48 + rng.usize(v.len() - 48)
                            };
                            v[off] ^= 1 << rng.usize(8);
                        }
                    }
                    1 => {
                        // Overwrite 1..4 bytes with edge values (0, 1, 0xff, 0x7fff_ffff).
                        if !v.is_empty() {
                            let off = rng.usize(v.len());
                            let val = [0u8, 1, 0x7f, 0x80, 0xff][rng.usize(5)];
                            let n = (1 + rng.usize(4)).min(v.len() - off);
                            for j in 0..n {
                                v[off + j] = val;
                            }
                        }
                    }
                    2 => {
                        // Resize one section by inserting or removing 1..16 bytes and fixing directory + total_len.
                        if let Ok(air) = view(&v) {
                            let s = rng.usize(N_SECTIONS);
                            let mut secs: [Vec<u8>; N_SECTIONS] = core::array::from_fn(|j| {
                                v[air.sec_start[j]..air.sec_start[j] + air.sec_len[j]].to_vec()
                            });
                            if rng.usize(2) == 0 && !secs[s].is_empty() {
                                let cut = (1 + rng.usize(16)).min(secs[s].len());
                                let at = rng.usize(secs[s].len() - cut + 1);
                                secs[s].drain(at..at + cut);
                            } else {
                                let add = 1 + rng.usize(16);
                                let at = rng.usize(secs[s].len() + 1);
                                for _ in 0..add {
                                    secs[s].insert(at, rng.u8());
                                }
                            }
                            let ver = rd_u16(&v, 8);
                            let fl = rd_u16(&v, 10);
                            let total = PREFIX_BYTES + secs.iter().map(|x| x.len()).sum::<usize>();
                            let mut nv = Vec::with_capacity(total);
                            nv.extend_from_slice(&MAGIC);
                            nv.extend_from_slice(&ver.to_le_bytes());
                            nv.extend_from_slice(&fl.to_le_bytes());
                            nv.extend_from_slice(&(total as u32).to_le_bytes());
                            for x in &secs {
                                nv.extend_from_slice(&(x.len() as u32).to_le_bytes());
                            }
                            for x in &secs {
                                nv.extend_from_slice(x);
                            }
                            v = nv;
                        }
                    }
                    3 => {
                        // Mutate version/flags only.
                        if v.len() >= 12 {
                            let ver = [0u16, 1, 2, 3][rng.usize(4)];
                            let fl = (rng.next() % 128) as u16;
                            v[8..10].copy_from_slice(&ver.to_le_bytes());
                            v[10..12].copy_from_slice(&fl.to_le_bytes());
                        }
                    }
                    _ => {
                        // Truncate or extend raw buffer.
                        if rng.usize(2) == 0 && v.len() > 1 {
                            let nl = rng.usize(v.len());
                            v.truncate(nl);
                        } else {
                            v.push(rng.u8());
                        }
                    }
                }
            }
            v
        };

        let res = catch_unwind(|| exercise_all_parsers(&buf));
        assert!(res.is_ok(), "PANIC on AIR mutation iter {i} (len={})", buf.len());
        // Keep `buf` used cleanly.
        buf.clear();
        iters += 1;
    }
    assert_eq!(iters, 15_000);
}

#[test]
fn finding_table_view_oob_panic_and_offset_overflow() {
    // Regression test for A2: `table_view` guards `b.len() < 12` before reading the v2
    // flags word at offset 10, and both `table_view` and `rowset_len` use checked offset
    // arithmetic so `usize::MAX` offsets return `Err(Error::Truncated)` without panicking.
    let ten_bytes: [u8; 10] = [0, 0, 0, 0, 0, 0, 0, 0, 2, 0];
    let r10 = catch_unwind(|| table_view(&ten_bytes, 0));
    assert_eq!(r10.expect("no panic on 10-byte slice").unwrap_err(), Error::Truncated);

    let eleven_bytes: [u8; 11] = [0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0];
    let r11 = catch_unwind(|| table_view(&eleven_bytes, 0));
    assert_eq!(r11.expect("no panic on 11-byte slice").unwrap_err(), Error::Truncated);

    let buf = [0u8; 64];
    assert_eq!(
        catch_unwind(|| table_view(&buf, usize::MAX)).expect("no panic on usize::MAX").unwrap_err(),
        Error::Truncated
    );
    assert_eq!(
        catch_unwind(|| rowset_len(&buf, usize::MAX)).expect("no panic on usize::MAX").unwrap_err(),
        Error::Truncated
    );
}
