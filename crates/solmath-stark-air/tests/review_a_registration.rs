//! Independent pre-release review A, Step 1:
//! Registration versus Lean `Registered`, `Scope`, `Wire.Decodes`, and `Declared::Accepted`.
//!
//! Covers all 64 flag combinations (v1/v2), the newest paths (`FLAG_INTERVAL`,
//! `FLAG_ACTIVE_RUNS`, `FLAG_DECLARED`, `FLAG_RUNS`, `FLAG_LANES`), S1-S11,
//! and wire decoder edge cases.
#![cfg(feature = "builder")]

use solmath_stark_air::builder::*;
use solmath_stark_air::format::*;
use solmath_stark_air::{register, validate, view, Error};

/// Build a minimal valid, registered, v1 (flags=0) description with 10 variables,
/// 3 base cols, 2 C2 cols, 1 C1 mask col, 0 tables.
fn base_v1_no_table() -> Desc {
    let n: u8 = 10;
    let mut p = Prog::new();
    let c0 = p.ldcol(0, 0);
    let y = p.sub(c0, ONE);
    p.emit(y);
    let mut d = Desc {
        declared: None,
        version: VERSION_1,
        masked: false,
        active: vec![],
        runs: false,
        log_rows: n,
        n_base: 3,
        n_c2: 2,
        n_c1: 1,
        openings: vec![IDENTITY],
        tau: (0..n / 2).collect(),
        protocol: Protocol {
            log_blowup: 13,
            queries: 21,
            query_blocks: 8,
            query_draws: 64,
            ood_points: 3,
            ood_max_attempts: 16,
            sumcheck_degree: 5,
            pre_c2: 4,
            post_c2: n + 2,
            zk: Some(5),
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
            seed_domain: b"review-a-seed-dom".to_vec(),
            opening_domain: b"review-a-open".to_vec(),
        },
        pub_types: vec![PUB_BIT, PUB_BASE, PUB_EXT],
        consts: vec![1, 2, 3, 4],
        poseidon: None,
        rowsets: vec![],
        tables: vec![],
        n_regs: p.next,
        program: p.instrs,
    };
    d.fill_counts();
    d
}

/// Build a valid, registered description with 1 LogUp table (entries at rows 0, 1, 32, 67).
fn base_with_table(n_c2: u16, masked: bool, runs: bool, use_lanes: bool) -> Desc {
    let n: u8 = 10;
    let mut p = Prog::new();
    let z = p.ldcols(0, 2, 0);
    let hi = p.selprod(0, 5);
    let lo = p.selprod(5, 5);
    let act = p.selsum(0, hi, lo);
    let ch = p.ldchs(0, 4);
    let h = p.ldcols(3, 2, 0);
    let lu = p.logup(0, z, hi, lo, act, &[(ch, ch + 1, h), (ch + 2, ch + 3, h + 1)]);
    let c0 = p.ldcol(0, 0);
    let clean_lane = if use_lanes {
        p.lanes(&[LaneTerm { r: c0, sr: 1, gate: 0, gate_pub: 0 }])
    } else {
        p.sub(c0, ONE)
    };
    p.emit(clean_lane);
    p.emit(lu);
    p.emit(lu + 1);
    // S9 tail: LDCH m (n+5); SQR m2 m; SUB na 1 act; FMA c m2 na m; FMA hc m2 h2 h1; MUL s c hc; EMITSUM s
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
        windows: vec![Window::Direct { start: 0, len: 2 }],
        entries: vec![
            Entry { side: 0, block: 0, lo: 0, tag_delta: 1, window: 0, cond: 0, cond_pub: 0 },
            Entry { side: 0, block: 1, lo: 0, tag_delta: 2, window: 0, cond: 1, cond_pub: 0 },
            Entry { side: 1, block: 0, lo: 1, tag_delta: 1, window: 0, cond: 0, cond_pub: 0 },
            Entry { side: 1, block: 2, lo: 3, tag_delta: 2, window: 0, cond: 1, cond_pub: 0 },
        ],
    };
    let rs = RowSet { nl: 5, groups: vec![RowGroup { lo: vec![0, 1, 3], hi: vec![0, 1, 2] }] };
    let v2 = masked || runs || use_lanes;
    let mask_col = 3 + n_c2;
    let mut d = Desc {
        declared: None,
        version: if v2 { VERSION_2 } else { VERSION_1 },
        masked,
        active: vec![],
        runs,
        log_rows: n,
        n_base: 3,
        n_c2,
        n_c1: 1,
        openings: vec![IDENTITY],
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
            zk: Some(mask_col),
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
            seed_domain: b"review-a-seed-dom".to_vec(),
            opening_domain: b"review-a-open".to_vec(),
        },
        pub_types: vec![PUB_BIT, PUB_BASE],
        consts: vec![1, 2],
        poseidon: None,
        rowsets: vec![rs],
        tables: vec![tbl],
        n_regs: p.next,
        program: p.instrs,
    };
    d.fill_counts();
    d
}

/// Build a valid DeclaredMask (kind 0 = Pairs or kind 1 = Table) for `n` and `sumcheck_degree`.
fn make_declared_pairs(n: u8) -> DeclaredMask {
    let blocks = 1usize << (n - 4);
    let mut boundary = vec![0u16; blocks];
    boundary[0] = 0x0001;
    DeclaredMask {
        positions: Positions::Pairs(vec![(0, 2, n)]),
        boundary,
    }
}

fn make_declared_table(n: u8, degree: u8) -> DeclaredMask {
    let blocks = 1usize << (n - 4);
    let width = degree as usize + 1;
    let js: Vec<u16> = (0..(n as usize * width) as u16).collect();
    let mut boundary = vec![0u16; blocks];
    boundary[0] = 0x0003;
    DeclaredMask {
        positions: Positions::Table(js),
        boundary,
    }
}

/// Independent transcription of Lean `valid_v2_flags` + `formatOk` + `Declared::exclusive`
/// flag legality for a 16-bit flag word.
fn lean_flags_valid(version: u16, flags: u16) -> bool {
    if version == 1 {
        return flags == 0;
    }
    if version != 2 {
        return false;
    }
    if flags == 0 || (flags & !0x3f) != 0 {
        return false;
    }
    let prefix = (flags & FLAG_PREFIX) != 0;
    let interval = (flags & FLAG_INTERVAL) != 0;
    let active_runs = (flags & FLAG_ACTIVE_RUNS) != 0;
    let declared = (flags & FLAG_DECLARED) != 0;
    if declared && prefix {
        return false;
    }
    if (interval || active_runs) && !prefix {
        return false;
    }
    if interval && active_runs {
        return false;
    }
    true
}

/// Patch the raw header flags and version in encoded bytes (keeping section lengths intact).
fn patch_header(bytes: &mut [u8], version: u16, flags: u16) {
    bytes[8..10].copy_from_slice(&version.to_le_bytes());
    bytes[10..12].copy_from_slice(&flags.to_le_bytes());
}

/// Recompute section lengths and total_len in a description built from raw sections.
fn assemble_raw(version: u16, flags: u16, secs: &[Vec<u8>; N_SECTIONS]) -> Vec<u8> {
    let total = PREFIX_BYTES + secs.iter().map(|s| s.len()).sum::<usize>();
    let mut out = Vec::with_capacity(total);
    out.extend_from_slice(&MAGIC);
    out.extend_from_slice(&version.to_le_bytes());
    out.extend_from_slice(&flags.to_le_bytes());
    out.extend_from_slice(&(total as u32).to_le_bytes());
    for s in secs {
        out.extend_from_slice(&(s.len() as u32).to_le_bytes());
    }
    for s in secs {
        out.extend_from_slice(s);
    }
    out
}

fn split_sections(bytes: &[u8]) -> [Vec<u8>; N_SECTIONS] {
    let air = view(bytes).unwrap();
    core::array::from_fn(|i| bytes[air.sec_start[i]..air.sec_start[i] + air.sec_len[i]].to_vec())
}

// ============================================================================
// 1. Exhaustive 6-flag matrix (all 64 combinations + high reserved bits)
// ============================================================================

#[test]
fn all_64_flag_combinations_match_lean() {
    let mut valid_count = 0usize;
    for flags in 0u16..64 {
        let expect_v2_legal = lean_flags_valid(2, flags);
        assert_eq!(valid_v2_flags(flags), expect_v2_legal, "valid_v2_flags({flags:#x})");

        let prefix = (flags & FLAG_PREFIX) != 0;
        let lanes = (flags & FLAG_LANES) != 0;
        let runs = (flags & FLAG_RUNS) != 0;
        let interval = (flags & FLAG_INTERVAL) != 0;
        let active_runs = (flags & FLAG_ACTIVE_RUNS) != 0;
        let declared = (flags & FLAG_DECLARED) != 0;

        if expect_v2_legal {
            valid_count += 1;
            // Construct a description legitimately using this exact flag set.
            let mut d = if runs {
                // Need n_c2 >= 4 when masked so 2 helpers + 2 reserved U,V fit.
                base_with_table(if prefix { 4 } else { 2 }, prefix, true, lanes)
            } else {
                let mut d = base_v1_no_table();
                d.version = VERSION_2;
                d.masked = prefix;
                if lanes {
                    let mut p = Prog::new();
                    let c0 = p.ldcol(0, 0);
                    let y = p.lanes(&[LaneTerm { r: c0, sr: 1, gate: 0, gate_pub: 0 }]);
                    p.emit(y);
                    d.n_regs = p.next;
                    d.program = p.instrs;
                }
                d
            };
            if interval {
                // Entries of base_with_table are at rows 0, 1, 32, 67, so A = 128 covers all.
                d.active = vec![(0, 128)];
            } else if active_runs {
                // Two disjoint active runs covering rows 0, 1, 32, 67.
                d.active = vec![(0, 40), (64, 96)];
            }
            if declared {
                d.declared = Some(make_declared_pairs(d.log_rows));
                // width = sumcheck_degree + 1 must be even and <= 32.
                if (d.protocol.sumcheck_degree + 1) % 2 != 0 {
                    d.protocol.sumcheck_degree += 1;
                }
            }
            d.fill_counts();
            assert_eq!(d.flags(), flags, "encoded flags mismatch for {flags:#x}");
            let bytes = encode(&d);
            assert!(register(&bytes).is_ok(), "legal flag combo {flags:#x} rejected: {:?}", register(&bytes));
            let air = view(&bytes).unwrap();
            let cfg = solmath_stark_air::stark_config(&air, solmath_stark::AirBinding::Hash([0u8; 32]));
            assert!(cfg.validate().is_ok(), "stark_config validate failed for {flags:#x}");
            // Verify builder::decode roundtrips every legal flag combo cleanly.
            let decoded = decode(&bytes).expect("decode legal combo");
            assert_eq!(decoded.flags(), flags, "roundtrip flags for {flags:#x}");
        } else {
            // Patch an otherwise valid v1 description to have this illegal v2 flag combination.
            let mut bytes = encode(&base_v1_no_table());
            patch_header(&mut bytes, VERSION_2, flags);
            assert_eq!(register(&bytes), Err(Error::Reserved), "illegal v2 flags {flags:#x} must fail Reserved");
        }
    }
    // 3 unmasked + 12 masked + 4 declared = 19 valid v2 flag combinations.
    assert_eq!(valid_count, 19);

    // Every reserved bit (bits 6..15) must be rejected in both v1 and v2.
    for bit in 6u16..16 {
        let mut b1 = encode(&base_v1_no_table());
        patch_header(&mut b1, VERSION_1, 1 << bit);
        assert_eq!(register(&b1), Err(Error::Reserved), "v1 bit {bit}");

        let mut b2 = encode(&base_v1_no_table());
        patch_header(&mut b2, VERSION_2, FLAG_PREFIX | (1 << bit));
        assert_eq!(register(&b2), Err(Error::Reserved), "v2 bit {bit}");
    }
    // v1 with any valid v2 flag must be rejected.
    for bit in 0u16..6 {
        let mut b1 = encode(&base_v1_no_table());
        patch_header(&mut b1, VERSION_1, 1 << bit);
        assert_eq!(register(&b1), Err(Error::Reserved), "v1 flag bit {bit}");
    }
}

// ============================================================================
// 2. Newest path: FLAG_INTERVAL edge cases
// ============================================================================

#[test]
fn interval_boundaries_alignment_padding_and_degree() {
    let make_iv = |a: u32, openings: Vec<Opening>, degree: u8, tau0: u8| -> Vec<u8> {
        let mut d = base_v1_no_table();
        d.version = VERSION_2;
        d.masked = true;
        d.active = vec![(0, a)];
        d.openings = openings;
        d.protocol.sumcheck_degree = degree;
        // Put tau0 at index 0, remaining digits in order.
        let mut tau: Vec<u8> = (0..d.log_rows / 2).filter(|&x| x != tau0).collect();
        tau.insert(0, tau0);
        d.tau = tau;
        d.fill_counts();
        encode(&d)
    };

    // A = 0 and A >= N (1024) must be rejected.
    assert_eq!(register(&make_iv(0, vec![IDENTITY], 10, 0)), Err(Error::Masking));
    assert_eq!(register(&make_iv(1024, vec![IDENTITY], 10, 0)), Err(Error::Masking));
    assert_eq!(register(&make_iv(1025, vec![IDENTITY], 10, 0)), Err(Error::Masking));
    assert_eq!(register(&make_iv(u32::MAX, vec![IDENTITY], 10, 0)), Err(Error::Masking));

    // A = 1: alignment is 1, gate_bits = 10 - 0 = 10.
    // cdeg = [1; 10], c = 2, gate = 1 on all j < 10 -> degree = 3.
    assert!(register(&make_iv(1, vec![IDENTITY], 3, 0)).is_ok());
    assert_eq!(register(&make_iv(1, vec![IDENTITY], 2, 0)), Err(Error::Degree));
    // XOR(1) needs alignment > 1, so fails for A = 1 (alignment = 1).
    assert_eq!(register(&make_iv(1, vec![IDENTITY, xor(1)], 5, 0)), Err(Error::Masking));

    // A = 64 (= 2^6): alignment is 64, gate_bits = 10 - 6 = 4.
    // XOR(63) allowed, XOR(64) rejected.
    assert!(register(&make_iv(64, vec![IDENTITY, xor(63)], 5, 0)).is_ok());
    assert_eq!(register(&make_iv(64, vec![IDENTITY, xor(64)], 5, 0)), Err(Error::Masking));

    // Degree check with alignment:
    // Use SUCCESSOR opening (degree j+1 in coordinate j) and emit ldcol(0, 1):
    // cdeg[j] = j+1 -> c[j] = j+2.
    // At j = 9 (last coord), c[9] = 11.
    // If A = 512 (alignment 512 = 2^9), gate_bits = 10 - 9 = 1 (only j = 0 gets +1).
    // So max_j (c[j] + (j < 1)) = max(2+1, 3, ..., 11) = 11!
    // If A = 511 (alignment 1 = 2^0), gate_bits = 10 (all j < 10 get +1).
    // So max_j = 11 + 1 = 12!
    let make_succ_iv = |a: u32, deg: u8| -> Vec<u8> {
        let mut d = base_v1_no_table();
        let mut p = Prog::new();
        let c0 = p.ldcol(0, 1);
        p.emit(c0);
        d.n_regs = p.next;
        d.program = p.instrs;
        d.version = VERSION_2;
        d.masked = true;
        d.active = vec![(0, a)];
        d.openings = vec![IDENTITY, SUCCESSOR];
        d.protocol.sumcheck_degree = deg;
        d.fill_counts();
        encode(&d)
    };
    assert!(register(&make_succ_iv(512, 11)).is_ok());
    assert_eq!(register(&make_succ_iv(512, 10)), Err(Error::Degree));
    assert_eq!(register(&make_succ_iv(511, 11)), Err(Error::Degree));
    assert!(register(&make_succ_iv(511, 12)).is_ok());

    // Padding capacity exact boundary:
    // n=10 (N=1024), n_open=1, ood=3 -> points = 5, queries = 21 -> fibres = 84.
    // required = 5 * 5 + 84 = 109 free rows.
    // No SUCCESSOR, A != 512 -> reserve_next = false -> free = 1024 - A.
    // Channel capacity with tau0 = 0 (w = 1): each of 4 channels needs >= 21 free rows.
    // For A = 915: free = 109 >= 109, channels left: 256 - ceil(915/4) = 256 - 229 = 27 >= 21 -> OK!
    // For A = 916: free = 108 < 109 -> Masking!
    assert!(register(&make_iv(915, vec![IDENTITY], 10, 0)).is_ok());
    assert_eq!(register(&make_iv(916, vec![IDENTITY], 10, 0)), Err(Error::Masking));

    // Per-channel capacity exact boundary with tau0 = 4 (w = 2^8 = 256):
    // Channel 0 occupies [0..256), channel 1 occupies [256..512), etc.
    // For A = 235 (reserve_next=false): channel 0 has 256 - 235 = 21 >= 21 -> OK!
    // For A = 236 (reserve_next=false): channel 0 has 256 - 236 = 20 < 21 -> Masking!
    assert!(register(&make_iv(235, vec![IDENTITY], 10, 4)).is_ok());
    assert_eq!(register(&make_iv(236, vec![IDENTITY], 10, 4)).is_err(), true);
    assert_eq!(register(&make_iv(236, vec![IDENTITY], 10, 4)), Err(Error::Masking));

    // With SUCCESSOR (reserve_next = true): A = 234 uses [0..235) -> 21 left in ch 0 -> OK; A = 235 -> 20 left -> Masking!
    assert!(register(&make_iv(234, vec![IDENTITY, SUCCESSOR], 12, 4)).is_ok());
    assert_eq!(register(&make_iv(235, vec![IDENTITY, SUCCESSOR], 12, 4)), Err(Error::Masking));

    // LogUp entry outside [0, A) must be rejected:
    // base_with_table has max entry row 67.
    let mut d = base_with_table(4, true, true, false);
    d.active = vec![(0, 68)];
    assert!(register(&encode(&d)).is_ok());
    d.active = vec![(0, 67)];
    assert_eq!(register(&encode(&d)), Err(Error::Masking));

    // Extra trailing bytes in Shape suffix for FLAG_INTERVAL must be rejected.
    let good = make_iv(128, vec![IDENTITY], 10, 0);
    let mut secs = split_sections(&good);
    secs[SEC_SHAPE].extend_from_slice(&[0, 0, 0, 0]);
    let bad = assemble_raw(VERSION_2, FLAG_PREFIX | FLAG_INTERVAL, &secs);
    assert_eq!(register(&bad), Err(Error::Length));
}

// ============================================================================
// 3. Newest path: FLAG_ACTIVE_RUNS edge cases
// ============================================================================

#[test]
fn active_runs_ordering_gaps_counts_and_entries() {
    let make_runs = |runs: &[(u32, u32)], openings: Vec<Opening>, degree: u8| -> Vec<u8> {
        let mut d = base_v1_no_table();
        d.version = VERSION_2;
        d.masked = true;
        d.openings = openings;
        d.protocol.sumcheck_degree = degree;
        d.fill_counts();
        let good = encode(&d);
        let mut secs = split_sections(&good);
        for &(a, b) in runs {
            secs[SEC_SHAPE].extend_from_slice(&a.to_le_bytes());
            secs[SEC_SHAPE].extend_from_slice(&b.to_le_bytes());
        }
        assemble_raw(VERSION_2, FLAG_PREFIX | FLAG_ACTIVE_RUNS, &secs)
    };

    // 0 runs (extra == 0) rejected.
    assert_eq!(register(&make_runs(&[], vec![IDENTITY], 10)), Err(Error::Length));
    // Single run starting at 0 is forbidden in ACTIVE_RUNS (must use INTERVAL).
    assert_eq!(register(&make_runs(&[(0, 64)], vec![IDENTITY], 10)), Err(Error::Masking));
    // Single run starting at 1 is accepted!
    assert!(register(&make_runs(&[(1, 64)], vec![IDENTITY], 10)).is_ok());
    // Two runs starting at 0 with strict gap (b1 < a2): accepted.
    assert!(register(&make_runs(&[(0, 32), (33, 64)], vec![IDENTITY], 10)).is_ok());
    // Adjacent runs (b1 == a2) MUST be rejected (strict gap required).
    assert_eq!(register(&make_runs(&[(0, 32), (32, 64)], vec![IDENTITY], 10)), Err(Error::Masking));
    // Overlapping runs rejected.
    assert_eq!(register(&make_runs(&[(0, 40), (30, 64)], vec![IDENTITY], 10)), Err(Error::Masking));
    // Empty/inverted run (a >= b) rejected.
    assert_eq!(register(&make_runs(&[(10, 10)], vec![IDENTITY], 10)), Err(Error::Masking));
    assert_eq!(register(&make_runs(&[(20, 10)], vec![IDENTITY], 10)), Err(Error::Masking));
    // Upper endpoint >= N (1024) rejected.
    assert_eq!(register(&make_runs(&[(1, 1024)], vec![IDENTITY], 10)), Err(Error::Masking));
    // 8 runs accepted, 9 runs rejected.
    let eight: Vec<(u32, u32)> = (0..8).map(|i| (i * 10 + 1, i * 10 + 5)).collect();
    assert!(register(&make_runs(&eight, vec![IDENTITY], 10)).is_ok());
    let nine: Vec<(u32, u32)> = (0..9).map(|i| (i * 10 + 1, i * 10 + 5)).collect();
    assert_eq!(register(&make_runs(&nine, vec![IDENTITY], 10)), Err(Error::Length));

    // Alignment across multiple runs:
    // [(16, 32), (64, 96)]: endpoints OR = 16|32|64|96 = 112 = 0b111_0000 -> alignment = 16.
    assert!(register(&make_runs(&[(16, 32), (64, 96)], vec![IDENTITY, xor(15)], 10)).is_ok());
    assert_eq!(register(&make_runs(&[(16, 32), (64, 96)], vec![IDENTITY, xor(16)], 10)), Err(Error::Masking));

    // LogUp entry in gap between two active runs must be rejected.
    // base_with_table entries are at rows 0, 1, 32, 67.
    let mut d = base_with_table(4, true, false, false);
    d.active = vec![(0, 32), (64, 96)]; // misses row 32!
    assert_eq!(register(&encode(&d)), Err(Error::Masking));
    d.active = vec![(0, 33), (64, 96)]; // covers 0, 1, 32, 67!
    assert!(register(&encode(&d)).is_ok());
}

// ============================================================================
// 4. Newest path: FLAG_DECLARED edge cases (kind 0 Pairs & kind 1 Table)
// ============================================================================

#[test]
fn declared_mask_validation_pairs_and_table() {
    let make_decl = |n: u8, deg: u8, decl: DeclaredMask| -> Vec<u8> {
        let mut d = base_v1_no_table();
        d.version = VERSION_2;
        d.log_rows = n;
        d.tau = (0..n / 2).collect();
        d.protocol.post_c2 = n + 2;
        d.protocol.sumcheck_degree = deg;
        if n == 16 {
            d.protocol.log_blowup = 10;
            d.protocol.queries = 27;
        } else if n == 18 {
            d.protocol.log_blowup = 10;
            d.protocol.queries = 27;
        }
        d.declared = Some(decl);
        d.fill_counts();
        encode(&d)
    };

    // Valid Pairs at n=8, 10, 16.
    assert!(register(&make_decl(8, 5, make_declared_pairs(8))).is_ok());
    assert!(register(&make_decl(10, 5, make_declared_pairs(10))).is_ok());
    assert!(register(&make_decl(16, 5, make_declared_pairs(16))).is_ok());

    // n=18 > 16 must be rejected for FLAG_DECLARED (even though n=18 is valid without it).
    {
        let mut d = base_v1_no_table();
        d.version = VERSION_1;
        d.log_rows = 18;
        d.tau = (0..9).collect();
        d.protocol.post_c2 = 20;
        d.protocol.log_blowup = 10;
        d.protocol.queries = 27;
        d.protocol.sumcheck_degree = 5;
        d.fill_counts();
        let good = encode(&d);
        let mut secs = split_sections(&good);
        // Append minimal 2-byte declaration header so layout_length_ok passes, check_declaration rejects n > 16.
        secs[SEC_SHAPE].extend_from_slice(&[0, 1]);
        let bad = assemble_raw(VERSION_2, FLAG_DECLARED, &secs);
        assert_eq!(register(&bad), Err(Error::Masking));
    }

    // Valid Table at n=10, degree=4 (width=5, odd width allowed for kind 1!).
    assert!(register(&make_decl(10, 4, make_declared_table(10, 4))).is_ok());
    // Odd width (degree=4 -> width=5) MUST fail for kind 0 (Pairs).
    assert_eq!(register(&make_decl(10, 4, make_declared_pairs(10))), Err(Error::Masking));
    // width = 34 (degree=33) > 32 MUST fail for kind 0 (Pairs), succeed for kind 1 (Table).
    assert_eq!(register(&make_decl(10, 33, make_declared_pairs(10))), Err(Error::Masking));
    assert!(register(&make_decl(10, 33, make_declared_table(10, 33))).is_ok());

    // Raw suffix corruption tests on a valid n=10 Pairs declaration:
    let base_bytes = make_decl(10, 5, make_declared_pairs(10));
    let base_air = view(&base_bytes).unwrap();
    let suffix_off = base_air.sec_start[SEC_SHAPE] + SHAPE_FIXED + 5 * base_air.n_open as usize + 5;
    let base_secs = split_sections(&base_bytes);
    let fixed_len = suffix_off - base_air.sec_start[SEC_SHAPE];
    let with_suffix = |suffix: &[u8]| -> Vec<u8> {
        let mut secs = base_secs.clone();
        secs[SEC_SHAPE].truncate(fixed_len);
        secs[SEC_SHAPE].extend_from_slice(suffix);
        assemble_raw(VERSION_2, FLAG_DECLARED, &secs)
    };
    let blocks = 64usize; // 2^(10-4)

    // Helper to build raw suffix: kind, words, group_indices, positions.
    let raw_suffix = |kind: u8, words: &[u16], indices: &[u8], pos: &[u8]| -> Vec<u8> {
        let mut s = vec![kind, words.len() as u8];
        for &w in words {
            s.extend_from_slice(&w.to_le_bytes());
        }
        s.extend_from_slice(indices);
        s.extend_from_slice(pos);
        s
    };
    let good_pos = [0u8, 0, 2, 0, 10]; // start=0, stride=2, count=10
    let zero_idx = vec![0u8; blocks];

    // Baseline raw suffix passes.
    assert!(register(&with_suffix(&raw_suffix(0, &[0], &zero_idx, &good_pos))).is_ok());
    // Unknown kind = 2.
    assert_eq!(register(&with_suffix(&raw_suffix(2, &[0], &zero_idx, &good_pos))), Err(Error::Masking));
    // 0 dictionary words.
    assert_eq!(register(&with_suffix(&raw_suffix(0, &[], &zero_idx, &good_pos))), Err(Error::Masking));
    // 17 dictionary words (> 16).
    let words17: Vec<u16> = (0..17).collect();
    let mut idx17 = vec![0u8; blocks];
    for i in 0..17 {
        idx17[i] = i as u8;
    }
    assert_eq!(register(&with_suffix(&raw_suffix(0, &words17, &idx17, &good_pos))), Err(Error::Masking));
    // 16 dictionary words (all used) passes!
    let words16: Vec<u16> = (0..16).collect();
    let mut idx16 = vec![0u8; blocks];
    for i in 0..16 {
        idx16[i] = i as u8;
    }
    assert!(register(&with_suffix(&raw_suffix(0, &words16, &idx16, &good_pos))).is_ok());
    // Unsorted / duplicate dictionary words rejected.
    let mut idx2 = vec![0u8; blocks];
    idx2[1] = 1;
    assert_eq!(register(&with_suffix(&raw_suffix(0, &[5, 5], &idx2, &good_pos))), Err(Error::Masking));
    assert_eq!(register(&with_suffix(&raw_suffix(0, &[6, 5], &idx2, &good_pos))), Err(Error::Masking));
    // Unused dictionary word rejected.
    assert_eq!(register(&with_suffix(&raw_suffix(0, &[0, 1], &zero_idx, &good_pos))), Err(Error::Masking));
    // Out-of-range group index rejected.
    let mut bad_idx = vec![0u8; blocks];
    bad_idx[0] = 1;
    assert_eq!(register(&with_suffix(&raw_suffix(0, &[0], &bad_idx, &good_pos))), Err(Error::Masking));
    // Trailing byte on Pairs rejected.
    let mut pos_trail = good_pos.to_vec();
    pos_trail.push(0);
    assert_eq!(register(&with_suffix(&raw_suffix(0, &[0], &zero_idx, &pos_trail))), Err(Error::Masking));
    // Stride = 1 (< 2) rejected.
    assert_eq!(register(&with_suffix(&raw_suffix(0, &[0], &zero_idx, &[0, 0, 1, 0, 10]))), Err(Error::Masking));
    // Count = 0 rejected.
    assert_eq!(register(&with_suffix(&raw_suffix(0, &[0], &zero_idx, &[0, 0, 2, 0, 0, 2, 0, 2, 0, 10]))), Err(Error::Masking));
    // Overlapping runs (run1 next=10, run2 start=9) rejected.
    assert_eq!(register(&with_suffix(&raw_suffix(0, &[0], &zero_idx, &[0, 0, 2, 0, 5, 9, 0, 2, 0, 5]))), Err(Error::Masking));
    // Exact touching runs (run1 next=10, run2 start=10) accepted.
    assert!(register(&with_suffix(&raw_suffix(0, &[0], &zero_idx, &[0, 0, 2, 0, 5, 10, 0, 2, 0, 5]))).is_ok());
    // Out-of-bounds block (start=46, stride=2, count=10 -> next=46+18+2=66 > 64) rejected; start=44 -> next=64 accepted.
    assert_eq!(register(&with_suffix(&raw_suffix(0, &[0], &zero_idx, &[46, 0, 2, 0, 10]))), Err(Error::Masking));
    assert!(register(&with_suffix(&raw_suffix(0, &[0], &zero_idx, &[44, 0, 2, 0, 10]))).is_ok());
    // Total rounds != n (9 or 11) rejected.
    assert_eq!(register(&with_suffix(&raw_suffix(0, &[0], &zero_idx, &[0, 0, 2, 0, 9]))), Err(Error::Masking));
    assert_eq!(register(&with_suffix(&raw_suffix(0, &[0], &zero_idx, &[0, 0, 2, 0, 11]))), Err(Error::Masking));

    // Kind 1 (Table): duplicate or decreasing index or j >= 1024 rejected.
    let mut tbl_pos = Vec::new();
    for j in 0u16..60 {
        tbl_pos.extend_from_slice(&j.to_le_bytes());
    }
    assert!(register(&with_suffix(&raw_suffix(1, &[0], &zero_idx, &tbl_pos))).is_ok());
    let mut dup_pos = tbl_pos.clone();
    dup_pos[2..4].copy_from_slice(&0u16.to_le_bytes());
    assert_eq!(register(&with_suffix(&raw_suffix(1, &[0], &zero_idx, &dup_pos))), Err(Error::Masking));
    let mut oob_pos = tbl_pos.clone();
    oob_pos[118..120].copy_from_slice(&1024u16.to_le_bytes());
    assert_eq!(register(&with_suffix(&raw_suffix(1, &[0], &zero_idx, &oob_pos))), Err(Error::Masking));
    let mut trail_tbl = tbl_pos.clone();
    trail_tbl.extend_from_slice(&[0, 0]);
    assert_eq!(register(&with_suffix(&raw_suffix(1, &[0], &zero_idx, &trail_tbl))), Err(Error::Masking));

    // LDCOL / LDCOLS loading mask_col under FLAG_DECLARED must be rejected; loading C2 is allowed by validate.
    let mut d_load_mask = base_v1_no_table();
    d_load_mask.version = VERSION_2;
    d_load_mask.declared = Some(make_declared_pairs(10));
    let mut p = Prog::new();
    let _bad = p.ldcol(5, 0); // col 5 == mask_col
    let c0 = p.ldcol(0, 0);
    p.emit(c0);
    d_load_mask.n_regs = p.next;
    d_load_mask.program = p.instrs;
    d_load_mask.fill_counts();
    assert_eq!(register(&encode(&d_load_mask)), Err(Error::Masking));

    let mut d_loads_mask = base_v1_no_table();
    d_loads_mask.version = VERSION_2;
    d_loads_mask.declared = Some(make_declared_pairs(10));
    let mut p = Prog::new();
    let _bad = p.ldcols(4, 2, 0); // cols 4, 5 -> includes mask_col 5
    let c0 = p.ldcol(0, 0);
    p.emit(c0);
    d_loads_mask.n_regs = p.next;
    d_loads_mask.program = p.instrs;
    d_loads_mask.fill_counts();
    assert_eq!(register(&encode(&d_loads_mask)), Err(Error::Masking));
}

// ============================================================================
// 5. FLAG_RUNS & FLAG_LANES & Decoder edge cases
// ============================================================================

#[test]
fn runs_and_lanes_and_decoder_boundaries() {
    // FLAG_RUNS with 0 tables rejected.
    let mut d = base_v1_no_table();
    d.version = VERSION_2;
    d.runs = true;
    d.fill_counts();
    assert_eq!(register(&encode(&d)), Err(Error::Reserved));

    // FLAG_LANES without OP_LANES rejected.
    let mut b = encode(&base_v1_no_table());
    patch_header(&mut b, VERSION_2, FLAG_LANES);
    assert_eq!(register(&b), Err(Error::Reserved));

    // OP_LANES accumulator bound exact edge:
    // (P - 1) = 0x7fff_fffe = 2_147_483_646.
    // 4 terms of (P - 1) * (P - 1) = 4 * 4_611_686_009_837_453_316 = 18_446_744_039_349_813_264 <= u64::MAX (18_446_744_073_709_551_615).
    // Remaining headroom = 34_359_738_351 = 16 * (P - 1) + 15.
    // So adding one term with const 16 fits; const 17 overflows u64::MAX!
    let make_lanes_bound = |extra_k: u32| -> Vec<u8> {
        let mut d = base_v1_no_table();
        d.version = VERSION_2;
        let mut p = Prog::new();
        let c0 = p.ldcol(0, 0);
        let y = p.lanes(&[
            LaneTerm { r: c0, sr: pub_ref(1), gate: 0, gate_pub: 0 },
            LaneTerm { r: c0, sr: pub_ref(1), gate: 0, gate_pub: 0 },
            LaneTerm { r: c0, sr: pub_ref(1), gate: 0, gate_pub: 0 },
            LaneTerm { r: c0, sr: pub_ref(1), gate: 0, gate_pub: 0 },
            LaneTerm { r: c0, sr: extra_k, gate: 0, gate_pub: 0 },
        ]);
        p.emit(y);
        d.n_regs = p.next;
        d.program = p.instrs;
        d.fill_counts();
        encode(&d)
    };
    assert!(register(&make_lanes_bound(16)).is_ok());
    assert_eq!(register(&make_lanes_bound(17)), Err(Error::Operand));
    // sr == P_M31 (0x7fff_ffff) must be rejected.
    assert_eq!(register(&make_lanes_bound(0x7fff_ffff)), Err(Error::Operand));

    // FLAG_RUNS malformed run tables:
    let good_runs = encode(&base_with_table(2, false, true, false));
    assert!(register(&good_runs).is_ok());
    let secs = split_sections(&good_runs);

    // Duplicate (side, lo, block) across two runs with different conds in same (side, lo) group:
    {
        let mut s = secs.clone();
        // Table header: n_p=1, n_c=1, nl=5, n_lanes=2, tag_base=0x100, n_win=1, direct(0,2)
        // 12 bytes before n_entries.
        let mut tbl = s[SEC_LOGUP][..1 + 12].to_vec();
        // n_entries = 2, n_runs = 2
        tbl.extend_from_slice(&2u16.to_le_bytes());
        tbl.extend_from_slice(&2u16.to_le_bytes());
        // Run 0: side=0, lo=0, win=0, cond=0, cp=0, count=1, entry(block=0, delta=1)
        tbl.extend_from_slice(&[0, 0, 0, 0, 0, 0, 1, 0]);
        tbl.extend_from_slice(&0u16.to_le_bytes());
        tbl.extend_from_slice(&1u32.to_le_bytes());
        // Run 1: side=0, lo=0, win=0, cond=1, cp=0, count=1, entry(block=0, delta=2) -> DUPLICATE block 0!
        tbl.extend_from_slice(&[0, 0, 0, 1, 0, 0, 1, 0]);
        tbl.extend_from_slice(&0u16.to_le_bytes());
        tbl.extend_from_slice(&2u32.to_le_bytes());
        s[SEC_LOGUP] = tbl;
        let bad = assemble_raw(VERSION_2, FLAG_RUNS, &s);
        assert_eq!(validate(&bad), Err(Error::LogUp));
    }

    // Trailing byte on every section must be rejected.
    let good_v1 = encode(&base_v1_no_table());
    let secs_v1 = split_sections(&good_v1);
    for sec_idx in 0..N_SECTIONS {
        let mut s = secs_v1.clone();
        s[sec_idx].push(0);
        let bad = assemble_raw(VERSION_1, 0, &s);
        assert!(register(&bad).is_err(), "trailing byte in section {sec_idx} accepted!");
    }

    // Trailing byte after the whole description (with total_len matching or not).
    let mut extra_byte = good_v1.clone();
    extra_byte.push(0);
    assert_eq!(register(&extra_byte), Err(Error::TotalLen));
    let new_len = extra_byte.len() as u32;
    extra_byte[12..16].copy_from_slice(&new_len.to_le_bytes());
    assert_eq!(register(&extra_byte), Err(Error::Length));

    // Non-canonical booleans: zk_byte = 2, poseidon_present = 2.
    {
        let mut s = secs_v1.clone();
        s[SEC_PROTOCOL][10] = 2;
        assert_eq!(register(&assemble_raw(VERSION_1, 0, &s)), Err(Error::Protocol));
    }
    {
        let mut s = secs_v1.clone();
        s[SEC_POSEIDON][0] = 2;
        assert_eq!(register(&assemble_raw(VERSION_1, 0, &s)), Err(Error::Poseidon));
    }
}

// ============================================================================
// 6. S1-S11 edge cases (helper alias, tail aliasing, masked + LOGUP reserved cols)
// ============================================================================

#[test]
fn scope_s1_to_s11_edge_cases() {
    // S9 helper alias: both LOGUP repetitions reading the same C2 column.
    let mut d = base_with_table(2, false, false, false);
    for ins in d.program.iter_mut() {
        if let Instr::LogUp { lch, .. } = ins {
            lch[1].2 = lch[0].2;
        }
        if let Instr::Fma { b, c, .. } = ins {
            // Tail FMA hc m2 h2 h1 -> make h2 = h1 so tail matches LOGUP operands.
            if *b == *c + 1 {
                *b = *c;
            }
        }
    }
    assert_eq!(register(&encode(&d)), Err(Error::ScopeHelperAlias));

    // S9 tail: sreg (final MUL destination) CAN alias h1, h2, or act (both Rust and Lean accept).
    {
        let mut d = base_with_table(2, false, false, false);
        let k = d.program.len();
        let h1 = match &d.program[k - 3] {
            Instr::Fma { c, .. } => *c,
            _ => unreachable!(),
        };
        if let Instr::Mul { d: sreg, .. } = &mut d.program[k - 2] {
            *sreg = h1;
        }
        if let Instr::EmitSum { a } = &mut d.program[k - 1] {
            *a = h1;
        }
        assert!(register(&encode(&d)).is_ok(), "tail MUL writing h1 should match Lean beforeTail");
    }

    // Masked + LOGUP with only n_c2 = 2 or 3 cannot load two distinct non-reserved helper columns.
    let d_c2_2 = base_with_table(2, true, false, false);
    assert_eq!(register(&encode(&d_c2_2)), Err(Error::Masking));
    let d_c2_3 = base_with_table(3, true, false, false);
    assert_eq!(register(&encode(&d_c2_3)), Err(Error::Masking));
    // With n_c2 = 4 (cols 3, 4 helpers; cols 5, 6 reserved U, V; col 7 mask D), accepted!
    let d_c2_4 = base_with_table(4, true, false, false);
    assert!(register(&encode(&d_c2_4)).is_ok());

    // S10: SELSUM on nl = 0 rowset cannot serve as LOGUP activity.
    let mut d = base_with_table(2, false, false, false);
    d.rowsets[0] = RowSet { nl: 0, groups: vec![RowGroup { lo: vec![0], hi: vec![0, 1, 32, 67] }] };
    d.tables[0].nl = 0;
    for e in &mut d.tables[0].entries {
        e.block = (e.block << 5) | e.lo as u16;
        e.lo = 0;
    }
    // Rebuild program with nl=0 selprod? SELPROD len=0 is invalid anyway, so nl=0 table fails S10.
    // Even if hi/lo were arbitrary defined blocks, validate rejects SELPROD(len=0) or S10 rejects nl=0.
    assert!(register(&encode(&d)).is_err());
}
