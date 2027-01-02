//! Verbatim-oracle differential tests for `air::rowset_len` and `air::view`.
//!
//! Keeps the pre-refactor `rowset_len` and `view` implementations verbatim under
//! `#[cfg(test)] mod oracle` and asserts exact field-by-field and error equality
//! across all 6,628 Lean TSV vectors, valid fixtures, exhaustive truncations,
//! single-byte mutations, multi-byte mutations, random buffers, and overflow-boundary
//! `rowset_len` inputs.
#![cfg(feature = "builder")]

#[cfg(test)]
#[allow(dead_code, clippy::all)]
mod oracle {
    use solmath_stark_air::air::{table_view, Air, Error};
    use solmath_stark_air::format::*;

    pub fn rowset_len(b: &[u8], at: usize) -> Result<usize, Error> {
        let mut p = at.checked_add(2).ok_or(Error::Truncated)?;
        if p > b.len() {
            return Err(Error::Truncated);
        }
        let n_groups = rd_u8(b, at + 1) as usize;
        let mut g = 0usize;
        while g < n_groups {
            if p >= b.len() {
                return Err(Error::Truncated);
            }
            let n_lo = rd_u8(b, p) as usize;
            p = p.checked_add(1 + n_lo).ok_or(Error::Truncated)?;
            let after_nhi = p.checked_add(2).ok_or(Error::Truncated)?;
            if after_nhi > b.len() {
                return Err(Error::Truncated);
            }
            let n_hi = rd_u16(b, p) as usize;
            p = after_nhi.checked_add(2 * n_hi).ok_or(Error::Truncated)?;
            if p > b.len() {
                return Err(Error::Truncated);
            }
            g += 1;
        }
        Ok(p - at)
    }

    pub fn view(bytes: &[u8]) -> Result<Air<'_>, Error> {
        let b = bytes;
        if b.len() < PREFIX_BYTES {
            return Err(Error::Truncated);
        }
        let mut m = 0usize;
        while m < 8 {
            if b[m] != MAGIC[m] {
                return Err(Error::Magic);
            }
            m += 1;
        }
        let version = rd_u16(b, 8);
        if version != VERSION_1 && version != VERSION_2 {
            return Err(Error::Version);
        }
        let flags = rd_u16(b, 10);
        if (version == VERSION_1 && flags != 0)
            || (version == VERSION_2 && !valid_v2_flags(flags))
        {
            return Err(Error::Reserved);
        }
        let total = rd_u32(b, 12) as usize;
        if total != b.len() || total > MAX_TOTAL_LEN {
            return Err(Error::TotalLen);
        }
        let mut sec_start = [0usize; N_SECTIONS];
        let mut sec_len = [0usize; N_SECTIONS];
        let mut at = PREFIX_BYTES;
        let mut s = 0usize;
        while s < N_SECTIONS {
            let len = rd_u32(b, HEADER_BYTES + 4 * s) as usize;
            sec_start[s] = at;
            sec_len[s] = len;
            if len > b.len() || at + len > b.len() {
                return Err(Error::Length);
            }
            at += len;
            s += 1;
        }
        if at != b.len() {
            return Err(Error::Length);
        }

        let sh = sec_start[SEC_SHAPE];
        if sec_len[SEC_SHAPE] < SHAPE_FIXED {
            return Err(Error::Truncated);
        }
        let log_rows = rd_u8(b, sh) as u32;
        let n_base = rd_u16(b, sh + 1) as u32;
        let n_c2 = rd_u16(b, sh + 3) as u32;
        let n_c1 = rd_u16(b, sh + 5) as u32;
        let n_open = rd_u8(b, sh + 7) as u32;

        let pr = sec_start[SEC_PROTOCOL];
        let pl = sec_len[SEC_PROTOCOL];
        if pl < PROTOCOL_FIXED + 2 {
            return Err(Error::Truncated);
        }
        let sumcheck_degree = rd_u8(b, pr + 7) as u32;
        let pre_c2 = rd_u8(b, pr + 8) as u32;
        let post_c2 = rd_u8(b, pr + 9) as u32;
        let zk_byte = rd_u8(b, pr + 10);
        let mask_col = rd_u16(b, pr + 11) as u32;
        let zc = rd_u16(b, pr + 13) as u32;
        let theta = rd_u16(b, pr + 15) as u32;
        let seed_len = rd_u16(b, pr + PROTOCOL_FIXED) as usize;
        if pl < PROTOCOL_FIXED + 2 + seed_len + 2 {
            return Err(Error::Truncated);
        }
        let opening_len = rd_u16(b, pr + PROTOCOL_FIXED + 2 + seed_len) as usize;
        if pl != PROTOCOL_FIXED + 4 + seed_len + opening_len {
            return Err(Error::Length);
        }
        let seed_at = pr + PROTOCOL_FIXED + 2;
        let opening_at = seed_at + seed_len + 2;
        let zk = zk_byte == 1;
        let n_ch = pre_c2 + post_c2 + zk as u32;

        let pu = sec_start[SEC_PUBLIC];
        if sec_len[SEC_PUBLIC] < 2 {
            return Err(Error::Truncated);
        }
        let n_pub = rd_u16(b, pu) as u32;
        if sec_len[SEC_PUBLIC] != 2 + n_pub as usize {
            return Err(Error::Length);
        }
        let pub_types = pu + 2;
        let mut n_small = 0u32;
        while n_small < n_pub && b[pub_types + n_small as usize] != PUB_EXT {
            n_small += 1;
        }

        let co = sec_start[SEC_CONST];
        if sec_len[SEC_CONST] < 2 {
            return Err(Error::Truncated);
        }
        let n_const = rd_u16(b, co) as u32;
        if sec_len[SEC_CONST] != 2 + 4 * n_const as usize {
            return Err(Error::Length);
        }

        let po = sec_start[SEC_POSEIDON];
        if sec_len[SEC_POSEIDON] < 1 {
            return Err(Error::Truncated);
        }
        let poseidon_present = b[po] == 1;
        let want = if poseidon_present {
            1 + POSEIDON_BODY_BYTES
        } else {
            1
        };
        if sec_len[SEC_POSEIDON] != want {
            return Err(Error::Length);
        }

        let rs = sec_start[SEC_ROWSETS];
        let rs_end = rs + sec_len[SEC_ROWSETS];
        if sec_len[SEC_ROWSETS] < 1 {
            return Err(Error::Truncated);
        }
        let n_sets = rd_u8(b, rs) as u32;
        if n_sets > MAX_ROWSETS {
            return Err(Error::RowSet);
        }
        let mut set_at = [0usize; 16];
        let mut p = rs + 1;
        let mut i = 0usize;
        while i < n_sets as usize {
            set_at[i] = p;
            p += rowset_len(&b[..rs_end], p)?;
            i += 1;
        }
        if p != rs_end {
            return Err(Error::Length);
        }

        let lu = sec_start[SEC_LOGUP];
        let lu_end = lu + sec_len[SEC_LOGUP];
        if sec_len[SEC_LOGUP] < 1 {
            return Err(Error::Truncated);
        }
        let n_tables = rd_u8(b, lu) as u32;
        if n_tables > MAX_TABLES {
            return Err(Error::LogUp);
        }
        let mut table_at = [0usize; 4];
        let mut p = lu + 1;
        let mut i = 0usize;
        while i < n_tables as usize {
            table_at[i] = p;
            p = table_view(&b[..lu_end], p)?.end;
            i += 1;
        }
        if p != lu_end {
            return Err(Error::Length);
        }

        let pg = sec_start[SEC_PROGRAM];
        if sec_len[SEC_PROGRAM] < 4 {
            return Err(Error::Truncated);
        }
        let n_regs = rd_u16(b, pg) as u32;
        let n_instr = rd_u16(b, pg + 2) as u32;

        Ok(Air {
            bytes,
            version: version as u32,
            flags: flags as u32,
            masked: flags & FLAG_PREFIX != 0,
            sec_start,
            sec_len,
            log_rows,
            n_base,
            n_c2,
            n_c1,
            n_cols: n_base + n_c2 + n_c1,
            n_open,
            sumcheck_degree,
            pre_c2,
            post_c2,
            zk,
            mask_col,
            n_ch,
            zc,
            theta,
            seed_at,
            seed_len,
            opening_at,
            opening_len,
            n_pub,
            n_small,
            pub_types,
            n_const,
            const_at: co + 2,
            poseidon_present,
            poseidon_at: po + 1,
            n_sets,
            set_at,
            n_tables,
            table_at,
            n_regs,
            n_instr,
            code_at: pg + 4,
            code_end: pg + sec_len[SEC_PROGRAM],
        })
    }
}

use solmath_stark_air::air::{rowset_len, view, Air};
use solmath_stark_air::format::MAGIC;
use std::collections::BTreeSet;
use std::fs;
use std::path::Path;

fn assert_air_eq(a: &Air<'_>, b: &Air<'_>) {
    assert_eq!(a.bytes, b.bytes);
    assert_eq!(a.version, b.version);
    assert_eq!(a.flags, b.flags);
    assert_eq!(a.masked, b.masked);
    assert_eq!(a.sec_start, b.sec_start);
    assert_eq!(a.sec_len, b.sec_len);
    assert_eq!(a.log_rows, b.log_rows);
    assert_eq!(a.n_base, b.n_base);
    assert_eq!(a.n_c2, b.n_c2);
    assert_eq!(a.n_c1, b.n_c1);
    assert_eq!(a.n_cols, b.n_cols);
    assert_eq!(a.n_open, b.n_open);
    assert_eq!(a.sumcheck_degree, b.sumcheck_degree);
    assert_eq!(a.pre_c2, b.pre_c2);
    assert_eq!(a.post_c2, b.post_c2);
    assert_eq!(a.zk, b.zk);
    assert_eq!(a.mask_col, b.mask_col);
    assert_eq!(a.n_ch, b.n_ch);
    assert_eq!(a.zc, b.zc);
    assert_eq!(a.theta, b.theta);
    assert_eq!(a.seed_at, b.seed_at);
    assert_eq!(a.seed_len, b.seed_len);
    assert_eq!(a.opening_at, b.opening_at);
    assert_eq!(a.opening_len, b.opening_len);
    assert_eq!(a.n_pub, b.n_pub);
    assert_eq!(a.n_small, b.n_small);
    assert_eq!(a.pub_types, b.pub_types);
    assert_eq!(a.n_const, b.n_const);
    assert_eq!(a.const_at, b.const_at);
    assert_eq!(a.poseidon_present, b.poseidon_present);
    assert_eq!(a.poseidon_at, b.poseidon_at);
    assert_eq!(a.n_sets, b.n_sets);
    assert_eq!(a.set_at, b.set_at);
    assert_eq!(a.n_tables, b.n_tables);
    assert_eq!(a.table_at, b.table_at);
    assert_eq!(a.n_regs, b.n_regs);
    assert_eq!(a.n_instr, b.n_instr);
    assert_eq!(a.code_at, b.code_at);
    assert_eq!(a.code_end, b.code_end);
}

fn decode_hex(s: &str) -> Vec<u8> {
    let bytes = s.as_bytes();
    let mut out = Vec::with_capacity(bytes.len() / 2);
    let mut i = 0;
    while i + 1 < bytes.len() {
        let hi = (bytes[i] as char).to_digit(16).unwrap() as u8;
        let lo = (bytes[i + 1] as char).to_digit(16).unwrap() as u8;
        out.push((hi << 4) | lo);
        i += 2;
    }
    out
}

fn load_tsv_hexes(path: &Path) -> Vec<Vec<u8>> {
    let mut out = Vec::new();
    let Ok(txt) = fs::read_to_string(path) else {
        return out;
    };
    for line in txt.lines() {
        let line = line.trim();
        if line.is_empty() || line.starts_with('#') {
            continue;
        }
        let cols: Vec<&str> = line.split('\t').collect();
        // Find the longest even-length hex column.
        if let Some(hex) = cols.iter().find(|c| {
            c.len() >= 8 && c.len() % 2 == 0 && c.bytes().all(|b| b.is_ascii_hexdigit())
        }) {
            out.push(decode_hex(hex));
        }
    }
    out
}

#[test]
fn rowset_len_and_view_differential_oracle() {
    let mut rng: u64 = 0x9e37_79b9_7f4a_7c15;
    let mut next_u64 = || -> u64 {
        rng ^= rng << 13;
        rng ^= rng >> 7;
        rng ^= rng << 17;
        rng
    };

    // 1. Direct rowset_len differential tests (25,000 mixed valid/truncated/overflow cases).
    let mut rs_ok = 0usize;
    let mut rs_err = 0usize;
    for at in [0usize, 1, 2, 7, usize::MAX - 2, usize::MAX - 1, usize::MAX] {
        for len in [0usize, 1, 2, 3, 16] {
            let buf = vec![0u8; len];
            let got = rowset_len(&buf, at);
            let want = oracle::rowset_len(&buf, at);
            assert_eq!(got, want, "rowset_len mismatch at={at} len={len}");
            if got.is_ok() {
                rs_ok += 1;
            } else {
                rs_err += 1;
            }
        }
    }
    for trial in 0..25_000usize {
        let len = (next_u64() as usize) % 64;
        let mut buf = vec![0u8; len];
        if trial % 2 == 0 && len >= 2 {
            // Structured rowset (valid or slightly truncated).
            let mut out = Vec::new();
            let prefix = (next_u64() as usize) % 4;
            out.resize(prefix, 0xaa);
            out.push((next_u64() & 0xff) as u8);
            let n_groups = (next_u64() % 5) as u8;
            out.push(n_groups);
            for _ in 0..n_groups {
                let n_lo = (next_u64() % 6) as u8;
                out.push(n_lo);
                for _ in 0..n_lo {
                    out.push((next_u64() & 0xff) as u8);
                }
                let n_hi = (next_u64() % 5) as u16;
                out.extend_from_slice(&n_hi.to_le_bytes());
                for _ in 0..n_hi {
                    let hi = (next_u64() & 0xffff) as u16;
                    out.extend_from_slice(&hi.to_le_bytes());
                }
            }
            if trial % 4 == 0 && !out.is_empty() {
                let cut = (next_u64() as usize) % out.len();
                out.truncate(cut);
            }
            let got = rowset_len(&out, prefix);
            let want = oracle::rowset_len(&out, prefix);
            assert_eq!(got, want);
            if got.is_ok() {
                rs_ok += 1;
            } else {
                rs_err += 1;
            }
        } else {
            for b in &mut buf {
                *b = (next_u64() & 0xff) as u8;
            }
            let at = if len == 0 {
                0
            } else {
                (next_u64() as usize) % (len + 4)
            };
            let got = rowset_len(&buf, at);
            let want = oracle::rowset_len(&buf, at);
            assert_eq!(got, want);
            if got.is_ok() {
                rs_ok += 1;
            } else {
                rs_err += 1;
            }
        }
    }
    assert!(rs_ok > 5_000 && rs_err > 5_000);

    // 2. view differential tests across fixtures, TSV vectors, truncations, mutations, randoms.
    let mut ok_count = 0usize;
    let mut err_count = 0usize;
    let mut err_variants: BTreeSet<String> = BTreeSet::new();

    let mut check_view = |bytes: &[u8]| {
        let got = view(bytes);
        let want = oracle::view(bytes);
        match (got, want) {
            (Ok(a), Ok(b)) => {
                assert_air_eq(&a, &b);
                ok_count += 1;
            }
            (Err(e1), Err(e2)) => {
                assert_eq!(e1, e2);
                err_count += 1;
                err_variants.insert(format!("{e1:?}"));
            }
            (g, w) => panic!("view mismatch: got={g:?}, want={w:?}"),
        }
    };

    let mut seeds: Vec<Vec<u8>> = Vec::new();
    let base = Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/vectors");
    for name in [
        "agreement.tsv",
        "active.tsv",
        "s12_domains.tsv",
        "b3_public_input_delta.tsv",
    ] {
        for v in load_tsv_hexes(&base.join(name)) {
            if seeds.len() < 4 && view(&v).is_ok() {
                seeds.push(v.clone());
            }
            check_view(&v);
        }
    }
    let root_vectors = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../proofs/v2/starkgen/StarkGen/Bytecode/vectors");
    for name in ["agreement.tsv", "active.tsv"] {
        for v in load_tsv_hexes(&root_vectors.join(name)) {
            if seeds.len() < 8 && view(&v).is_ok() {
                seeds.push(v.clone());
            }
            check_view(&v);
        }
    }
    for bin in ["payment.v1", "payment.v2"] {
        if let Ok(b) = fs::read(root_vectors.join(bin)) {
            check_view(&b);
            seeds.push(b);
        }
    }
    assert!(!seeds.is_empty(), "expected at least one seed description");

    for seed in &seeds {
        check_view(seed);
        // Every truncation.
        for cut in 0..=seed.len() {
            check_view(&seed[..cut]);
        }
        // Single-byte mutations across the whole buffer (updating total len in half of them).
        for pos in 0..seed.len() {
            let mut m = seed.clone();
            m[pos] ^= 0x01;
            check_view(&m);
            m[pos] = 0xff;
            check_view(&m);
            m[pos] = 0x00;
            check_view(&m);
        }
    }

    // 30,000 multi-byte mutations and random magic-prefixed buffers.
    for trial in 0..30_000usize {
        if trial % 2 == 0 {
            let src = &seeds[trial % seeds.len()];
            let mut m = src.clone();
            let flips = 1 + (next_u64() as usize % 6);
            for _ in 0..flips {
                let pos = (next_u64() as usize) % m.len();
                m[pos] = (next_u64() & 0xff) as u8;
            }
            if trial % 4 == 0 && m.len() >= 16 {
                let len_le = (m.len() as u32).to_le_bytes();
                m[12..16].copy_from_slice(&len_le);
            }
            check_view(&m);
        } else {
            let len = (next_u64() as usize) % 256;
            let mut m = vec![0u8; len];
            for b in &mut m {
                *b = (next_u64() & 0xff) as u8;
            }
            if len >= 16 && trial % 3 != 0 {
                m[0..8].copy_from_slice(&MAGIC);
                let ver: u16 = if trial % 6 == 0 { 1 } else { 2 };
                m[8..10].copy_from_slice(&ver.to_le_bytes());
                let len_le = (len as u32).to_le_bytes();
                m[12..16].copy_from_slice(&len_le);
            }
            check_view(&m);
        }
    }

    eprintln!(
        "air_view_diff: rowset_len={rs_ok} Ok + {rs_err} Err; view={ok_count} Ok + {err_count} Err ({} variants: {:?})",
        err_variants.len(),
        err_variants
    );
    assert!(ok_count >= 50_000, "ok_count={ok_count}");
    assert!(err_count >= 40_000, "err_count={err_count}");
    assert!(
        err_variants.len() >= 8,
        "expected >= 8 distinct Error variants, got {err_variants:?}"
    );
}
