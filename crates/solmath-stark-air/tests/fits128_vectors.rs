//! Authoritative differential vector suite for the `fits128` registration test.
//!
//! Source commit `8cea0068b0ae295a46667c3e29cd1f8dc2c4a1a1`,
//! `proofs/v2/starkgen/StarkGen/FiatShamir/Discharge/{fits128-vectors.tsv,fits128_ref.py}`.
//!
//! Runs every one of the 14,740 rows in `tests/data/fits128-vectors.tsv` through
//! `solmath_stark_air::register`, authenticates every row's bytes against its recorded
//! SHA-256 digest, verifies agreement with `solmath_stark::config_ok128` on all
//! validated descriptions, and checks the 8 shipped descriptions, the 2 rejected
//! fixtures (`small`, `maximum`), and all 42 changed cases (`old=true, new=false`).

use solmath_stark::{AirBinding, CircuitCounts};
use solmath_stark_air::format::{rd_u16, rd_u8, PROTOCOL_COUNTS, SEC_PROTOCOL};
use solmath_stark_air::{config_ok128, register, stark_config, validate, view, Error};
use sha2::{Digest, Sha256};
use std::collections::BTreeMap;
use std::fs;
use std::path::Path;

fn decode_hex(s: &str) -> Vec<u8> {
    assert_eq!(s.len() % 2, 0, "odd hex length");
    let bytes = s.as_bytes();
    let mut out = Vec::with_capacity(bytes.len() / 2);
    let mut i = 0;
    while i < bytes.len() {
        let hi = (bytes[i] as char).to_digit(16).expect("hex hi") as u8;
        let lo = (bytes[i + 1] as char).to_digit(16).expect("hex lo") as u8;
        out.push((hi << 4) | lo);
        i += 2;
    }
    out
}

fn sha256_hex(bytes: &[u8]) -> String {
    let digest = Sha256::digest(bytes);
    let mut out = String::with_capacity(64);
    for b in digest {
        use std::fmt::Write;
        let _ = write!(&mut out, "{b:02x}");
    }
    out
}

fn generate_payment_mutations(v1: &[u8], v2: &[u8]) -> BTreeMap<String, Vec<u8>> {
    // Matches `fits128_ref.py::mutations()` and `register_diff.rs` xorshift64 stream.
    let mut state = 0x517c_c1b7_2722_0a95u64;
    let mut draw = || -> u64 {
        state ^= state << 13;
        state ^= state >> 7;
        state ^= state << 17;
        state
    };
    let mut out = BTreeMap::new();
    for (name, seed) in [("payment.v1", v1), ("payment.v2", v2)] {
        for i in 0..4_000usize {
            let mut data = seed.to_vec();
            let pos = (draw() as usize) % data.len();
            data[pos] ^= (draw() as u8) | 1;
            out.insert(format!("fixtures/payment-mutations.tar.gz!{name}/{i:04}.bin"), data);
        }
    }
    out
}

#[test]
fn fits128_all_14740_vectors() {
    let path = Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/data/fits128-vectors.tsv");
    let raw = fs::read_to_string(&path).expect("read fits128-vectors.tsv");
    let mut lines = raw.lines();
    assert_eq!(
        lines.next(),
        Some("case\tsha256\tdescription\told\tnew"),
        "unexpected TSV header"
    );

    let rows: Vec<(&str, &str, &str, bool, bool)> = lines
        .map(|line| {
            let mut cols = line.split('\t');
            let case = cols.next().expect("case");
            let sha = cols.next().expect("sha256");
            let desc = cols.next().expect("description");
            let old: bool = cols.next().expect("old").parse().expect("old bool");
            let new: bool = cols.next().expect("new").parse().expect("new bool");
            assert!(cols.next().is_none(), "extra column in {case}");
            (case, sha, desc, old, new)
        })
        .collect();
    assert_eq!(rows.len(), 14_740, "expected 14,740 vector rows");

    // Extract inline payment.v1 and payment.v2 seeds to materialize the 8,000 archive rows.
    let v1 = decode_hex(
        rows.iter()
            .find(|r| r.0 == "payment.v1")
            .expect("payment.v1 row")
            .2,
    );
    let v2 = decode_hex(
        rows.iter()
            .find(|r| r.0 == "payment.v2")
            .expect("payment.v2 row")
            .2,
    );
    let mut archive_rows = generate_payment_mutations(&v1, &v2);

    let mut stay_accepted = 0usize;
    let mut accepted_to_rejected = 0usize;
    let mut stay_rejected = 0usize;
    let mut rejected_to_accepted = 0usize;
    let mut core_checked = 0usize;
    let mut changed_cases: Vec<String> = Vec::new();
    let mut shipped_seen = BTreeMap::new();
    let mut rejected_fixtures_seen = BTreeMap::new();

    let shipped = [
        "fibonacci",
        "chain",
        "payment.v1",
        "payment.v2",
        "preimage",
        "range_check",
        "claim",
        "allowlist",
    ];
    let rejected_fixtures = ["small", "maximum"];

    for (idx, &(case, want_sha, desc_col, old, new)) in rows.iter().enumerate() {
        let bytes = if desc_col.contains('!') {
            archive_rows
                .remove(desc_col)
                .unwrap_or_else(|| panic!("missing mutation row {desc_col} at idx={idx}"))
        } else {
            decode_hex(desc_col)
        };
        assert_eq!(
            sha256_hex(&bytes),
            want_sha,
            "SHA-256 mismatch for row {idx} ({case})"
        );

        let got = register(&bytes);
        assert_eq!(
            got.is_ok(),
            new,
            "register verdict mismatch at row {idx} ({case}): old={old} new={new} got={got:?}"
        );

        match (old, new) {
            (true, true) => stay_accepted += 1,
            (true, false) => {
                accepted_to_rejected += 1;
                assert_eq!(
                    got,
                    Err(Error::Security),
                    "changed row {idx} ({case}) must fail with Error::Security"
                );
                changed_cases.push(case.to_string());
            }
            (false, false) => stay_rejected += 1,
            (false, true) => rejected_to_accepted += 1,
        }

        if shipped.contains(&case) {
            assert!(got.is_ok(), "shipped description {case} must register");
            shipped_seen.insert(case, true);
        }
        if rejected_fixtures.contains(&case) {
            assert_eq!(
                got,
                Err(Error::Security),
                "spec rejected fixture {case} must fail with Error::Security"
            );
            rejected_fixtures_seen.insert(case, true);
        }

        // Cross-check `solmath_stark::config_ok128` against `solmath_stark_air::config_ok128`
        // on every validated description.
        if validate(&bytes).is_ok() {
            let air = view(&bytes).expect("validated desc views");
            let air_ok = config_ok128(&air);
            let cfg = stark_config(&air, AirBinding::Hash([0u8; 32]));
            let pc = air.sec_start[SEC_PROTOCOL] + PROTOCOL_COUNTS;
            let counts = CircuitCounts {
                lanes: rd_u16(air.bytes, pc) as u32,
                helpers: rd_u16(air.bytes, pc + 2) as u32,
                links: rd_u16(air.bytes, pc + 4) as u32,
                link_degree: rd_u8(air.bytes, pc + 6) as u32,
            };
            let core_ok = solmath_stark::config_ok128(&cfg, &counts);
            assert_eq!(
                core_ok, air_ok,
                "core vs air config_ok128 mismatch at row {idx} ({case})"
            );
            core_checked += 1;
        }
    }

    assert!(archive_rows.is_empty(), "unused archive mutation entries");
    assert_eq!(shipped_seen.len(), 8);
    assert_eq!(rejected_fixtures_seen.len(), 2);
    assert_eq!(stay_accepted, 5_570);
    assert_eq!(accepted_to_rejected, 42);
    assert_eq!(stay_rejected, 9_128);
    assert_eq!(rejected_to_accepted, 0);
    assert_eq!(
        stay_accepted + accepted_to_rejected + stay_rejected + rejected_to_accepted,
        14_740
    );
    assert!(core_checked > 4_000);
    eprintln!(
        "fits128_vectors: total=14740 stay_accepted={stay_accepted} changed={accepted_to_rejected} stay_rejected={stay_rejected} core_checked={core_checked} changed_cases={changed_cases:?}"
    );
}
