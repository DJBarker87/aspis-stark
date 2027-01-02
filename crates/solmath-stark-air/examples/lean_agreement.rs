//! Compare `solmath_stark_air::register` against the Lean decoder differential
//! corpora (`agreement.tsv`, `active.tsv`, and optional raw binary vectors such
//! as `payment.v1` and `payment.v2`).
//!
//! Usage:
//!   cargo run --manifest-path aspis-stark-workspace/Cargo.toml \
//!     -p solmath-stark-air --features std --example lean_agreement --release -- \
//!     <agreement.tsv> <active.tsv> [payment.v1 payment.v2 ...]

use solmath_stark_air::{register, Error};
use sha2::{Digest, Sha256};
use std::collections::HashSet;
use std::env;
use std::fs;
use std::process::ExitCode;

fn sha256_hex(bytes: &[u8]) -> String {
    let digest = Sha256::digest(bytes);
    let mut out = String::with_capacity(64);
    for b in digest {
        use std::fmt::Write;
        let _ = write!(&mut out, "{b:02x}");
    }
    out
}

fn decode_hex(hex: &str) -> Result<Vec<u8>, String> {
    if hex.len() % 2 != 0 {
        return Err(format!("odd hex length {}", hex.len()));
    }
    let mut out = Vec::with_capacity(hex.len() / 2);
    for i in (0..hex.len()).step_by(2) {
        let byte = u8::from_str_radix(&hex[i..i + 2], 16)
            .map_err(|e| format!("bad hex at byte {}: {e}", i / 2))?;
        out.push(byte);
    }
    Ok(out)
}

fn main() -> ExitCode {
    let args: Vec<String> = env::args().skip(1).collect();
    if args.len() < 2 {
        eprintln!(
            "usage: lean_agreement <agreement.tsv> <active.tsv> [raw-accepted-vector ...]"
        );
        return ExitCode::from(2);
    }

    let mut seen: HashSet<String> = HashSet::new();
    let mut total_disagreements = 0usize;

    // 1. Original 6,144-case agreement corpus: <index>\t<expected>\t<hex>
    let agreement_raw = fs::read(&args[0]).expect("read agreement.tsv");
    let agreement_sha = sha256_hex(&agreement_raw);
    let agreement_text = String::from_utf8(agreement_raw).expect("utf-8 agreement.tsv");

    let mut orig_total = 0usize;
    let mut orig_accept = 0usize;
    let mut orig_reject = 0usize;
    let mut orig_mismatch = 0usize;

    for (i, line) in agreement_text.lines().enumerate() {
        let mut fields = line.split('\t');
        let idx: usize = fields
            .next()
            .expect("missing index")
            .parse()
            .expect("invalid index");
        assert_eq!(idx, i, "non-sequential index in agreement.tsv at line {i}");
        let expected: bool = fields
            .next()
            .expect("missing expected verdict")
            .parse()
            .expect("invalid bool");
        let hex = fields.next().expect("missing hex payload");
        assert!(fields.next().is_none(), "extra column in agreement.tsv at line {i}");
        assert!(seen.insert(hex.to_string()), "duplicate vector at agreement.tsv:{i}");

        let bytes = decode_hex(hex).expect("decode hex");
        let got = register(&bytes);
        orig_total += 1;
        if got.is_ok() {
            orig_accept += 1;
        } else {
            orig_reject += 1;
        }
        if got.is_ok() != expected {
            orig_mismatch += 1;
            total_disagreements += 1;
            eprintln!(
                "DISAGREEMENT agreement.tsv case {i}: lean={expected} rust={got:?}"
            );
        }
    }

    println!(
        "agreement.tsv: sha256={agreement_sha} total={orig_total} accept={orig_accept} reject={orig_reject} disagreements={orig_mismatch}"
    );

    // 2. Active-row / S9 helper-alias corpus: <index>\t<lean_full>\t<lean_pinned>\t<hex>
    let active_raw = fs::read(&args[1]).expect("read active.tsv");
    let active_sha = sha256_hex(&active_raw);
    let active_text = String::from_utf8(active_raw).expect("utf-8 active.tsv");

    let mut active_total = 0usize;
    let mut active_accept = 0usize;
    let mut active_reject = 0usize;
    let mut active_mismatch = 0usize;
    let mut s9_delta_cases: Vec<(usize, Result<(), Error>)> = Vec::new();
    let mut helper_alias_cases: Vec<usize> = Vec::new();

    for (i, line) in active_text.lines().enumerate() {
        let mut fields = line.split('\t');
        let idx: usize = fields
            .next()
            .expect("missing index")
            .parse()
            .expect("invalid index");
        assert_eq!(idx, i, "non-sequential index in active.tsv at line {i}");
        let lean_full: bool = fields
            .next()
            .expect("missing lean_full verdict")
            .parse()
            .expect("invalid bool");
        let lean_pinned: bool = fields
            .next()
            .expect("missing lean_pinned verdict")
            .parse()
            .expect("invalid bool");
        let hex = fields.next().expect("missing hex payload");
        assert!(fields.next().is_none(), "extra column in active.tsv at line {i}");
        assert!(seen.insert(hex.to_string()), "duplicate vector at active.tsv:{i}");

        let bytes = decode_hex(hex).expect("decode hex");
        let got = register(&bytes);
        active_total += 1;
        if got.is_ok() {
            active_accept += 1;
        } else {
            active_reject += 1;
        }
        if got.is_ok() != lean_full {
            active_mismatch += 1;
            total_disagreements += 1;
            eprintln!(
                "DISAGREEMENT active.tsv case {i}: lean_full={lean_full} lean_pinned={lean_pinned} rust={got:?}"
            );
        }
        if matches!(got, Err(Error::ScopeHelperAlias)) {
            helper_alias_cases.push(i);
        }
        if lean_pinned != lean_full {
            s9_delta_cases.push((i, got.map(|_| ())));
        }
    }

    println!(
        "active.tsv: sha256={active_sha} total={active_total} accept={active_accept} reject={active_reject} disagreements={active_mismatch}"
    );
    println!("active.tsv s9_delta_cases (lean_pinned != lean_full):");
    for (idx, res) in &s9_delta_cases {
        println!("  case {idx}: rust={res:?}");
    }
    println!("active.tsv ScopeHelperAlias cases: {helper_alias_cases:?}");

    // 3. Optional raw positive binary vectors (e.g. payment.v1, payment.v2),
    // optional `--b3-delta <tsv>` stricter-Rust public-input-bound vectors,
    // and optional `--s12 <tsv>` S12 transcript-domain vectors.
    let mut i_arg = 2usize;
    let mut raw_idx = 0usize;
    let mut b3_mismatch = 0usize;
    let mut s12_mismatch = 0usize;
    while i_arg < args.len() {
        if args[i_arg] == "--s12" {
            let s12_path = args.get(i_arg + 1).expect("missing path after --s12");
            let raw = fs::read(s12_path).expect("read s12 tsv");
            let sha = sha256_hex(&raw);
            let text = String::from_utf8(raw).expect("utf-8 s12 tsv");
            let mut total = 0usize;
            let mut accept = 0usize;
            let mut reject = 0usize;
            for (line_idx, line) in text.lines().enumerate() {
                let mut fields = line.split('\t');
                let idx: usize = fields.next().expect("missing index").parse().expect("index");
                assert_eq!(idx, line_idx);
                let expected: bool = fields.next().expect("missing expected").parse().expect("bool");
                let label = fields.next().expect("missing label");
                let hex = fields.next().expect("missing hex");
                assert!(fields.next().is_none(), "extra column in s12 tsv at {line_idx}");
                assert!(seen.insert(hex.to_string()), "duplicate vector at s12:{line_idx}");
                let bytes = decode_hex(hex).expect("decode hex");
                let got = register(&bytes);
                total += 1;
                if got.is_ok() {
                    accept += 1;
                } else {
                    reject += 1;
                }
                if expected {
                    if got.is_err() {
                        s12_mismatch += 1;
                        total_disagreements += 1;
                        eprintln!("DISAGREEMENT s12 case {idx} ({label}): expected Ok, got {got:?}");
                    }
                } else if got != Err(Error::ScopeDomains) {
                    s12_mismatch += 1;
                    total_disagreements += 1;
                    eprintln!("DISAGREEMENT s12 case {idx} ({label}): expected Err(ScopeDomains), got {got:?}");
                }
            }
            println!(
                "s12_domains.tsv: sha256={sha} total={total} accept={accept} reject={reject} disagreements={s12_mismatch}"
            );
            i_arg += 2;
            continue;
        }
        if args[i_arg] == "--b3-delta" {
            let delta_path = args.get(i_arg + 1).expect("missing path after --b3-delta");
            let raw = fs::read(delta_path).expect("read b3 delta tsv");
            let sha = sha256_hex(&raw);
            let text = String::from_utf8(raw).expect("utf-8 b3 delta tsv");
            let mut total = 0usize;
            let mut both_accept = 0usize;
            let mut stricter_reject = 0usize;
            for (line_idx, line) in text.lines().enumerate() {
                let mut fields = line.split('\t');
                let idx: usize = fields.next().expect("missing index").parse().expect("index");
                assert_eq!(idx, line_idx);
                let lean_ok: bool = fields.next().expect("missing lean_ok").parse().expect("bool");
                let rust_ok: bool = fields.next().expect("missing rust_ok").parse().expect("bool");
                let pub_bytes: usize = fields.next().expect("missing pub_bytes").parse().expect("pub_bytes");
                let hex = fields.next().expect("missing hex");
                assert!(fields.next().is_none(), "extra column in b3 delta at {line_idx}");
                let bytes = decode_hex(hex).expect("decode hex");
                let val_ok = solmath_stark_air::validate(&bytes).is_ok();
                let got = register(&bytes);
                total += 1;
                if !val_ok && lean_ok {
                    b3_mismatch += 1;
                    eprintln!("B3 DELTA ERROR case {idx}: validate failed");
                }
                if rust_ok {
                    both_accept += 1;
                    if got.is_err() {
                        b3_mismatch += 1;
                        eprintln!("B3 DELTA ERROR case {idx} ({pub_bytes} B): expected Ok, got {got:?}");
                    }
                } else {
                    stricter_reject += 1;
                    if got != Err(Error::PublicTypes) {
                        b3_mismatch += 1;
                        eprintln!("B3 DELTA ERROR case {idx} ({pub_bytes} B): expected Err(PublicTypes), got {got:?}");
                    }
                }
            }
            println!(
                "b3_delta: sha256={sha} total={total} both_accept={both_accept} stricter_rust_reject={stricter_reject} mismatches={b3_mismatch}"
            );
            i_arg += 2;
            continue;
        }
        let path = &args[i_arg];
        let bytes = fs::read(path).expect("read raw vector");
        let sha = sha256_hex(&bytes);
        match register(&bytes) {
            Ok(info) => {
                println!(
                    "raw[{raw_idx}]: bytes={} sha256={sha} accept=true n_emit={} degree={}",
                    bytes.len(),
                    info.n_emit,
                    info.degree
                );
            }
            Err(e) => {
                total_disagreements += 1;
                eprintln!(
                    "DISAGREEMENT raw[{raw_idx}]: bytes={} sha256={sha} expected=true rust=Err({e:?})",
                    bytes.len()
                );
            }
        }
        raw_idx += 1;
        i_arg += 1;
    }

    // Verify all S9 delta cases are rejected specifically with Error::ScopeHelperAlias.
    let mut bad_alias = false;
    for (idx, res) in &s9_delta_cases {
        if *res != Err(Error::ScopeHelperAlias) {
            bad_alias = true;
            eprintln!(
                "ERROR: S9 delta case {idx} expected Err(Error::ScopeHelperAlias), got {res:?}"
            );
        }
    }

    println!(
        "total_distinct_tsv={} total_disagreements={total_disagreements}",
        seen.len()
    );

    if total_disagreements > 0 || bad_alias || b3_mismatch > 0 || s12_mismatch > 0 {
        ExitCode::FAILURE
    } else {
        ExitCode::SUCCESS
    }
}
