//! Command line for solmath-stark-explain.
//!
//! ```text
//! explain layout <air.bin> [--json]
//! explain proof  <air.bin> <public.bin> <proof.bin> [--json]
//! explain air    <air.bin> [--validate] [--json]
//! ```
//!
//! Exit status: 0 accepted, 1 rejected, 2 usage error or unreadable file.

use solmath_stark::layout::Layout;
use solmath_stark::AirBinding;
use solmath_stark_explain::json::Json;
use solmath_stark_explain::layout::{dump, sections};
use solmath_stark_explain::{explain_description, explain_proof};
use sha2::{Digest, Sha256};
use std::process::exit;

const USAGE: &str = "usage: explain layout <air.bin> [--json]\n       explain proof <air.bin> <public.bin> <proof.bin> [--json]\n       explain air <air.bin> [--validate] [--json]";

fn read(p: &str) -> Vec<u8> {
    std::fs::read(p).unwrap_or_else(|e| {
        eprintln!("{p}: {e}");
        exit(2)
    })
}

fn main() {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let json = args.iter().any(|a| a == "--json");
    let validate_only = args.iter().any(|a| a == "--validate");
    let pos: Vec<&str> = args.iter().filter(|a| !a.starts_with("--")).map(String::as_str).collect();
    if args.iter().any(|a| a.starts_with("--") && a != "--json" && a != "--validate") {
        eprintln!("{USAGE}");
        exit(2);
    }
    match pos.as_slice() {
        ["layout", air] => {
            let desc = read(air);
            let d = explain_description(&desc, false);
            if !d.accepted {
                print!("{}", if json { d.to_json().render() + "\n" } else { d.to_text() });
                exit(1);
            }
            let v = solmath_stark_air::view(&desc).expect("validated");
            let id: [u8; 32] = Sha256::digest(&desc).into();
            let cfg = solmath_stark_air::stark_config(&v, AirBinding::Hash(id));
            let lay = Layout::new(&cfg);
            if json {
                let secs = sections(&cfg, &lay)
                    .into_iter()
                    .map(|(s, start, len)| Json::obj().with("section", s.name().into()).with("offset", start.into()).with("bytes", len.into()))
                    .collect();
                let o = Json::obj()
                    .with("total_bytes", lay.proof_bytes.into())
                    .with("sections", Json::Arr(secs))
                    .with("opening_bytes_per_query", lay.opening.into());
                println!("{}", o.render());
            } else {
                print!("{}", dump(&cfg, &lay));
            }
        }
        ["proof", air, public, proof] => {
            let desc = read(air);
            let pb = read(public);
            let pf = read(proof);
            let r = explain_proof(&desc, &[&pb], &pf, None);
            print!("{}", if json { r.to_json().render() + "\n" } else { r.to_text() });
            exit(if r.accepted { 0 } else { 1 });
        }
        ["air", air] => {
            let desc = read(air);
            let r = explain_description(&desc, !validate_only);
            print!("{}", if json { r.to_json().render() + "\n" } else { r.to_text() });
            exit(if r.accepted { 0 } else { 1 });
        }
        _ => {
            eprintln!("{USAGE}");
            exit(2);
        }
    }
}
