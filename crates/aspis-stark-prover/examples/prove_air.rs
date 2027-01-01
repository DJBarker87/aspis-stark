//! Proves a trace against an AIR description and writes the proof.
//!
//! ```text
//! prove_air prove  <air.bin> <trace.bin> <public.bin> <proof.bin>
//! prove_air verify <air.bin> <public.bin> <proof.bin>
//! prove_air demo   <fib|chain> <log_rows> <log_blowup> <queries> <out-dir>
//! ```
//!
//! `air.bin` is an AIR description (AIR-FORMAT.md), `trace.bin` a trace file
//! (`aspis_stark_prover::trace`), `public.bin` the public-input buffer (one piece). A
//! description with a mask column is proved with a zero mask (`demo::ZeroMask`) and verified
//! with the core's `NoZk` weights. Leaf salts come from 32 bytes of `/dev/urandom`.
//! `demo` writes `air.bin`, `trace.bin` and `public.bin` of the Fibonacci or the Poseidon2
//! chain AIR.

use aspis_stark::{Digest32, NoZk};
use aspis_stark_air::builder::encode;
use aspis_stark_prover::air::{config_from_air, prove_air, AirEvaluator, AirRandomness};
use aspis_stark_prover::demo::{chain_air_tight, chain_trace, fib_air, fib_trace, pub_bytes};
use aspis_stark_prover::trace::TraceFile;
use aspis_stark_prover::Sha256;
use std::io::Read;
use std::path::Path;
use std::process::exit;

fn read(p: &str) -> Vec<u8> {
    std::fs::read(p).unwrap_or_else(|e| {
        eprintln!("{p}: {e}");
        exit(2)
    })
}

fn verify(air_b: &[u8], public: &[u8], proof: &[u8]) -> Result<(), aspis_stark::Error> {
    let air = aspis_stark_air::view(air_b).map_err(|_| aspis_stark::Error::Config)?;
    let cfg = config_from_air(&air, Sha256.digest(&[air_b]));
    aspis_stark::verify(&cfg, &[public], proof, &AirEvaluator { air }, &NoZk, Sha256)
}

fn main() {
    let a: Vec<String> = std::env::args().collect();
    match a.get(1).map(String::as_str) {
        Some("prove") if a.len() == 6 => {
            let air_b = read(&a[2]);
            let tr = TraceFile::decode(&read(&a[3])).unwrap_or_else(|e| {
                eprintln!("trace: {e:?}");
                exit(2)
            });
            let public = read(&a[4]);
            let _air = aspis_stark_air::view(&air_b).unwrap_or_else(|e| {
                eprintln!("air: {e:?}");
                exit(2)
            });
            let mut seed = [0u8; 32];
            std::fs::File::open("/dev/urandom").and_then(|mut f| f.read_exact(&mut seed)).expect("urandom");
            let t = std::time::Instant::now();
            match prove_air(&air_b, &[&public], &tr.base, &tr.c1_ext, &AirRandomness::Seed(seed), false, Sha256) {
                Ok((proof, tm)) => {
                    std::fs::write(&a[5], &proof).expect("write proof");
                    eprintln!("proof {} bytes in {:.3} s ({tm:?})", proof.len(), t.elapsed().as_secs_f64());
                }
                Err(e) => {
                    eprintln!("prove: {e:?}");
                    exit(1)
                }
            }
        }
        Some("verify") if a.len() == 5 => match verify(&read(&a[2]), &read(&a[3]), &read(&a[4])) {
            Ok(()) => eprintln!("accepted"),
            Err(e) => {
                eprintln!("rejected: {e:?}");
                exit(1)
            }
        },
        Some("demo") if a.len() == 7 => {
            let n: u8 = a[3].parse().expect("log_rows");
            let b: u8 = a[4].parse().expect("log_blowup");
            let q: u8 = a[5].parse().expect("queries");
            let (desc, base, pv) = match a[2].as_str() {
                "fib" => {
                    let (t, pv) = fib_trace(n as u32, 2, 3);
                    (fib_air(n, b, q, true), t, pv.to_vec())
                }
                "chain" => {
                    let init: [u32; 24] = core::array::from_fn(|i| 1000 + 17 * i as u32);
                    let (t, pv) = chain_trace(n, init);
                    (chain_air_tight(n, b, q, true), t, pv)
                }
                _ => {
                    eprintln!("demo: fib or chain");
                    exit(2)
                }
            };
            let dir = Path::new(&a[6]);
            std::fs::create_dir_all(dir).expect("out dir");
            std::fs::write(dir.join("air.bin"), encode(&desc)).unwrap();
            std::fs::write(dir.join("trace.bin"), TraceFile { log_rows: n as u32, base, c1_ext: vec![] }.encode()).unwrap();
            std::fs::write(dir.join("public.bin"), pub_bytes(&pv)).unwrap();
        }
        _ => {
            eprintln!("usage: prove_air prove <air> <trace> <public> <proof> | verify <air> <public> <proof> | demo <fib|chain> <n> <b> <q> <dir>");
            exit(2)
        }
    }
}
