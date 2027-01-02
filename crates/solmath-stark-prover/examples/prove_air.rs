//! Proves a trace against an AIR description and writes the proof.
//!
//! ```text
//! prove_air prove  <air.bin> <trace.bin> <public.bin> <proof.bin>
//! prove_air verify <air.bin> <public.bin> <proof.bin>
//! prove_air demo   <fib|chain|masked-fib|masked-chain> <log_rows> <log_blowup> <queries> <out-dir>
//! ```
//!
//! `air.bin` is an AIR description (AIR-FORMAT.md), `trace.bin` a trace file
//! (`solmath_stark_prover::trace`), `public.bin` the public-input buffer (one piece). The
//! validated header selects the mask weights. Each proof uses a fresh OS seed.
//! See `MASKING.md` for the scope of prefix masking.
//! `demo` writes `air.bin`, `trace.bin` and `public.bin` of the Fibonacci or the Poseidon2
//! chain AIR.

use solmath_stark::Digest32;
use solmath_stark_air::builder::encode;
use solmath_stark_prover::air::{try_prove_air_fresh, AirEvaluator};
use solmath_stark_prover::demo::{chain_air_tight, chain_trace, fib_air, fib_trace, masked_chain, masked_fib, pub_bytes};
use solmath_stark_prover::trace::TraceFile;
use solmath_stark_prover::Sha256;
use std::io::Read;
use std::path::Path;
use std::process::exit;

fn read(p: &str) -> Vec<u8> {
    std::fs::read(p).unwrap_or_else(|e| {
        eprintln!("{p}: {e}");
        exit(2)
    })
}

fn verify(air_b: &[u8], public: &[u8], proof: &[u8]) -> Result<(), solmath_stark::Error> {
    solmath_stark_air::validate(air_b).map_err(|_| solmath_stark::Error::Config)?;
    let air = solmath_stark_air::view(air_b).map_err(|_| solmath_stark::Error::Config)?;
    let cfg = solmath_stark_air::stark_config(&air, solmath_stark::AirBinding::Hash(Sha256.digest(&[air_b])));
    solmath_stark::verify(&cfg, &[public], proof, &AirEvaluator { air }, &air.weights(), Sha256)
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
            let _air = solmath_stark_air::view(&air_b).unwrap_or_else(|e| {
                eprintln!("air: {e:?}");
                exit(2)
            });
            let mut rng = std::fs::File::open("/dev/urandom").expect("urandom");
            let t = std::time::Instant::now();
            match try_prove_air_fresh(&air_b, &[&public], &tr.base, &tr.c1_ext, false, Sha256, || {
                let mut seed = [0u8; 32];
                rng.read_exact(&mut seed)?;
                Ok::<[u8; 32], std::io::Error>(seed)
            }) {
                Ok(res) => {
                    std::fs::write(&a[5], &res.proof).expect("write proof");
                    eprintln!(
                        "proof {} bytes in {:.3} s (attempts={}, {:?})",
                        res.proof.len(),
                        t.elapsed().as_secs_f64(),
                        res.attempts,
                        res.timings
                    );
                }
                Err(e) => {
                    eprintln!("prove: {e:?}");
                    exit(1)
                }
            }
        }
        Some("verify") if a.len() == 5 => {
            let air_b = read(&a[2]);
            let public = read(&a[3]);
            let proof = read(&a[4]);
            match verify(&air_b, &public, &proof) {
                Ok(()) => eprintln!("accepted"),
                Err(_) => {
                    let report = solmath_stark_explain::explain_proof(&air_b, &[&public], &proof, None);
                    eprint!("{}", report.to_text());
                    exit(1)
                }
            }
        }
        Some("demo") if a.len() == 7 => {
            let n: u8 = a[3].parse().expect("log_rows");
            let b: u8 = a[4].parse().expect("log_blowup");
            let q: u8 = a[5].parse().expect("queries");
            let (desc, mut base, pv) = match a[2].as_str() {
                "masked-fib" => {
                    let (t, pv) = fib_trace((n - 1) as u32, 2, 3);
                    (masked_fib(n, b, q), t, pv.to_vec())
                }
                "masked-chain" => {
                    let (t, pv) = chain_trace(n - 1, core::array::from_fn(|i| 1000 + 17 * i as u32));
                    (masked_chain(n, b, q), t, pv)
                }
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
                    eprintln!("demo: fib, chain, masked-fib or masked-chain");
                    exit(2)
                }
            };
            if desc.masked {
                for column in &mut base { column.resize(1 << n, 0); }
            }
            let dir = Path::new(&a[6]);
            std::fs::create_dir_all(dir).expect("out dir");
            std::fs::write(dir.join("air.bin"), encode(&desc)).unwrap();
            std::fs::write(dir.join("trace.bin"), TraceFile { log_rows: n as u32, base, c1_ext: vec![] }.encode()).unwrap();
            std::fs::write(dir.join("public.bin"), pub_bytes(&pv)).unwrap();
        }
        _ => {
            eprintln!("usage: prove_air prove <air> <trace> <public> <proof> | verify <air> <public> <proof> | demo <fib|chain|masked-fib|masked-chain> <n> <b> <q> <dir>");
            exit(2)
        }
    }
}
