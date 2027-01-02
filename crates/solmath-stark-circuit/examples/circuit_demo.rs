//! Compile, register, check, prove and verify one of the demonstration circuits.
//!
//! ```text
//! circuit_demo <fibonacci|fibonacci-copy|range-check|cubic|poseidon-chain|merkle-path> [rows]
//! ```

use solmath_stark_circuit::demos::*;
use solmath_stark_circuit::*;
use std::process::exit;

fn main() {
    let a: Vec<String> = std::env::args().collect();
    let name = a.get(1).map(String::as_str).unwrap_or("fibonacci");
    let r: usize = a.get(2).and_then(|s| s.parse().ok()).unwrap_or(256);
    let (c, inp) = match name {
        "fibonacci" => fibonacci(r),
        "fibonacci-copy" => fibonacci_copy(r),
        "range-check" => range_check(r, 99),
        "cubic" => cubic(r),
        "poseidon-chain" => poseidon_chain(r),
        "merkle-path" => merkle_path(r, 0x5eed),
        _ => {
            eprintln!("usage: circuit_demo <fibonacci|fibonacci-copy|range-check|cubic|poseidon-chain|merkle-path> [rows]");
            exit(2)
        }
    };
    let t = std::time::Instant::now();
    let k = match c.compile() {
        Ok(k) => k,
        Err(e) => {
            println!("does not compile: {e}");
            exit(1)
        }
    };
    println!("compiled in {:.3} s; AIR id {}", t.elapsed().as_secs_f64(), hex(&k.id));
    println!("{}", k.report);
    let tr = match c.witness(&inp) {
        Ok(t) => t,
        Err(e) => {
            println!("witness: {e}");
            exit(1)
        }
    };
    match k.prove(&c, &tr) {
        Ok(p) => {
            println!("proved in {:.2} s: {} bytes", p.seconds, p.bytes.len());
            println!("verified: {}", k.verify(&p.publics, &p.bytes));
        }
        Err(e) => {
            println!("{e}");
            exit(1)
        }
    }
}

fn hex(b: &[u8]) -> String {
    b.iter().map(|x| format!("{x:02x}")).collect()
}
