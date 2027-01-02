//! Helpers shared by the gadget tests.
#![allow(dead_code)]

use solmath_stark_circuit::{Circuit, Column, Report, Trace};

/// Deterministic xorshift generator.
pub struct Rng(pub u64);
impl Rng {
    pub fn next(&mut self) -> u64 {
        let mut x = self.0;
        x ^= x << 13;
        x ^= x >> 7;
        x ^= x << 17;
        self.0 = x;
        x
    }
    pub fn m31(&mut self) -> u32 {
        (self.next() % solmath_stark_circuit::P as u64) as u32
    }
    pub fn below(&mut self, n: u64) -> u64 {
        self.next() % n
    }
    pub fn digest(&mut self) -> [u32; 10] {
        std::array::from_fn(|_| self.m31())
    }
}

/// Names of the failing constraints of a report.
pub fn failing(r: &Report) -> Vec<String> {
    r.failures.iter().map(|f| f.name.clone()).collect()
}

/// Assert that the report names a failure whose name contains `needle`.
#[track_caller]
pub fn assert_fails_with(r: &Report, needle: &str) {
    assert!(!r.ok(), "expected a failure containing `{needle}`, the trace passed");
    assert!(
        r.failures.iter().any(|f| f.name.contains(needle)),
        "expected a failure containing `{needle}`, got:\n{r}"
    );
}

/// Every single-cell change test: for every cell of `cols` on `rows`, add
/// `delta` and check. Returns the cells whose change passed the checker.
pub fn single_cell_survivors(c: &Circuit, tr: &Trace, cols: &[Column], rows: std::ops::Range<usize>, delta: u32) -> Vec<(String, usize)> {
    let mut out = Vec::new();
    for &col in cols {
        for r in rows.clone() {
            let mut t = tr.clone();
            let v = t.get(col, r).unwrap();
            t.set(col, r, (v + delta) % solmath_stark_circuit::P);
            if c.check(&t).ok() {
                out.push((c.column_name(col).to_string(), r));
            }
        }
    }
    out
}

/// The columns of a circuit whose names start with `prefix`.
pub fn cols_with_prefix(c: &Circuit, prefix: &str) -> Vec<Column> {
    c.column_names().iter().filter(|n| n.starts_with(prefix)).map(|n| c.column_by_name(n).unwrap()).collect()
}

/// Compile, register, prove, verify; reject a tampered public input, tampered
/// proof bytes, and (through the checker and the prover) a trace with
/// `tamper` changed. Returns the compiled circuit's report text.
pub fn end_to_end(name: &str, c: &Circuit, inp: &solmath_stark_circuit::Inputs, tamper: (Column, usize)) -> String {
    use solmath_stark_circuit::*;
    let k = c.compile().unwrap_or_else(|e| panic!("{name}: {e}"));
    let report = format!("{}", k.report);
    println!("== {name}\n{report}");
    let tr = c.witness(inp).unwrap_or_else(|e| panic!("{name}: {e:?}"));
    let rep = c.check(&tr);
    assert!(rep.ok(), "{name}: {rep}");
    let p = k.prove_with_seed(c, &tr, [3; 32]).unwrap_or_else(|e| panic!("{name}: {e}"));
    println!("proved in {:.2} s, {} bytes", p.seconds, p.bytes.len());
    assert!(k.verify(&p.publics, &p.bytes), "{name}: honest proof rejected");
    if !p.publics.is_empty() {
        let mut bad = p.publics.clone();
        bad[0] = (bad[0] + 1) % P;
        assert!(!k.verify(&bad, &p.bytes), "{name}: wrong public input accepted");
    }
    for at in [20usize, p.bytes.len() / 2, p.bytes.len() - 7] {
        let mut pb = p.bytes.clone();
        pb[at] ^= 1;
        assert!(!k.verify(&p.publics, &pb), "{name}: proof with byte {at} flipped accepted");
    }
    let mut t2 = tr.clone();
    let v = t2.get(tamper.0, tamper.1).unwrap();
    t2.set(tamper.0, tamper.1, (v + 1) % P);
    match k.prove(c, &t2) {
        Err(ProveError::Check(r)) => assert!(!r.ok()),
        Err(e) => panic!("{name}: {e}"),
        Ok(_) => panic!("{name}: broken trace not refused"),
    }
    assert!(k.prove_unchecked(&t2, [4; 32]).is_err(), "{name}: prover accepted a broken trace");
    report
}
