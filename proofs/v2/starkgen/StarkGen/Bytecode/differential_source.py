"""Emit a standalone Rust comparison runner for a checkout of 9f251841626.

Compile stdout with rustc --edition=2021 -O. Run with agreement.tsv,
payment.v1, payment.v2 and active.tsv as the four arguments. Uses the registration
path only. Omit unrelated evaluator and verifier adapters to avoid linking
the whole workspace.
"""
from pathlib import Path
import sys

crates = Path(sys.argv[1]) / 'crates'
air = crates / 'aspis-stark-air/src'
print('#![allow(dead_code,unused_imports)]\nextern crate alloc;')
for name in ('air', 'sparse', 'format', 'interface', 'validate', 'register', 'cu', 'ok128'):
    base = crates / 'aspis-stark/src' if name == 'ok128' else air
    src = (base / f'{name}.rs').read_text()
    if name == 'air':
        src = src[:src.index('    /// Select opening weights')] + src[src.index('    pub fn active_rows'):]
    if name == 'sparse':
        src = src.replace('use crate::{format::*, Air, F};', 'use crate::{format::*, air::Air};')
        src = src.replace('use aspis_stark::masking::below;', '')
        src = src[:src.index('    pub(crate) fn gate(')] + src[src.index('    pub(crate) fn gate_cost'):]
    if name == 'register':
        # A second module for the one-rule S9 delta. Both PROV_COL checks
        # have passed. Compare before writing either LOGUP destination.
        anchor = "                let mut j = 0usize;\n                while j < k {\n                    prov[d + j]"
        assert src.count(anchor) == 1
        extra = """                if prov[rd_u16(ins, 17) as usize] == prov[rd_u16(ins, 23) as usize] {
                    return Err(Error::ScopeCopy);
                }
"""
        print('mod strengthened {\n' + src.replace(anchor, extra + anchor) + '\n}')
    if name == 'interface':
        src = 'use crate::air::Air;\n' + src[src.index('use crate::format::*;'):src.index('/// `ConstraintEvaluator::evaluate`')]
    print('mod ' + name + ' {\n' + src + '\n}')
print(r"""
fn main() {
    let mut args = std::env::args().skip(1);
    let file = std::fs::read_to_string(args.next().unwrap()).unwrap();
    let mut accepted = 0;
    let mut rejected = 0;
    let mut mismatch = 0;
    let mut seen = std::collections::HashSet::new();
    for (i,line) in file.lines().enumerate() {
        let mut fields = line.split('\t');
        assert_eq!(fields.next().unwrap().parse::<usize>().unwrap(), i);
        let expected = fields.next().unwrap().parse::<bool>().unwrap();
        let hex = fields.next().unwrap();
        assert!(seen.insert(hex));
        assert!(fields.next().is_none());
        let bytes: Vec<u8> = (0..hex.len()).step_by(2)
            .map(|k| u8::from_str_radix(&hex[k..k+2], 16).unwrap()).collect();
        let got = register::register(&bytes);
        assert_eq!(strengthened::register(&bytes).is_ok(), expected, "legacy {i}");
        if got.is_ok() { accepted += 1; } else { rejected += 1; }
        if got.is_ok() != expected {
            mismatch += 1;
            eprintln!("case {i} Lean {expected} Rust {:?}", got.err());
        }
    }
    println!("accepted {accepted}, rejected {rejected}, disagreements {mismatch}");
    assert_eq!(seen.len(), 6144);
    assert_eq!(mismatch, 0);
    for _ in 0..2 {
        let bytes = std::fs::read(args.next().unwrap()).unwrap();
        let info = register::register(&bytes).unwrap();
        strengthened::register(&bytes).unwrap();
        println!("payment {} bytes, {} constraints, degree {}", bytes.len(), info.n_emit, info.degree);
    }
    let file = std::fs::read_to_string(args.next().unwrap()).unwrap();
    let mut delta = Vec::new();
    let mut raw = 0;
    let mut revised = 0;
    for (i,line) in file.lines().enumerate() {
        let mut fields = line.split('\t');
        assert_eq!(fields.next().unwrap().parse::<usize>().unwrap(), i);
        let expected = fields.next().unwrap().parse::<bool>().unwrap();
        let pinned = fields.next().unwrap().parse::<bool>().unwrap();
        let hex = fields.next().unwrap();
        assert!(seen.insert(hex));
        assert!(fields.next().is_none());
        let bytes: Vec<u8> = (0..hex.len()).step_by(2)
            .map(|k| u8::from_str_radix(&hex[k..k+2], 16).unwrap()).collect();
        let before = register::register(&bytes);
        let after = strengthened::register(&bytes);
        assert_eq!(before.is_ok(), pinned, "pin {i} {:?}", before.err());
        assert_eq!(after.is_ok(), expected, "S9 {i} {:?}", after.err());
        if pinned { raw += 1; }
        if expected { revised += 1; }
        if pinned != expected {
            assert!(pinned && !expected);
            delta.push(i);
        }
    }
    println!("active accepted at pin {raw}, with S9 {revised}, pin vs new Lean {delta:?}");
    assert_eq!(seen.len(), 6144 + 451);
    assert_eq!(delta, [448,449,450]);
}
""")
