//! Every demonstration circuit end to end: compile and register, witness,
//! checker, prove, verify, tampered public input and tampered proof rejected,
//! broken trace refused with the named-constraint report.
use solmath_stark_circuit::demos::*;
use solmath_stark_circuit::*;

fn run(name: &str, (c, inp): (Circuit, Inputs), tamper: Column, row: usize) {
    let k = c.compile().unwrap_or_else(|e| panic!("{name}: {e}"));
    println!("== {name}\n{}", k.report);
    solmath_stark_air::register(&k.description).unwrap();
    let tr = c.witness(&inp).unwrap_or_else(|e| panic!("{name}: {e}"));
    let rep = c.check(&tr);
    assert!(rep.ok(), "{name}: {rep}");
    let p = k.prove_with_seed(&c, &tr, [3; 32]).unwrap_or_else(|e| panic!("{name}: {e}"));
    println!("proved in {:.2} s, {} bytes", p.seconds, p.bytes.len());
    assert_eq!(p.bytes.len(), k.report.proof_bytes);
    assert!(k.verify(&p.publics, &p.bytes), "{name}: honest proof rejected");
    let mut bad = p.publics.clone();
    let last = bad.len() - 1;
    bad[last] = (bad[last] + 1) % P;
    assert!(!k.verify(&bad, &p.bytes), "{name}: wrong public input accepted");
    for at in [20usize, p.bytes.len() / 2, p.bytes.len() - 7] {
        let mut pb = p.bytes.clone();
        pb[at] ^= 1;
        assert!(!k.verify(&p.publics, &pb), "{name}: proof with byte {at} flipped accepted");
    }
    let mut t2 = tr.clone();
    let v = t2.get(tamper, row).unwrap();
    t2.set(tamper, row, v + 1);
    match k.prove(&c, &t2) {
        Err(ProveError::Check(r)) => {
            assert!(!r.ok());
            println!("broken trace refused:\n{}", r.failures[0]);
        }
        Err(e) => panic!("{name}: {e}"),
        Ok(_) => panic!("{name}: broken trace not refused"),
    }
    // The prover itself also refuses a broken trace when the checker is skipped.
    assert!(k.prove_unchecked(&t2, [4; 32]).is_err(), "{name}: prover accepted a broken trace");
}

fn col(c: &Circuit, n: &str) -> Column {
    c.column_by_name(n).unwrap()
}

#[test]
fn fibonacci_demo() {
    let d = fibonacci(256);
    let b = col(&d.0, "b");
    run("fibonacci", d, b, 17);
}

#[test]
fn fibonacci_copy_demo() {
    let d = fibonacci_copy(256);
    let b = col(&d.0, "b");
    run("fibonacci with copy links", d, b, 17);
}

#[test]
fn range_check_demo() {
    let d = range_check(256, 99);
    let b = col(&d.0, "bit[3]");
    run("range check", d, b, 40);
}

#[test]
fn cubic_demo() {
    let d = cubic(1024);
    let z = col(&d.0, "z");
    run("cubic", d, z, 500);
}

#[test]
fn poseidon_chain_demo() {
    let d = poseidon_chain(256);
    let s = col(&d.0, "hash.state[5]");
    run("poseidon2 chain", d, s, 37);
}

#[test]
fn merkle_path_demo() {
    let d = merkle_path(256, 0x5eed);
    let s = col(&d.0, "sibling[2]");
    run("merkle path", d, s, 16 * 3);
}
