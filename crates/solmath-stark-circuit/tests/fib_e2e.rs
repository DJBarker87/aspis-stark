use solmath_stark_circuit::*;

#[test]
fn fib_end_to_end() {
    let mut c = Circuit::new(rows(256));
    let (a, b) = (c.column("a"), c.column("b"));
    let [p0, p1, out] = c.public_inputs();
    c.on_first_row(a.eq(p0));
    c.on_first_row(b.eq(p1));
    c.on_transition(a.next().eq(b));
    c.on_transition(b.next().eq(a + b));
    c.on_last_row(b.eq(out));
    let k = c.compile().unwrap();
    println!("{}", k.report);
    let tr = c.witness(&Inputs::new().set("pub0", 2).set("pub1", 3)).unwrap();
    assert!(c.check(&tr).ok());
    let p = k.prove_with_seed(&c, &tr, [7; 32]).unwrap();
    println!("proof {} bytes in {:.2} s", p.bytes.len(), p.seconds);
    assert_eq!(p.bytes.len(), k.report.proof_bytes);
    assert!(k.verify(&p.publics, &p.bytes));
    let mut bad = p.publics.clone();
    bad[2] ^= 1;
    assert!(!k.verify(&bad, &p.bytes));
    let mut t2 = tr.clone();
    t2.set(b, 17, 5);
    let e = k.prove(&c, &t2).unwrap_err();
    println!("{e}");
}
