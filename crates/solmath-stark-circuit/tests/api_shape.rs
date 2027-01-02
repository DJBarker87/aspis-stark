//! The Fibonacci example from the README compiles against the API.
use solmath_stark_circuit::*;

#[test]
fn fibonacci_sketch_builds() {
    let mut c = Circuit::new(rows(256));
    let (a, b) = (c.column("a"), c.column("b"));
    let [p0, p1, out] = c.public_inputs();
    c.on_first_row(a.eq(p0));
    c.on_first_row(b.eq(p1));
    c.on_transition(a.next().eq(b));
    c.on_transition(b.next().eq(a + b));
    c.on_last_row(b.eq(out));
    assert_eq!(c.constraints().len(), 5);
    assert_eq!(c.constraints()[3].name, "b.next = a + b");
    assert_eq!(c.constraints()[0].name, "a = pub0");
}

#[test]
fn gadget_scopes_namespace_columns() {
    fn square(c: &mut Circuit, x: Expr) -> Expr {
        c.scope("square", |c| {
            let y = c.column("y");
            c.on_every_row(y.eq(x.clone() * x)).named("y = x^2");
            y.cur()
        })
    }
    let mut c = Circuit::new(rows(1000));
    assert_eq!(c.rows().count(), 1024);
    let x = c.column("x");
    let y = square(&mut c, x.cur());
    c.on_last_row(y.eq(4u32));
    assert_eq!(c.column_names()[1], "square.y");
    assert_eq!(c.constraints()[0].name, "y = x^2");
}
