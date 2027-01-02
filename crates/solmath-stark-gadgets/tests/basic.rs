//! Row-wise gadgets: positive tests, one negative test per constraint, and
//! a sweep of every single-cell change against a native oracle.
mod common;
use solmath_stark_circuit::*;
use solmath_stark_gadgets::*;
use common::*;

const R: usize = 256;

/// A column filled from the vector input `name`.
fn input_col(c: &mut Circuit, name: &str) -> Column {
    let col = c.column(name);
    let n = name.to_string();
    c.assign(col, move |ctx| ctx.input_vec(&n)[ctx.row()]);
    col
}

/// An output column bound to `v` on every row (witness: `v`'s native value).
fn output_col(c: &mut Circuit, name: &str, v: &Val) -> Column {
    let col = c.column(name);
    let f = v.eval_fn();
    c.assign(col, move |ctx| f(ctx, ctx.row()));
    c.on_every_row(col.eq(v.expr())).named(format!("{name} binding"));
    col
}

/// Every single-cell change (+1 and +2^20) to `cols` on rows `0..rows`:
/// whenever the checker accepts the changed trace, `oracle` must still hold
/// on every row (the statement is unchanged or still true).
fn sweep(c: &Circuit, tr: &Trace, cols: &[Column], rows: usize, oracle: &dyn Fn(&Trace, usize) -> bool) -> usize {
    let mut accepted = 0;
    for &col in cols {
        for r in 0..rows {
            for delta in [1u32, 1 << 20] {
                let mut t = tr.clone();
                let v = t.get(col, r).unwrap();
                t.set(col, r, (v + delta) % P);
                if c.check(&t).ok() {
                    accepted += 1;
                    for rr in 0..tr.rows() {
                        assert!(oracle(&t, rr), "change to {} row {r} (+{delta}) accepted but breaks the statement at row {rr}", c.column_name(col));
                    }
                }
            }
        }
    }
    accepted
}

fn get(t: &Trace, c: Column, r: usize) -> u32 {
    t.get(c, r).unwrap()
}

fn bump(t: &mut Trace, col: Column, r: usize, d: u32) {
    let v = t.get(col, r).unwrap();
    t.set(col, r, (v + d) % P);
}

#[test]
fn boolean_gadget() {
    let mut c = Circuit::new(rows(R));
    let b = input_col(&mut c, "b");
    boolean(&mut c, "b", &On::EveryRow, &Val::col(b));
    let mut rng = Rng(1);
    let v: Vec<u32> = (0..R).map(|_| (rng.next() & 1) as u32).collect();
    let tr = c.witness(&Inputs::new().set_vec("b", v)).unwrap();
    assert!(c.check(&tr).ok());
    let mut t = tr.clone();
    t.set(b, 5, 2);
    assert_fails_with(&c.check(&t), "b: boolean");
    sweep(&c, &tr, &[b], 16, &|t, r| get(t, b, r) <= 1);
}

#[test]
fn select_gadget() {
    let mut c = Circuit::new(rows(R));
    let (bit, a, b) = (input_col(&mut c, "bit"), input_col(&mut c, "a"), input_col(&mut c, "b"));
    let s = select(&mut c, "sel", &On::EveryRow, &Val::col(bit), &Val::col(a), &Val::col(b));
    let o = output_col(&mut c, "o", &s);
    let mut rng = Rng(2);
    let inp = Inputs::new()
        .set_vec("bit", (0..R).map(|_| (rng.next() & 1) as u32).collect())
        .set_vec("a", (0..R).map(|_| rng.m31()).collect())
        .set_vec("b", (0..R).map(|_| rng.m31()).collect());
    let tr = c.witness(&inp).unwrap();
    assert!(c.check(&tr).ok());
    let mut t = tr.clone();
    t.set(bit, 3, 2);
    assert_fails_with(&c.check(&t), "sel: bit: boolean");
    let mut t = tr.clone();
    bump(&mut t, o, 3, 1);
    assert_fails_with(&c.check(&t), "o binding");
    let oracle = |t: &Trace, r: usize| {
        let bt = get(t, bit, r);
        bt <= 1 && get(t, o, r) == if bt == 1 { get(t, a, r) } else { get(t, b, r) }
    };
    let acc = sweep(&c, &tr, &[bit, a, b, o], 16, &oracle);
    assert!(acc > 0, "changes to the unselected input are accepted (they do not alter the output)");
}

#[test]
fn is_zero_and_is_equal_gadgets() {
    let mut c = Circuit::new(rows(R));
    let (x, y) = (input_col(&mut c, "x"), input_col(&mut c, "y"));
    let z = is_zero(&mut c, "z", &On::EveryRow, &Val::col(x));
    let oz = output_col(&mut c, "oz", &z);
    let e = is_equal(&mut c, "e", &On::EveryRow, &Val::col(x), &Val::col(y));
    let oe = output_col(&mut c, "oe", &e);
    let mut rng = Rng(3);
    let xs: Vec<u32> = (0..R).map(|i| if i % 3 == 0 { 0 } else { rng.m31() }).collect();
    let ys: Vec<u32> = (0..R).map(|i| if i % 4 == 0 { xs[i] } else { rng.m31() }).collect();
    let tr = c.witness(&Inputs::new().set_vec("x", xs).set_vec("y", ys)).unwrap();
    assert!(c.check(&tr).ok());
    for r in 0..R {
        assert_eq!(get(&tr, oz, r), (get(&tr, x, r) == 0) as u32);
        assert_eq!(get(&tr, oe, r), (get(&tr, x, r) == get(&tr, y, r)) as u32);
    }
    // A wrong inverse at a nonzero row.
    let inv = c.column_by_name("z.inv").unwrap();
    let mut t = tr.clone();
    bump(&mut t, inv, 1, 1);
    assert_fails_with(&c.check(&t), "z: x * out = 0");
    let oracle = |t: &Trace, r: usize| {
        get(t, oz, r) == (get(t, x, r) == 0) as u32 && get(t, oe, r) == (get(t, x, r) == get(t, y, r)) as u32
    };
    let inv2 = c.column_by_name("e.inv").unwrap();
    sweep(&c, &tr, &[x, y, inv, inv2, oz, oe], 16, &oracle);
}

#[test]
fn conditional_equal_gadget() {
    let mut c = Circuit::new(rows(R));
    let (k, a, b) = (input_col(&mut c, "k"), input_col(&mut c, "a"), input_col(&mut c, "b"));
    conditional_equal(&mut c, "ce", &On::EveryRow, &Val::col(k), &Val::col(a), &Val::col(b));
    let mut rng = Rng(4);
    let ks: Vec<u32> = (0..R).map(|_| (rng.next() & 1) as u32).collect();
    let av: Vec<u32> = (0..R).map(|_| rng.m31()).collect();
    let bv: Vec<u32> = (0..R).map(|i| if ks[i] == 1 { av[i] } else { rng.m31() }).collect();
    let tr = c.witness(&Inputs::new().set_vec("k", ks).set_vec("a", av).set_vec("b", bv)).unwrap();
    assert!(c.check(&tr).ok());
    let r1 = (0..R).find(|&r| get(&tr, k, r) == 1).unwrap();
    let mut t = tr.clone();
    bump(&mut t, a, r1, 1);
    assert_fails_with(&c.check(&t), "ce: cond -> a = b");
    sweep(&c, &tr, &[k, a, b], 16, &|t, r| get(t, k, r) == 0 || get(t, a, r) == get(t, b, r));
}

#[test]
fn range_check_gadget() {
    for (bits, w) in [(30u32, 4u32), (16, 4), (10, 4), (7, 2), (30, 1), (1, 1)] {
        let mut c = Circuit::new(rows(R));
        let x = input_col(&mut c, "x");
        range_check_with(&mut c, "rc", &On::EveryRow, &Val::col(x), bits, w);
        let mut rng = Rng(5 + bits as u64);
        let mut xs: Vec<u32> = (0..R).map(|_| (rng.next() % (1u64 << bits)) as u32).collect();
        xs[0] = 0;
        xs[1] = ((1u64 << bits) - 1) as u32;
        // Row 2 has digit 1 nonzero for the digit test below.
        if bits > w {
            xs[2] = (1 << w) | 3;
        }
        let tr = c.witness(&Inputs::new().set_vec("x", xs)).unwrap();
        assert!(c.check(&tr).ok(), "bits {bits}");
        // Out of range by one.
        let mut t = tr.clone();
        t.set(x, 1, (1u32 << bits) % P);
        assert!(!c.check(&t).ok());
        // Recomposition alone.
        let mut t = tr.clone();
        bump(&mut t, x, 5, 1);
        assert_fails_with(&c.check(&t), "rc: recomposition");
        if bits > w {
            // Digit 0 alone out of range: d0 += 2^w, d1 -= 1 keeps the sum.
            let d0 = c.column_by_name("rc.digit[0]").unwrap();
            let d1 = c.column_by_name("rc.digit[1]").unwrap();
            let mut t = tr.clone();
            bump(&mut t, d0, 2, 1 << w);
            bump(&mut t, d1, 2, P - 1);
            let rep = c.check(&t);
            assert_fails_with(&rep, "rc: digit 0 in");
            assert!(!rep.failures.iter().any(|f| f.name.contains("recomposition")), "{rep}");
        }
        let mut cols = vec![x];
        cols.extend(cols_with_prefix(&c, "rc."));
        sweep(&c, &tr, &cols, 8, &|t, r| (get(t, x, r) as u64) < (1u64 << bits));
    }
}

#[test]
fn less_than_gadget() {
    let bits = 20;
    let mut c = Circuit::new(rows(R));
    let (a, b) = (input_col(&mut c, "a"), input_col(&mut c, "b"));
    let lt = less_than(&mut c, "lt", &On::EveryRow, &Val::col(a), &Val::col(b), bits);
    let o = output_col(&mut c, "o", &lt);
    let mut rng = Rng(6);
    let mut av: Vec<u32> = (0..R).map(|_| (rng.next() % (1 << bits)) as u32).collect();
    let mut bv: Vec<u32> = (0..R).map(|i| if i % 5 == 0 { av[i] } else { (rng.next() % (1 << bits)) as u32 }).collect();
    av[1] = 0;
    bv[1] = (1 << bits) - 1;
    av[2] = (1 << bits) - 1;
    bv[2] = 0;
    let tr = c.witness(&Inputs::new().set_vec("a", av).set_vec("b", bv)).unwrap();
    assert!(c.check(&tr).ok());
    for r in 0..R {
        assert_eq!(get(&tr, o, r), (get(&tr, a, r) < get(&tr, b, r)) as u32);
    }
    let top = c.column_by_name("lt.top").unwrap();
    let mut t = tr.clone();
    t.set(top, 7, 2);
    assert!(!c.check(&t).ok());
    let mut t = tr.clone();
    bump(&mut t, a, 3, 1 << bits);
    assert_fails_with(&c.check(&t), "lt.a: recomposition");
    let mut cols = vec![a, b, o, top];
    cols.extend(cols_with_prefix(&c, "lt."));
    sweep(&c, &tr, &cols, 6, &|t, r| {
        let (x, y) = (get(t, a, r), get(t, b, r));
        x < (1 << bits) && y < (1 << bits) && get(t, o, r) == (x < y) as u32
    });
}

fn amount_inputs(c: &mut Circuit, name: &str) -> (Amount64, [Column; 4]) {
    let cols: [Column; 4] = std::array::from_fn(|j| input_col(c, &format!("{name}{j}")));
    (amount64(c, name, &On::EveryRow, cols.map(Val::col)), cols)
}

fn value(t: &Trace, cols: &[Column; 4], r: usize) -> u128 {
    (0..4).map(|j| (get(t, cols[j], r) as u128) << (16 * j)).sum()
}

#[test]
fn conserve_gadget() {
    let mut c = Circuit::new(rows(R));
    let (i1, c1) = amount_inputs(&mut c, "in1_");
    let (i2, c2) = amount_inputs(&mut c, "in2_");
    let (o1, d1) = amount_inputs(&mut c, "out1_");
    let (o2, d2) = amount_inputs(&mut c, "out2_");
    conserve(&mut c, "cons", &On::EveryRow, &[i1, i2], &[o1, o2]);
    let mut rng = Rng(7);
    let mut vals = [vec![], vec![], vec![], vec![]];
    for r in 0..R {
        let a = rng.next() >> 1;
        let b = if r % 7 == 0 { u64::MAX >> 1 } else { rng.next() >> 1 };
        let total = a as u128 + b as u128;
        let o1 = (rng.next() as u128 % (total + 1)).min(u64::MAX as u128) as u64;
        let o2 = (total - o1 as u128) as u64;
        for (k, v) in [a, b, o1, o2].into_iter().enumerate() {
            vals[k].push(v);
        }
    }
    let mut inp = Inputs::new();
    for (k, n) in ["in1_", "in2_", "out1_", "out2_"].iter().enumerate() {
        for j in 0..4 {
            inp = inp.set_vec(&format!("{n}{j}"), vals[k].iter().map(|&v| limbs_of(v)[j]).collect());
        }
    }
    let tr = c.witness(&inp).unwrap();
    assert!(c.check(&tr).ok(), "{}", c.check(&tr));
    // Moving one unit between limbs of one amount breaks a limb equation.
    let mut t = tr.clone();
    bump(&mut t, c1[1], 0, 1);
    let rep = c.check(&t);
    assert!(rep.failures.iter().any(|f| f.name.starts_with("cons: limb")), "{rep}");
    // A carry outside its range.
    let k0 = c.column_by_name("cons.carry[0]").unwrap();
    let mut t = tr.clone();
    t.set(k0, 0, 3);
    assert_fails_with(&c.check(&t), "cons: carry 0 in -2..=2");
    // A limb out of range.
    let mut t = tr.clone();
    t.set(d2[0], 0, 1 << 16);
    assert_fails_with(&c.check(&t), "out2_.limb[0]: recomposition");
    // Top-limb equation: change the top limbs of one input and one output equally.
    let mut t = tr.clone();
    bump(&mut t, c2[3], 1, 1);
    let rep = c.check(&t);
    assert_fails_with(&rep, "cons: limb 3");
    let mut cols = vec![];
    for cs in [&c1, &c2, &d1, &d2] {
        cols.extend_from_slice(cs);
    }
    cols.extend(cols_with_prefix(&c, "cons."));
    sweep(&c, &tr, &cols, 3, &|t, r| {
        let ok = (0..4).all(|j| [&c1, &c2, &d1, &d2].iter().all(|cs| get(t, cs[j], r) < (1 << 16)));
        ok && value(t, &c1, r) + value(t, &c2, r) == value(t, &d1, r) + value(t, &d2, r)
    });
}

#[test]
fn add_no_overflow_gadget() {
    let mut c = Circuit::new(rows(R));
    let (a, ca) = amount_inputs(&mut c, "a");
    let (b, cb) = amount_inputs(&mut c, "b");
    let s = add_no_overflow(&mut c, "add", &On::EveryRow, &a, &b);
    let so: [Column; 4] = std::array::from_fn(|j| output_col(&mut c, &format!("s{j}"), &s.limbs[j]));
    let mut rng = Rng(8);
    let mut av = vec![];
    let mut bv = vec![];
    for r in 0..R {
        let x = rng.next() >> 1;
        let y = if r % 5 == 0 { u64::MAX - x } else { rng.next() >> 1 };
        av.push(x);
        bv.push(y);
    }
    let mut inp = Inputs::new();
    for j in 0..4 {
        inp = inp.set_vec(&format!("a{j}"), av.iter().map(|&v| limbs_of(v)[j]).collect());
        inp = inp.set_vec(&format!("b{j}"), bv.iter().map(|&v| limbs_of(v)[j]).collect());
    }
    let tr = c.witness(&inp).unwrap();
    assert!(c.check(&tr).ok(), "{}", c.check(&tr));
    for r in 0..R {
        assert_eq!(value(&tr, &so, r), av[r] as u128 + bv[r] as u128);
    }
    let k1 = c.column_by_name("add.carry[1]").unwrap();
    let mut t = tr.clone();
    t.set(k1, 0, 2);
    assert_fails_with(&c.check(&t), "add: carry 1 boolean");
    // Overflow: a + b = 2^64 has no witness; the witness generator's sum
    // limbs are reduced, and the top limb's range check fails.
    let mut inp2 = Inputs::new();
    for j in 0..4 {
        inp2 = inp2.set_vec(&format!("a{j}"), (0..R).map(|_| limbs_of(u64::MAX)[j]).collect());
        inp2 = inp2.set_vec(&format!("b{j}"), (0..R).map(|_| limbs_of(1)[j]).collect());
    }
    let t = c.witness(&inp2).unwrap();
    assert!(!c.check(&t).ok());
    let mut cols = vec![];
    for cs in [&ca, &cb, &so] {
        cols.extend_from_slice(cs);
    }
    cols.extend(cols_with_prefix(&c, "add."));
    sweep(&c, &tr, &cols, 2, &|t, r| {
        let ok = (0..4).all(|j| [&ca, &cb, &so].iter().all(|cs| get(t, cs[j], r) < (1 << 16)));
        ok && value(t, &ca, r) + value(t, &cb, r) == value(t, &so, r)
    });
}

#[test]
fn vertical_amounts_and_conservation() {
    // Four amounts in four columns, limb j on row 8 + j.
    let first = 8;
    let mut c = Circuit::new(rows(R));
    let names = ["in1", "in2", "out1", "out2"];
    let cols: Vec<Column> = names.iter().map(|n| input_col(&mut c, n)).collect();
    for (k, n) in names.iter().enumerate() {
        amount_rows(&mut c, &format!("{n}.range"), &Val::col(cols[k]), first);
    }
    conserve_rows(&mut c, "cons", &cols[..2], &cols[2..], first);
    let (a, b) = (0x1234_5678_9abc_def0u64, 0x0fed_cba9_8765_4321u64);
    let o1 = 0x0777_0000_1111_2222u64;
    let o2 = ((a as u128 + b as u128) - o1 as u128) as u64;
    let mut inp = Inputs::new();
    for (k, v) in [a, b, o1, o2].iter().enumerate() {
        let mut col = vec![0u32; R];
        for j in 0..4 {
            col[first + j] = limbs_of(*v)[j];
        }
        inp = inp.set_vec(names[k], col);
    }
    let tr = c.witness(&inp).unwrap();
    assert!(c.check(&tr).ok(), "{}", c.check(&tr));
    let mut t = tr.clone();
    bump(&mut t, cols[0], first + 2, 1);
    let rep = c.check(&t);
    assert!(rep.failures.iter().any(|f| f.name.starts_with("cons:")), "{rep}");
    let mut t = tr.clone();
    t.set(cols[3], first, 1 << 16);
    assert!(!c.check(&t).ok());
    let k = c.column_by_name("cons.carry").unwrap();
    let mut t = tr.clone();
    bump(&mut t, k, first + 3, 1);
    assert!(!c.check(&t).ok());
    let vert = |t: &Trace, col: Column| -> u128 { (0..4).map(|j| (get(t, col, first + j) as u128) << (16 * j)).sum() };
    let mut sc = cols.clone();
    sc.push(k);
    for n in names {
        sc.extend(cols_with_prefix(&c, &format!("{n}.range")));
    }
    let mut accepted = 0;
    for &col in &sc {
        for r in first..first + 4 {
            let mut t = tr.clone();
            bump(&mut t, col, r, 1);
            if c.check(&t).ok() {
                accepted += 1;
                let ok = cols.iter().all(|&cc| (0..4).all(|j| get(&t, cc, first + j) < (1 << 16)));
                assert!(ok && vert(&t, cols[0]) + vert(&t, cols[1]) == vert(&t, cols[2]) + vert(&t, cols[3]));
            }
        }
    }
    assert_eq!(accepted, 0);
}
