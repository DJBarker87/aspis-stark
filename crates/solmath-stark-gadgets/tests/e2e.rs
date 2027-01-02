//! Poseidon2 and Merkle gadgets end to end: compile, prove, verify, tamper.
mod common;
use solmath_stark_circuit::*;
use solmath_stark_gadgets::*;
use common::*;

#[test]
fn hash_end_to_end() {
    let mut c = Circuit::new(rows(256));
    let u = Poseidon2Unit::new(&mut c, "p2");
    let m = Wire::inputs("m", 20);
    let d = hash(&mut c, &u, 9, &m);
    let out: [PublicInput; 10] = std::array::from_fn(|j| c.public_input(&format!("digest{j}")));
    for j in 0..10 {
        let cell = d[j].cell_ref().unwrap();
        c.on_row(cell.row, cell.col.eq(out[j]));
    }
    u.finish(&mut c);
    let mut rng = Rng(5);
    let inp = Inputs::new().set_vec("m", (0..20).map(|_| rng.m31()).collect());
    end_to_end("hash of 20 elements", &c, &inp, (u.col(3), 16));
}

fn input_col(c: &mut Circuit, name: &str) -> Column {
    let col = c.column(name);
    let n = name.to_string();
    c.assign(col, move |ctx| ctx.input_vec(&n)[ctx.row()]);
    col
}

/// The row-wise gadgets in one circuit: every gadget's constraints proved
/// together, with a public input bound to an output.
#[test]
fn basics_end_to_end() {
    let r = 256;
    let mut c = Circuit::new(rows(r));
    let (x, y, bit) = (input_col(&mut c, "x"), input_col(&mut c, "y"), input_col(&mut c, "bit"));
    let all = On::EveryRow;
    let s = select(&mut c, "sel", &all, &Val::col(bit), &Val::col(x), &Val::col(y));
    let z = is_zero(&mut c, "z", &all, &s);
    let eq = is_equal(&mut c, "eq", &all, &Val::col(x), &Val::col(y));
    conditional_equal(&mut c, "ce", &all, &eq, &Val::col(x), &Val::col(y));
    let lt = less_than(&mut c, "lt", &all, &Val::col(x), &Val::col(y), 20);
    let out = c.column("out");
    let (zf, ef, lf) = (z.eval_fn(), eq.eval_fn(), lt.eval_fn());
    c.assign(out, move |ctx| (zf(ctx, ctx.row()) + 2 * lf(ctx, ctx.row()) + 4 * ef(ctx, ctx.row())) % P);
    c.on_every_row(out.eq(z.expr() + 2u32 * lt.expr() + 4u32 * eq.expr())).named("out binding");
    let p = c.public_input("out_last");
    c.on_last_row(out.eq(p));
    let mut rng = Rng(11);
    let xs: Vec<u32> = (0..r).map(|i| if i % 9 == 0 { 0 } else { (rng.next() % (1 << 20)) as u32 }).collect();
    let ys: Vec<u32> = (0..r).map(|i| if i % 7 == 0 { xs[i] } else { (rng.next() % (1 << 20)) as u32 }).collect();
    let inp = Inputs::new()
        .set_vec("x", xs)
        .set_vec("y", ys)
        .set_vec("bit", (0..r).map(|_| (rng.next() & 1) as u32).collect());
    end_to_end("row-wise gadgets", &c, &inp, (c.column_by_name("lt.top").unwrap(), 3));
}

/// 64-bit limbed amounts: `amount64`, `add_no_overflow`, `conserve`, plus
/// vertical `amount_rows` and `conserve_rows` end to end.
#[test]
fn amounts_end_to_end() {
    let r = 256;
    let mut c = Circuit::new(rows(r));
    let on = On::Row(0);
    let ac: [Column; 4] = std::array::from_fn(|j| input_col(&mut c, &format!("a{j}")));
    let bc: [Column; 4] = std::array::from_fn(|j| input_col(&mut c, &format!("b{j}")));
    let a = amount64(&mut c, "a", &on, ac.map(Val::col));
    let b = amount64(&mut c, "b", &on, bc.map(Val::col));
    let sum = add_no_overflow(&mut c, "add", &on, &a, &b);
    conserve(&mut c, "cons", &on, &[a, b], &[sum.clone()]);
    let p: [PublicInput; 4] = std::array::from_fn(|j| c.public_input(&format!("sum{j}")));
    for j in 0..4 {
        c.on_row(0, sum.limbs[j].expr().eq(p[j]));
    }
    let (av, bv) = (0x1234_5678_9abc_def0u64, 0x0fed_cba9_8765_4321u64);
    let sv = av + bv;
    let mut inp = Inputs::new();
    for j in 0..4 {
        let mut va = vec![0u32; r];
        let mut vb = vec![0u32; r];
        va[0] = limbs_of(av)[j];
        vb[0] = limbs_of(bv)[j];
        inp = inp.set_vec(&format!("a{j}"), va).set_vec(&format!("b{j}"), vb).set(&format!("sum{j}"), limbs_of(sv)[j]);
    }
    end_to_end("amount64 + add_no_overflow + conserve", &c, &inp, (c.column_by_name("add.carry[0]").unwrap(), 0));
}

#[test]
fn transfer_and_hash_chain_demos_end_to_end() {
    // Vertical 64-bit transfer demo.
    let mut c = Circuit::new(rows(256));
    let names = ["in1", "in2", "out1", "out2"];
    let cols: Vec<Column> = names
        .iter()
        .map(|n| {
            let col = c.column(n);
            let s = n.to_string();
            c.assign(col, move |ctx| if ctx.row() < LIMBS { ctx.input_vec(&s)[ctx.row()] } else { 0 });
            col
        })
        .collect();
    for (n, &col) in names.iter().zip(&cols) {
        amount_rows(&mut c, &format!("{n}.range"), &Val::col(col), 0);
    }
    conserve_rows(&mut c, "conserve", &cols[..2], &cols[2..], 0);
    let po: [PublicInput; 4] = std::array::from_fn(|j| c.public_input(&format!("out1_{j}")));
    for (j, &p) in po.iter().enumerate() {
        c.on_row(j, cols[2].eq(p));
    }
    let (in1, in2, out1) = (0x8000_0000_0000_1234u64, 0x7000_0000_ffff_edccu64, 0x5555_5555_0000_0000u64);
    let out2 = ((in1 as u128 + in2 as u128) - out1 as u128) as u64;
    let mut inp = Inputs::new()
        .set_vec("in1", limbs_of(in1).to_vec())
        .set_vec("in2", limbs_of(in2).to_vec())
        .set_vec("out1", limbs_of(out1).to_vec())
        .set_vec("out2", limbs_of(out2).to_vec());
    for (j, &v) in limbs_of(out1).iter().enumerate() {
        inp = inp.set(&format!("out1_{j}"), v);
    }
    end_to_end("range-checked transfer demo", &c, &inp, (c.column_by_name("conserve.carry").unwrap(), 1));

    // Hash-chain of length 16.
    use solmath_stark_gadgets::poseidon::native_hash;
    let k = 16usize;
    let dom = 0x4348_4149u32;
    let mut hc = Circuit::new(rows(16 * k));
    let u = Poseidon2Unit::new(&mut hc, "p2");
    let sp: [PublicInput; 10] = std::array::from_fn(|j| hc.public_input(&format!("start{j}")));
    let ep: [PublicInput; 10] = std::array::from_fn(|j| hc.public_input(&format!("end{j}")));
    let mut cur: Digest = std::array::from_fn(|j| Wire::input_at("start", j));
    for step in 0..k {
        let next = hash(&mut hc, &u, dom, &cur);
        if step == 0 {
            for (j, &p) in sp.iter().enumerate() {
                hc.on_row(0, u.col(j).eq(p));
            }
        }
        cur = next;
    }
    for (j, &p) in ep.iter().enumerate() {
        let cell = cur[j].cell_ref().unwrap();
        hc.on_row(cell.row, cell.col.eq(p));
    }
    u.finish(&mut hc);
    let start: [u32; 10] = std::array::from_fn(|j| 100 + j as u32);
    let mut end = start;
    for _ in 0..k {
        end = native_hash(dom, &end);
    }
    let mut hinp = Inputs::new().set_vec("start", start.to_vec());
    for j in 0..10 {
        hinp = hinp.set(&format!("start{j}"), start[j]).set(&format!("end{j}"), end[j]);
    }
    end_to_end("hash chain (k = 16)", &hc, &hinp, (u.col(0), 16 * 8 + 11));
}

#[test]
fn merkle_depth_32_end_to_end() {
    use solmath_stark_gadgets::merkle::native_root;
    use solmath_stark_gadgets::poseidon::native_hash;
    let depth = 32;
    let d = MerkleDomains::default();
    let mut c = Circuit::new(rows(16 * (depth + 1)));
    let u = Poseidon2Unit::new(&mut c, "p2");
    let root: [PublicInput; 10] = std::array::from_fn(|j| c.public_input(&format!("root{j}")));
    let leaf = Wire::inputs("leaf", 3);
    let path = MerklePath::from_inputs("path", depth);
    merkle_membership(&mut c, &u, "merkle", &root, &leaf, &path, depth, d);
    u.finish(&mut c);
    let mut rng = Rng(12);
    let lv: Vec<u32> = (0..3).map(|_| rng.m31()).collect();
    let idx = rng.next() & 0xffff_ffff;
    let sibs: Vec<[u32; 10]> = (0..depth).map(|_| rng.digest()).collect();
    let rt = native_root(d.node, &native_hash(d.leaf, &lv), idx, &sibs);
    let mut inp = Inputs::new()
        .set_vec("leaf", lv)
        .set_vec("path.bits", (0..depth).map(|l| ((idx >> l) & 1) as u32).collect())
        .set_vec("path.siblings", sibs.iter().flatten().copied().collect());
    for j in 0..10 {
        inp = inp.set(&format!("root{j}"), rt[j]);
    }
    end_to_end("merkle membership, depth 32", &c, &inp, (u.col(12), 16 * 5 + 15));
}
