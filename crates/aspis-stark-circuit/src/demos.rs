//! Demonstration circuits written with the API, with their inputs.

use crate::*;

/// Fibonacci: `a' = b`, `b' = a + b`, initial values and final value public.
pub fn fibonacci(r: usize) -> (Circuit, Inputs) {
    fibonacci_rows(rows(r))
}

/// Mask exactly r logical rows, preserving the public endpoints.
pub fn masked_fibonacci(r: usize) -> (Circuit, Inputs) {
    let (mut c, input) = fibonacci_rows(active_rows(r));
    c.masked(true);
    (c, input)
}

fn fibonacci_rows(size: Rows) -> (Circuit, Inputs) {
    let mut c = Circuit::new(size);
    let (a, b) = (c.column("a"), c.column("b"));
    let [p0, p1, out] = c.public_inputs();
    c.on_first_row(a.eq(p0));
    c.on_first_row(b.eq(p1));
    c.on_transition(a.next().eq(b));
    c.on_transition(b.next().eq(a + b));
    c.on_last_row(b.eq(out));
    (c, Inputs::new().set("pub0", 2).set("pub1", 3))
}

/// Fibonacci with two copy links (`a[r + 1] = b[r]` holds on honest traces).
pub fn fibonacci_copy(r: usize) -> (Circuit, Inputs) {
    let (mut c, i) = fibonacci(r);
    let a = c.column_by_name("a").unwrap();
    let b = c.column_by_name("b").unwrap();
    c.copy(b.at(4), a.at(5));
    c.copy(a.at(100), b.at(99));
    (c, i)
}

/// Range check: a sequence `x` starts at a public value, ends at a public
/// value, and each step `x' - x` is a 16-bit number (16 Boolean columns).
pub fn range_check(r: usize, seed: u64) -> (Circuit, Inputs) {
    let mut c = Circuit::new(rows(r));
    let x = c.column("x");
    let bits: [Column; 16] = c.columns("bit");
    let start = c.public_input("start");
    let end = c.public_input("end");
    let steps = c.private_input("steps");
    for &b in &bits {
        c.on_every_row(b.cur().is_bool());
    }
    let mut d = Expr::zero();
    for (i, &b) in bits.iter().enumerate() {
        d = d + (1u32 << i) * b;
    }
    c.on_transition((x.next() - x).eq(d)).named("x.next - x = sum of bits");
    c.on_first_row(x.eq(start));
    c.on_last_row(x.eq(end));
    // Witness: x from the running sum of the steps, the bits from the step at each row.
    let sname = steps.clone();
    c.assign(x, move |ctx| {
        if ctx.row() == 0 {
            ctx.input("start")
        } else {
            (ctx.prev(x) as u64 + ctx.input_vec(&sname)[ctx.row() - 1] as u64) as u32 % P
        }
    });
    for (i, &b) in bits.iter().enumerate() {
        let sname = steps.clone();
        c.assign(b, move |ctx| {
            let s = ctx.input_vec(&sname);
            if ctx.row() < s.len() {
                (s[ctx.row()] >> i) & 1
            } else {
                0
            }
        });
    }
    let n = c.rows().count();
    let mut st = Vec::with_capacity(n - 1);
    let mut z = seed | 1;
    let mut sum = 1000u64;
    for _ in 0..n - 1 {
        z ^= z << 13;
        z ^= z >> 7;
        z ^= z << 17;
        let v = (z & 0xffff) as u32;
        st.push(v);
        sum += v as u64;
    }
    (c, Inputs::new().set("start", 1000).set("end", (sum % P as u64) as u32).set_vec("steps", st))
}

/// Three columns with degree-3 constraints: `x' = x + 1`, `y' = y + x^3`,
/// and on every row `z = x y (x + y)`.
pub fn cubic(r: usize) -> (Circuit, Inputs) {
    let mut c = Circuit::new(rows(r));
    let [x, y, z]: [Column; 3] = [c.column("x"), c.column("y"), c.column("z")];
    let [x0, y0, out] = c.public_inputs();
    c.on_first_row(x.eq(x0));
    c.on_first_row(y.eq(y0));
    c.on_transition(x.next().eq(x + 1u32));
    c.on_transition(y.next().eq(y + x * x * x));
    c.on_every_row(z.eq(x * y * (x + y)));
    c.on_last_row(y.eq(out));
    c.assign(z, move |ctx| {
        let (a, b) = (ctx.cur(x) as u64, ctx.cur(y) as u64);
        let p = P as u64;
        (a * b % p * ((a + b) % p) % p) as u32
    });
    (c, Inputs::new().set("pub0", 5).set("pub1", 7))
}

/// Poseidon2-24 hash chain: block `k + 1` hashes the output of block `k`;
/// the first input and the last output are public.
pub fn poseidon_chain(r: usize) -> (Circuit, Inputs) {
    poseidon_chain_rows(rows(r))
}

/// Mask exactly r logical rows, preserving the public endpoints.
pub fn masked_poseidon_chain(r: usize) -> (Circuit, Inputs) {
    assert!(r > 0 && r % 16 == 0);
    let (mut c, input) = poseidon_chain_rows(active_rows(r));
    c.masked(true);
    (c, input)
}

fn poseidon_chain_rows(size: Rows) -> (Circuit, Inputs) {
    let mut c = Circuit::new(size);
    let h = c.poseidon2_columns("hash");
    c.poseidon2(h, None, vec![]);
    let init: [PublicInput; 24] = std::array::from_fn(|i| c.public_input(&format!("in{i}")));
    let out: [PublicInput; 24] = std::array::from_fn(|i| c.public_input(&format!("out{i}")));
    let n = c.rows().count();
    // Rows 11 to 15 of a block carry the output into row 0 of the next block.
    let carry = c.periodic(4, 11) + c.periodic(4, 12) + c.periodic(4, 13) + c.periodic(4, 14) + c.periodic(4, 15) - c.last_row();
    for i in 0..24 {
        c.on_first_row(h.state[i].eq(init[i]));
        c.when(carry.clone(), h.state[i].next().eq(h.state[i])).named(format!("carry lane {i}"));
        c.on_row(n - 16 + 11, h.state[i].eq(out[i]));
    }
    c.assign_poseidon2(h, move |ctx| {
        if ctx.row() == 0 {
            std::array::from_fn(|i| ctx.input(&format!("in{i}")))
        } else {
            std::array::from_fn(|i| ctx.prev(h.state[i]))
        }
    });
    let mut inp = Inputs::new();
    for i in 0..24 {
        inp = inp.set(&format!("in{i}"), 1000 + 17 * i as u32);
    }
    (c, inp)
}

/// Merkle path of depth `rows / 16` with Poseidon2-24 compression: block `k`
/// hashes `[left(8), right(8), 0(8)]`; the next block's input puts the
/// digest (lanes 0 to 7 of the output) left or right of the sibling
/// according to the path bit. Leaf and root are public.
pub fn merkle_path(r: usize, seed: u64) -> (Circuit, Inputs) {
    let mut c = Circuit::new(rows(r));
    let h = c.poseidon2_columns("hash");
    c.poseidon2(h, None, vec![]);
    let sib: [Column; 8] = c.columns("sibling");
    let bit = c.column("bit");
    let leaf: [PublicInput; 8] = std::array::from_fn(|i| c.public_input(&format!("leaf{i}")));
    let root: [PublicInput; 8] = std::array::from_fn(|i| c.public_input(&format!("root{i}")));
    let path = c.private_input("path");
    let n = c.rows().count();
    let carry = c.periodic(4, 11) + c.periodic(4, 12) + c.periodic(4, 13) + c.periodic(4, 14);
    let link = c.periodic(4, 15) - c.last_row();
    c.on_every_row(bit.cur().is_bool());
    for i in 0..24 {
        c.when(carry.clone(), h.state[i].next().eq(h.state[i])).named(format!("carry lane {i}"));
    }
    for i in 0..8 {
        // First block: leaf on the left of the first sibling (bit 0) or on the right (bit 1).
        let (s, b, d) = (sib[i], bit, h.state[i]);
        let leaf_i = leaf[i];
        c.on_first_row(h.state[i].eq((1u32 - b) * leaf_i + b * s));
        c.on_first_row(h.state[8 + i].eq(b * leaf_i + (1u32 - b) * s));
        // Later blocks: the previous digest and this block's sibling.
        let (sn, bn) = (s.next(), bit.next());
        c.when(link.clone(), h.state[i].next().eq((1u32 - bn.clone()) * d + bn.clone() * sn.clone()));
        c.when(link.clone(), h.state[8 + i].next().eq(bn.clone() * d + (1u32 - bn) * sn));
        c.on_row(n - 16 + 11, d.eq(root[i]));
    }
    let block_start = c.periodic(4, 0);
    for i in 16..24 {
        c.when(block_start.clone(), h.state[i].eq(0u32));
    }
    // Witness: the sibling and bit of block k on all its rows.
    for i in 0..8 {
        let p = path.clone();
        c.assign(sib[i], move |ctx| ctx.input_vec(&p)[9 * (ctx.row() / 16) + i]);
    }
    let p = path.clone();
    c.assign(bit, move |ctx| ctx.input_vec(&p)[9 * (ctx.row() / 16) + 8]);
    c.assign_poseidon2(h, move |ctx| {
        let b = ctx.cur(bit);
        let s: [u32; 8] = std::array::from_fn(|i| ctx.cur(sib[i]));
        let d: [u32; 8] = if ctx.row() == 0 {
            std::array::from_fn(|i| ctx.input(&format!("leaf{i}")))
        } else {
            std::array::from_fn(|i| ctx.prev(h.state[i]))
        };
        let mut z = [0u32; 24];
        for i in 0..8 {
            if b == 0 {
                z[i] = d[i];
                z[8 + i] = s[i];
            } else {
                z[i] = s[i];
                z[8 + i] = d[i];
            }
        }
        z
    });
    let depth = n / 16;
    let mut v = Vec::new();
    let mut x = seed | 1;
    for k in 0..depth {
        for _ in 0..8 {
            x ^= x << 13;
            x ^= x >> 7;
            x ^= x << 17;
            v.push((x % P as u64) as u32);
        }
        v.push(((seed >> (k % 64)) & 1) as u32);
    }
    let mut inp = Inputs::new().set_vec("path", v);
    for i in 0..8 {
        inp = inp.set(&format!("leaf{i}"), 11 * i as u32 + 1);
    }
    (c, inp)
}
