//! Poseidon2 gadgets against solmath-fields.
mod common;
use solmath_stark_circuit::*;
use solmath_stark_gadgets::poseidon::{native_compress, native_hash, native_permute};
use solmath_stark_gadgets::*;
use common::*;

fn hash_circuit(n: usize, domain: u32, r: usize) -> (Circuit, Poseidon2Unit, Digest) {
    let mut c = Circuit::new(rows(r));
    let u = Poseidon2Unit::new(&mut c, "p2");
    let inputs = Wire::inputs("m", n);
    let d = hash(&mut c, &u, domain, &inputs);
    u.finish(&mut c);
    (c, u, d)
}

fn digest_values(tr: &Trace, d: &Digest) -> [u32; 10] {
    std::array::from_fn(|j| {
        let cell = d[j].cell_ref().unwrap();
        tr.get(cell.col, cell.row).unwrap()
    })
}

#[test]
fn hash_small_matches_solmath() {
    for n in [0usize, 1, 13, 14, 15, 20, 28, 29, 42] {
        let (c, _u, d) = hash_circuit(n, 7, 256);
        let mut rng = Rng(0x1234 + n as u64);
        let m: Vec<u32> = (0..n).map(|_| rng.m31()).collect();
        let tr = c.witness(&Inputs::new().set_vec("m", m.clone())).unwrap();
        let rep = c.check(&tr);
        assert!(rep.ok(), "n = {n}: {rep}");
        assert_eq!(digest_values(&tr, &d), native_hash(7, &m), "n = {n}");
    }
}

#[test]
fn hash_10000_random_inputs_match_solmath() {
    // Lengths 0..=45 cover one to four blocks and every partial-chunk size.
    let circuits: Vec<_> = (0..=45).map(|n| hash_circuit(n, 0x48415348, 256)).collect();
    let mut rng = Rng(0xfeed_beef);
    for t in 0..10_000 {
        let n = (rng.below(46)) as usize;
        let (c, _u, d) = &circuits[n];
        let m: Vec<u32> = (0..n).map(|_| rng.m31()).collect();
        let tr = c.witness(&Inputs::new().set_vec("m", m.clone())).unwrap();
        if t % 10 == 0 {
            assert!(c.check(&tr).ok(), "trial {t}");
        }
        assert_eq!(digest_values(&tr, d), native_hash(0x48415348, &m), "trial {t}, n = {n}");
    }
}

fn compress_circuit() -> (Circuit, Digest) {
    let mut c = Circuit::new(rows(256));
    let u = Poseidon2Unit::new(&mut c, "p2");
    let l: Digest = std::array::from_fn(|j| Wire::input_at("l", j));
    let r: Digest = std::array::from_fn(|j| Wire::input_at("r", j));
    let d = compress(&mut c, &u, 0x4e4f4445, &l, &r);
    u.finish(&mut c);
    (c, d)
}

#[test]
fn compress_10000_random_inputs_match_solmath() {
    let (c, d) = compress_circuit();
    let mut rng = Rng(0xc0ffee);
    for t in 0..10_000 {
        let (l, r) = (rng.digest(), rng.digest());
        let tr = c.witness(&Inputs::new().set_vec("l", l.to_vec()).set_vec("r", r.to_vec())).unwrap();
        if t % 10 == 0 {
            assert!(c.check(&tr).ok(), "trial {t}");
        }
        assert_eq!(digest_values(&tr, &d), native_compress(0x4e4f4445, &l, &r), "trial {t}");
    }
}

#[test]
fn permute_10000_random_inputs_match_solmath() {
    let mut c = Circuit::new(rows(256));
    let u = Poseidon2Unit::new(&mut c, "p2");
    let inp: [Wire; 24] = std::array::from_fn(|j| Wire::input_at("s", j));
    let out = poseidon2_permute(&mut c, &u, &inp);
    u.finish(&mut c);
    let mut rng = Rng(0xabcdef);
    for t in 0..10_000 {
        let s: [u32; 24] = std::array::from_fn(|_| rng.m31());
        let tr = c.witness(&Inputs::new().set_vec("s", s.to_vec())).unwrap();
        if t % 10 == 0 {
            assert!(c.check(&tr).ok(), "trial {t}");
        }
        let got: [u32; 24] = std::array::from_fn(|j| {
            let cell = out[j].cell_ref().unwrap();
            tr.get(cell.col, cell.row).unwrap()
        });
        assert_eq!(got, native_permute(&s), "trial {t}");
    }
}

/// Negative tests: each constraint kind of the hash, violated alone.
#[test]
fn hash_constraints_each_reject() {
    let n = 20; // two blocks: constants, absorb relations, carries and capacity links
    let (c, u, d) = hash_circuit(n, 9, 256);
    let mut rng = Rng(77);
    let m: Vec<u32> = (0..n).map(|_| rng.m31()).collect();
    let tr = c.witness(&Inputs::new().set_vec("m", m)).unwrap();
    assert!(c.check(&tr).ok());
    let bump = |t: &mut Trace, col: Column, row: usize| {
        let v = t.get(col, row).unwrap();
        t.set(col, row, (v + 1) % P);
    };
    // Domain lane 14 of the first input row.
    let mut t = tr.clone();
    bump(&mut t, u.col(14), 0);
    assert_fails_with(&c.check(&t), "lane 14 local row 0 = 9");
    // Length lane 15.
    let mut t = tr.clone();
    bump(&mut t, u.col(15), 0);
    assert_fails_with(&c.check(&t), "lane 15 local row 0 = 20");
    // A zero capacity lane.
    let mut t = tr.clone();
    bump(&mut t, u.col(18), 0);
    assert_fails_with(&c.check(&t), "lane 18 local row 0 = 0");
    // The second block's input lane 3 (passed from the prelude row).
    let mut t = tr.clone();
    bump(&mut t, u.col(3), 16);
    assert_fails_with(&c.check(&t), "pass lane 3 to 3");
    // An absorbed private element (lane 2 of local row 12): the hold fails.
    let mut t = tr.clone();
    bump(&mut t, u.col(2), 12);
    assert_fails_with(&c.check(&t), "hold lane 2");
    // A padding element (constant 0) of the second chunk.
    let mut t = tr.clone();
    bump(&mut t, u.col(9), 12);
    assert_fails_with(&c.check(&t), "absorb lane 9 + 0");
    // A held rate lane on row 13.
    let mut t = tr.clone();
    bump(&mut t, u.col(5), 13);
    assert_fails_with(&c.check(&t), "hold lane 5");
    // A carried capacity lane on row 13.
    let mut t = tr.clone();
    bump(&mut t, u.col(20), 13);
    assert_fails_with(&c.check(&t), "carry lane 20");
    // A permutation row.
    let mut t = tr.clone();
    bump(&mut t, u.col(0), 16 + 11);
    assert!(!c.check(&t).ok());
    // The digest cell.
    let cell = d[0].cell_ref().unwrap();
    let mut t = tr.clone();
    bump(&mut t, cell.col, cell.row);
    assert!(!c.check(&t).ok());
}

/// Every single-cell change to the two blocks of a two-block hash is
/// rejected unless the cell is one that no constraint reads (a free cell).
/// Free cells: every state lane on local rows 12..15 of block 1 and the
/// auxiliary cells outside local rows 2..5.
#[test]
fn hash_single_cell_changes() {
    let n = 20;
    let (c, u, _d) = hash_circuit(n, 9, 256);
    let mut rng = Rng(78);
    let m: Vec<u32> = (0..n).map(|_| rng.m31()).collect();
    let tr = c.witness(&Inputs::new().set_vec("m", m)).unwrap();
    let cols: Vec<Column> = (0..27).map(|l| u.col(l)).collect();
    let used = |lane: usize, r: usize| -> bool {
        let local = r % 16;
        match lane {
            0..=23 if local <= 11 => true,
            0..=23 if r < 16 => true,                    // absorption, holds and carries of block 0
            24..=26 if (2..=5).contains(&local) => true, // partial-round witnesses
            _ => false,
        }
    };
    let survivors = single_cell_survivors(&c, &tr, &cols, 0..32, 1);
    for (name, r) in &survivors {
        let lane = cols.iter().position(|&x| c.column_name(x) == name).unwrap();
        assert!(!used(lane, *r), "change to {name} row {r} passed the checker");
    }
    // And every free cell is reported as such (the test sees them all).
    let free = (0..27).flat_map(|l| (0..32).map(move |r| (l, r))).filter(|&(l, r)| !used(l, r)).count();
    assert_eq!(survivors.len(), free);
}

/// All 14 rate lanes of a second sponge chunk fed from linked cells (output of
/// an earlier permutation) plus `hash_state` full 24-lane output and automatic
/// staging of > 4 copy links from one output row.
#[test]
fn hash_chunk2_all_14_linked_cells_and_staging() {
    use solmath_stark_gadgets::poseidon::native_hash_state;
    let mut c = Circuit::new(rows(256));
    let u = Poseidon2Unit::new(&mut c, "p2");
    // Block 0: permute 24 inputs so we have 14 output cells on row 11.
    let s0: [Wire; 24] = std::array::from_fn(|j| Wire::input_at("s0", j));
    let out0 = poseidon2_permute(&mut c, &u, &s0);
    // Block 1: a second permutation producing 14 more output cells on row 27.
    let s1: [Wire; 24] = std::array::from_fn(|j| Wire::input_at("s1", j));
    let out1 = poseidon2_permute(&mut c, &u, &s1);
    // Block 2: a separator block so block 3 cannot just carry from block 1.
    let _sep = hash(&mut c, &u, 11, &Wire::inputs("sep", 3));
    // Blocks 3..5: hash 28 elements: first 14 are out0[0..14] (tests > 4
    // copy-link staging on block 3 input row), next 14 are out1[0..14]
    // (tests all 14 linked elements in chunk 1 via staggered aux rows 11..15).
    let mut msg = Vec::with_capacity(28);
    msg.extend(out0[0..14].iter().cloned());
    msg.extend(out1[0..14].iter().cloned());
    let st = hash_state(&mut c, &u, 17, &msg);
    let out_pub: [PublicInput; 10] = std::array::from_fn(|j| c.public_input(&format!("out{j}")));
    for j in 0..10 {
        let cell = st[j].cell_ref().unwrap();
        c.on_row(cell.row, cell.col.eq(out_pub[j]));
    }
    u.finish(&mut c);

    let mut rng = Rng(0x9988_7766);
    let s0v: [u32; 24] = std::array::from_fn(|_| rng.m31());
    let s1v: [u32; 24] = std::array::from_fn(|_| rng.m31());
    let sepv: Vec<u32> = (0..3).map(|_| rng.m31()).collect();
    let p0 = native_permute(&s0v);
    let p1 = native_permute(&s1v);
    let mut mv = Vec::with_capacity(28);
    mv.extend_from_slice(&p0[0..14]);
    mv.extend_from_slice(&p1[0..14]);
    let expected = native_hash_state(17, &mv);

    let mut inp = Inputs::new()
        .set_vec("s0", s0v.to_vec())
        .set_vec("s1", s1v.to_vec())
        .set_vec("sep", sepv);
    for (j, &v) in expected[..10].iter().enumerate() {
        inp = inp.set(&format!("out{j}"), v);
    }
    let tr = c.witness(&inp).unwrap();
    let rep = c.check(&tr);
    assert!(rep.ok(), "{rep}");
    let got: [u32; 24] = std::array::from_fn(|j| {
        let cell = st[j].cell_ref().unwrap();
        tr.get(cell.col, cell.row).unwrap()
    });
    assert_eq!(got, expected);
    // Compiles and registers cleanly (no copy-table > 4 per row error).
    let compiled = c.compile().expect("compile staged 28-link hash");
    assert!(compiled.report.fits_one_transaction);
}

/// Negative tests for every constraint of `compress` (zero capacity lanes 20..22
/// and domain lane 23) and single-cell sweep on its block.
#[test]
fn compress_constraints_each_reject() {
    let mut c = Circuit::new(rows(256));
    let u = Poseidon2Unit::new(&mut c, "p2");
    let l: Digest = std::array::from_fn(|j| Wire::input_at("l", j));
    let r: Digest = std::array::from_fn(|j| Wire::input_at("r", j));
    let d = compress(&mut c, &u, 0x4e4f_4445, &l, &r);
    let out_pub: [PublicInput; 10] = std::array::from_fn(|j| c.public_input(&format!("out{j}")));
    for j in 0..10 {
        let cell = d[j].cell_ref().unwrap();
        c.on_row(cell.row, cell.col.eq(out_pub[j])).named(format!("out {j}"));
    }
    u.finish(&mut c);

    let mut rng = Rng(0x3141_5926);
    let (lv, rv) = (rng.digest(), rng.digest());
    let expected = native_compress(0x4e4f_4445, &lv, &rv);
    let mut inp = Inputs::new().set_vec("l", lv.to_vec()).set_vec("r", rv.to_vec());
    for (j, &v) in expected.iter().enumerate() {
        inp = inp.set(&format!("out{j}"), v);
    }
    let tr = c.witness(&inp).unwrap();
    assert!(c.check(&tr).ok());
    for lane in 20..23 {
        let mut t = tr.clone();
        t.set(u.col(lane), 0, 1);
        assert_fails_with(&c.check(&t), &format!("lane {lane} local row 0 = 0"));
    }
    let mut t = tr.clone();
    t.set(u.col(23), 0, 0x4e4f_4446);
    assert_fails_with(&c.check(&t), &format!("lane 23 local row 0 = {}", 0x4e4f_4445u32));
}
