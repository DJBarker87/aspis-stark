//! Positive S9 registration check: every description built by the compiler,
//! the gadgets, and the four ready-made circuits compiles and passes
//! `solmath_stark_air::register` (called inside `Circuit::compile`, including
//! the distinct identity LogUp helper-column rule S9).

use solmath_stark_circuit::{active_rows, demos, rows, Circuit, PublicInput};
use solmath_stark_gadgets::templates::{
    allowlist, claim, preimage, range_check, AllowlistConfig, ClaimConfig, PreimageConfig,
    RangeCheckConfig,
};
use solmath_stark_gadgets::{
    amount64, boolean, compress, conserve, hash, is_equal, is_zero, less_than, merkle_membership,
    range_check as range_check_gadget, select, MerkleDomains, MerklePath, On, Poseidon2Unit, Val,
    Wire,
};

#[test]
fn compiler_demos_and_copy_circuits_register() {
    let (c, _) = demos::fibonacci(256);
    c.compile().expect("demos::fibonacci(256) registers");

    let (c, _) = demos::masked_fibonacci(256);
    c.compile().expect("demos::masked_fibonacci(256) registers");

    let (c, _) = demos::cubic(256);
    c.compile().expect("demos::cubic(256) registers");

    let (c, _) = demos::poseidon_chain(256);
    c.compile().expect("demos::poseidon_chain(256) registers");

    let (c, _) = demos::masked_poseidon_chain(256);
    c.compile().expect("demos::masked_poseidon_chain(256) registers");

    // Scalar copy, tuple copy, and conditional tuple copy (both unmasked and masked).
    for masked in [false, true] {
        let mut c = Circuit::new(if masked { active_rows(128) } else { rows(256) });
        if masked {
            c.masked(true);
        }
        let a = c.column("a");
        let b = c.column("b");
        let u = c.column("u");
        let v = c.column("v");
        let flag = c.public_bit("flag");
        let p = c.public_input("p");
        c.on_first_row(a.eq(p));
        c.copy(a.at(0), b.at(2));
        c.copy_tuple(0, &[a, u], 3, &[b, v]);
        c.copy_tuple_when(flag, true, 1, &[a, u], 4, &[b, v]);
        c.compile().unwrap_or_else(|e| panic!("copy_circuits(masked={masked}) failed: {e}"));
    }
}

#[test]
fn gadgets_register() {
    // basic + amount gadgets
    for masked in [false, true] {
        let mut c = Circuit::new(if masked { active_rows(128) } else { rows(256) });
        if masked {
            c.masked(true);
        }
        let x = c.column("x");
        let y = c.column("y");
        let bit = c.column("bit");
        let p = c.public_input("p");
        c.on_first_row(x.eq(p));
        boolean(&mut c, "b", &On::Row(0), &Val::col(bit));
        let _z = is_zero(&mut c, "iz", &On::Row(0), &Val::col(x));
        let _eq = is_equal(&mut c, "eq", &On::Row(0), &Val::col(x), &Val::col(y));
        let _sel = select(&mut c, "sel", &On::Row(0), &Val::col(bit), &Val::col(x), &Val::col(y));
        range_check_gadget(&mut c, "rc", &On::Row(0), &Val::col(x), 16);
        let _lt = less_than(&mut c, "lt", &On::Row(0), &Val::col(x), &Val::col(y), 16);
        let a_cols: [_; 4] = std::array::from_fn(|i| Val::col(c.column(&format!("a{i}"))));
        let b_cols: [_; 4] = std::array::from_fn(|i| Val::col(c.column(&format!("b{i}"))));
        let a = amount64(&mut c, "a0", &On::Row(1), a_cols);
        let b = amount64(&mut c, "a1", &On::Row(1), b_cols);
        conserve(&mut c, "cons", &On::Row(1), &[a], &[b]);
        c.compile().unwrap_or_else(|e| panic!("basic_and_amount(masked={masked}) failed: {e}"));
    }

    // poseidon + merkle gadgets (with LogUp copy links)
    for masked in [false, true] {
        let mut c = Circuit::new(if masked { active_rows(128) } else { rows(256) });
        if masked {
            c.masked(true);
        }
        let unit = Poseidon2Unit::new(&mut c, "p");
        let d1 = hash(&mut c, &unit, 1, &[Wire::input("s0"), Wire::input("s1")]);
        let _d2 = compress(&mut c, &unit, 2, &d1, &d1);
        let root: [PublicInput; 10] = std::array::from_fn(|i| c.public_input(&format!("root{i}")));
        let leaf = Wire::inputs("leaf", 2);
        let path = MerklePath::from_inputs("path", 2);
        let _r = merkle_membership(
            &mut c,
            &unit,
            "m",
            &root,
            &leaf,
            &path,
            2,
            MerkleDomains::default(),
        );
        unit.finish(&mut c);
        c.compile().unwrap_or_else(|e| panic!("poseidon_and_merkle(masked={masked}) failed: {e}"));
    }
}

#[test]
fn ready_made_templates_register() {
    for masked in [false, true] {
        let t = allowlist(AllowlistConfig { masked, ..AllowlistConfig::default() })
            .unwrap_or_else(|e| panic!("allowlist(masked={masked}) failed: {e}"));
        if masked {
            assert_eq!(t.report().rows, 1024);
            assert_eq!(t.compiled.desc.active, vec![(0, 922)]);
        }

        let t = claim(ClaimConfig { masked, ..ClaimConfig::default() })
            .unwrap_or_else(|e| panic!("claim(masked={masked}) failed: {e}"));
        if masked {
            assert_eq!(t.report().rows, 1024);
            assert_eq!(t.compiled.desc.active, vec![(0, 922)]);
        }

        let t = preimage(PreimageConfig { masked, ..PreimageConfig::default() })
            .unwrap_or_else(|e| panic!("preimage(masked={masked}) failed: {e}"));
        if masked {
            assert_eq!(t.report().rows, 1024);
            assert_eq!(t.compiled.desc.active, vec![(0, 922)]);
        }

        let t = range_check(RangeCheckConfig { masked, ..RangeCheckConfig::default() })
            .unwrap_or_else(|e| panic!("range_check(masked={masked}) failed: {e}"));
        if masked {
            assert_eq!(t.report().rows, 1024);
            assert_eq!(t.compiled.desc.active, vec![(0, 922)]);
        }
    }
}
