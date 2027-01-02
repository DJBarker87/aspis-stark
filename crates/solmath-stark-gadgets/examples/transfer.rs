//! Range-checked transfer: two private 64-bit input amounts, one public
//! 64-bit output amount, one private 64-bit change amount, conservation and
//! 64-bit range checks.
//!
//! Each amount is stored vertically across rows 0 to 3 (four 16-bit limbs,
//! least significant first), sharing four 4-bit digit columns per amount.

use solmath_stark_circuit::*;
use solmath_stark_gadgets::{amount_rows, conserve_rows, limbs_of, Val, LIMBS};

fn amount_col(c: &mut Circuit, name: &str) -> Column {
    let col = c.column(name);
    let n = name.to_string();
    c.assign(col, move |ctx| {
        let r = ctx.row();
        if r < LIMBS {
            ctx.input_vec(&n)[r]
        } else {
            0
        }
    });
    col
}

/// The circuit: four 64-bit range checks and one conservation check, with the
/// first output's four limbs bound to public inputs.
pub fn transfer_circuit() -> Circuit {
    let mut c = Circuit::new(rows(256));
    let in1 = amount_col(&mut c, "in1");
    let in2 = amount_col(&mut c, "in2");
    let out1 = amount_col(&mut c, "out1");
    let out2 = amount_col(&mut c, "out2");
    for (name, col) in [("in1", in1), ("in2", in2), ("out1", out1), ("out2", out2)] {
        amount_rows(&mut c, &format!("{name}.range"), &Val::col(col), 0);
    }
    conserve_rows(&mut c, "conserve", &[in1, in2], &[out1, out2], 0);
    let pub_out1: [PublicInput; LIMBS] = std::array::from_fn(|j| c.public_input(&format!("out1_{j}")));
    for (j, p) in pub_out1.iter().enumerate() {
        c.on_row(j, out1.eq(*p)).named(format!("public out1 limb {j}"));
    }
    c
}

/// Witness inputs for `in1 + in2 = out1 + out2`.
pub fn transfer_inputs(in1: u64, in2: u64, out1: u64, out2: u64) -> Inputs {
    let mut inp = Inputs::new()
        .set_vec("in1", limbs_of(in1).to_vec())
        .set_vec("in2", limbs_of(in2).to_vec())
        .set_vec("out1", limbs_of(out1).to_vec())
        .set_vec("out2", limbs_of(out2).to_vec());
    for (j, v) in limbs_of(out1).iter().enumerate() {
        inp = inp.set(&format!("out1_{j}"), *v);
    }
    inp
}

pub fn main() {
    let c = transfer_circuit();
    let compiled = c.compile().expect("compile");
    println!("{}", compiled.report);

    let (in1, in2) = (0x8000_0000_0000_1234u64, 0x7000_0000_ffff_edccu64);
    let out1 = 0x5555_5555_0000_0000u64;
    let out2 = ((in1 as u128 + in2 as u128) - out1 as u128) as u64;
    let trace = c.witness(&transfer_inputs(in1, in2, out1, out2)).expect("witness");
    assert!(c.check(&trace).ok());
    let proof = compiled.prove(&c, &trace).expect("prove");
    assert!(compiled.verify(&proof.publics, &proof.bytes));
    println!("transfer verified: {} bytes", proof.bytes.len());

    // Unbalanced transfer (out2 inflated by 1): checker and prover refuse.
    let bad = c.witness(&transfer_inputs(in1, in2, out1, out2 + 1)).expect("witness");
    let report = c.check(&bad);
    assert!(!report.ok());
    println!("unbalanced transfer refused: {}", report.failures[0].name);
    assert!(compiled.prove(&c, &bad).is_err());
}
