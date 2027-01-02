//! Ready-made committed range-check template.

use crate::basic::{range_check as range_check_gadget, On};
use crate::poseidon::{hash, native_hash};
use crate::templates::DOMAIN_COMMITMENT;
use crate::val::fsub;
use crate::{Poseidon2Unit, Val, Wire};
use solmath_stark_circuit::{
    active_rows, rows, Circuit, CompileError, Compiled, CostReport, Inputs, Proof, ProveError, PublicInput, Trace,
    WitnessError, P,
};

/// Configuration for the [`range_check`] committed range-check template.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct RangeCheckConfig {
    /// Bit width of the value and bounds (`1 <= bits <= 30`, so `2^bits <= 2^30 < P`).
    /// Default: `30`.
    pub bits: u32,
    /// Number of M31 field elements in the commitment blinding (`blinding_len >= 1`).
    /// Default: `10` (~310 bits).
    pub blinding_len: usize,
    /// Number of public M31 elements for an optional transcript-bound payload (for example
    /// `9` for a 32-byte recipient address encoded via [`crate::templates::encode_bytes32`],
    /// or `0` to omit). Default: `9`.
    pub bound_len: usize,
    /// Nonzero M31 domain separator for the value commitment (`0 < domain < P`).
    /// Default: `DOMAIN_COMMITMENT` (`0x434f4d4d`).
    pub domain: u32,
    /// Enable version-2 prefix masking (`FLAG_PREFIX`, zero-knowledge witness hiding).
    /// Default: `true`.
    pub masked: bool,
}

impl Default for RangeCheckConfig {
    fn default() -> Self {
        RangeCheckConfig { bits: 30, blinding_len: 10, bound_len: 9, domain: DOMAIN_COMMITMENT, masked: true }
    }
}

/// Public inputs of a committed range-check proof.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RangeCheckPublic {
    /// The 10-element commitment `hash(config.domain, [value, blinding...])`.
    pub commitment: [u32; 10],
    /// Inclusive lower bound (`0 <= min <= max < 2^config.bits`).
    pub min: u32,
    /// Inclusive upper bound (`0 <= min <= max < 2^config.bits`).
    pub max: u32,
    /// Optional transcript-bound payload (`config.bound_len` M31 elements), such as a recipient
    /// address split into field elements via [`crate::templates::encode_bytes32`].
    pub bound: Vec<u32>,
}

impl RangeCheckPublic {
    /// Public-input vector in the circuit's declaration order (`commitment || [min, max] || bound`).
    pub fn to_publics(&self) -> Vec<u32> {
        let mut out = Vec::with_capacity(12 + self.bound.len());
        out.extend_from_slice(&self.commitment);
        out.push(self.min);
        out.push(self.max);
        out.extend_from_slice(&self.bound);
        out
    }
}

/// Private witness for a committed range-check proof.
#[derive(Clone, Debug)]
pub struct RangeCheckWitness {
    /// The private integer value (`min <= value <= max < 2^config.bits`).
    pub value: u32,
    /// The private commitment blinding (`config.blinding_len` canonical M31 elements).
    pub blinding: Vec<u32>,
}

/// Compiled committed range-check circuit.
///
/// # Statement established by a verified proof
///
/// A proof verified against [`RangeCheckPublic`] under this compiled circuit's AIR id
/// establishes that the prover knows an integer `value` and a blinding vector `blinding` of
/// `config.blinding_len` canonical M31 elements such that:
///
/// ```text
/// public.commitment == hash(config.domain, [value] || blinding)
/// 0 <= public.min <= value <= public.max < 2^config.bits
/// ```
///
/// as integers (no modular wraparound: all five quantities `value`, `public.min`, `public.max`,
/// `value - public.min`, and `public.max - value` are range-checked to `[0, 2^config.bits)`
/// with `2 * (2^config.bits - 1) <= 2^31 - 2 < P`, forcing exact integer equality), where
/// `hash` is the `solmath-fields 0.1.0` width-24 Poseidon2 sponge with nonzero domain
/// `config.domain`.
pub struct RangeCheck {
    pub config: RangeCheckConfig,
    pub circuit: Circuit,
    pub compiled: Compiled,
}

/// Compile a committed range-check circuit for `config`.
///
/// See [`RangeCheck`] for the exact statement established by a verified proof.
pub fn range_check(config: RangeCheckConfig) -> Result<RangeCheck, CompileError> {
    assert!((1..=30).contains(&config.bits), "range_check: 1 <= bits <= 30");
    assert!(config.blinding_len >= 1, "range_check: blinding_len must be at least 1");
    assert!(config.domain != 0 && config.domain < P, "range_check: domain must be nonzero and < P");

    let blocks = (1 + config.blinding_len).div_ceil(crate::poseidon::RATE).max(1);
    let r = if config.masked {
        active_rows((16 * blocks).max(128))
    } else {
        rows(16 * blocks)
    };
    let mut c = Circuit::new(r);
    if config.masked {
        c.masked(true);
    }

    let cm_pub: [PublicInput; 10] = std::array::from_fn(|j| c.public_input(&format!("commitment{j}")));
    let min_pub = c.public_input("min");
    let max_pub = c.public_input("max");
    let _bound_pub: Vec<PublicInput> = (0..config.bound_len)
        .map(|j| c.public_input(&format!("bound{j}")))
        .collect();

    let unit = Poseidon2Unit::new(&mut c, "p2");

    // Commitment: hash(domain, [value, blinding...]). `value` lands in state[0] at row 0.
    let mut msg = Vec::with_capacity(1 + config.blinding_len);
    msg.push(Wire::input("value"));
    msg.extend(Wire::inputs("blinding", config.blinding_len));
    let cm = hash(&mut c, &unit, config.domain, &msg);
    for j in 0..10 {
        let cell = cm[j].cell_ref().unwrap();
        c.on_row(cell.row, cell.col.eq(cm_pub[j])).named(format!("range_check: commitment {j}"));
    }

    // Five vertical rows in one column `val`, all checked to [0, 2^bits):
    //   row 0: value           (bound directly to state[0] on row 0 — zero copy links)
    //   row 1: value - min     (row 0 transition: val.next = val - min_pub)
    //   row 2: max - value     (row 1 transition: val.next = max_pub - min_pub - val)
    //   row 3: min             (row 3: val = min_pub)
    //   row 4: max             (row 4: val = max_pub)
    let val = c.column("val");
    c.assign(val, move |ctx| match ctx.row() {
        0 => ctx.input("value"),
        1 => fsub(ctx.input("value"), ctx.input("min")),
        2 => fsub(ctx.input("max"), ctx.input("value")),
        3 => ctx.input("min"),
        4 => ctx.input("max"),
        _ => 0,
    });

    c.on_row(0, val.eq(unit.col(0))).named("range_check: bind value to commitment");
    c.on_row(0, val.next().eq(val.cur() - min_pub)).named("range_check: value - min");
    c.on_row(1, val.next().eq(max_pub.expr() - min_pub.expr() - val.cur()))
        .named("range_check: max - value");
    c.on_row(3, val.eq(min_pub)).named("range_check: bind min");
    c.on_row(4, val.eq(max_pub)).named("range_check: bind max");

    let range_rows = c.row(0) + c.row(1) + c.row(2) + c.row(3) + c.row(4);
    range_check_gadget(&mut c, "range_check.bounds", &On::When(range_rows), &Val::col(val), config.bits);

    unit.finish(&mut c);

    let compiled = c.compile()?;
    Ok(RangeCheck { config, circuit: c, compiled })
}

impl RangeCheck {
    /// Static and estimated verification costs for this compiled circuit.
    pub fn report(&self) -> &CostReport {
        &self.compiled.report
    }

    /// Compute the commitment `hash(config.domain, [value, blinding...])` natively.
    pub fn commit(&self, value: u32, blinding: &[u32]) -> [u32; 10] {
        assert_eq!(blinding.len(), self.config.blinding_len, "range_check: blinding length mismatch");
        let mut msg = Vec::with_capacity(1 + blinding.len());
        msg.push(value);
        msg.extend_from_slice(blinding);
        native_hash(self.config.domain, &msg)
    }

    /// Build the trace witness from typed public and private inputs.
    pub fn witness(&self, public: &RangeCheckPublic, witness: &RangeCheckWitness) -> Result<Trace, WitnessError> {
        assert_eq!(witness.blinding.len(), self.config.blinding_len, "range_check: blinding length mismatch");
        assert_eq!(public.bound.len(), self.config.bound_len, "range_check: bound length mismatch");
        let mut inp = Inputs::new()
            .set("value", witness.value)
            .set_vec("blinding", witness.blinding.clone())
            .set("min", public.min)
            .set("max", public.max);
        for (j, &v) in public.commitment.iter().enumerate() {
            inp = inp.set(&format!("commitment{j}"), v);
        }
        for (j, &v) in public.bound.iter().enumerate() {
            inp = inp.set(&format!("bound{j}"), v);
        }
        self.circuit.witness(&inp)
    }

    /// Check the witness natively and produce a STARK proof.
    pub fn prove(&self, public: &RangeCheckPublic, witness: &RangeCheckWitness) -> Result<Proof, ProveError> {
        let trace = self.witness(public, witness).map_err(|e| ProveError::Prover(e.to_string()))?;
        self.compiled.prove(&self.circuit, &trace)
    }

    /// Check the witness natively and produce a STARK proof with an explicit randomness seed.
    pub fn prove_with_seed(
        &self,
        public: &RangeCheckPublic,
        witness: &RangeCheckWitness,
        seed: [u8; 32],
    ) -> Result<Proof, ProveError> {
        let trace = self.witness(public, witness).map_err(|e| ProveError::Prover(e.to_string()))?;
        self.compiled.prove_with_seed(&self.circuit, &trace, seed)
    }

    /// Verify a proof against `public`.
    pub fn verify(&self, public: &RangeCheckPublic, proof: &[u8]) -> bool {
        if public.bound.len() != self.config.bound_len {
            return false;
        }
        self.compiled.verify(&public.to_publics(), proof)
    }
}
