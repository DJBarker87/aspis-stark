//! Cost report of a compiled circuit, available before proving.

use crate::circuit::Circuit;
use crate::compile::{Chosen, Shape};
use solmath_stark_air::builder::{Desc, Instr};
use solmath_stark_air::cu;

/// Solana's per-transaction compute limit.
pub const CU_LIMIT: u64 = 1_400_000;
/// Bytes per staging write of the upload program used by the verifier program
/// (`crates/aspis-stark-program/INTEGRATION.md`, branch `aspis-stark-program`).
pub const CHUNK_BYTES: usize = 960;
/// Largest account growth per instruction; a description needs
/// `ceil((64 + len) / 10240)` `REGISTER_AIR` instructions, all in one transaction.
pub const REGISTER_GROWTH: usize = 10_240;
/// Highest measured ratio of `VERIFY` cost to its ceiling over the AIRs the
/// verifier program measured (Fibonacci at 2^10 and 2^12 rows, Poseidon2 chain at
/// two blowups, payment AIR): 0.759 to 0.918.
pub const MEASURED_RATIO_MAX: f64 = 0.918;

/// Costs of verifying one proof of a compiled circuit. Every figure names
/// how it was obtained.
#[derive(Clone, Debug, PartialEq)]
pub struct CostReport {
    pub rows: usize,
    /// Committed columns (circuit columns plus helper and mask columns) and the format's limit.
    pub columns: usize,
    pub circuit_columns: usize,
    pub column_limit: usize,
    /// Constraint lanes (`EMIT`s) and instructions of the compiled program.
    pub lanes: usize,
    pub instructions: usize,
    pub registers: usize,
    /// The format's degree bound of the compiled program (sumcheck degree).
    pub sumcheck_degree: u32,
    pub config: Chosen,
    /// Static CU ceiling of the constraint interpreter (`solmath_stark_air::validate`).
    pub interpreter_ceiling_cu: u64,
    /// `VERIFY` ceiling of the verifier program (interpreter ceiling plus its
    /// fitted model of the core); registration requires at most 1,390,000.
    pub verify_ceiling_cu: u64,
    /// Estimated `VERIFY` cost: the ceiling times the highest measured
    /// cost-to-ceiling ratio (0.918).
    pub estimated_verify_cu: u64,
    /// Proof size in bytes (exact, from the wire layout).
    pub proof_bytes: usize,
    /// Description size in bytes.
    pub description_bytes: usize,
    /// Staging writes of `CHUNK_BYTES` for the proof and the description, and
    /// the `REGISTER_AIR` instructions (one transaction).
    pub proof_upload_txs: usize,
    pub description_upload_txs: usize,
    pub register_instructions: usize,
    /// Estimated proving time in seconds on the machine that ran the
    /// calibration (see `prove_time_basis`).
    pub estimated_prove_seconds: f64,
    pub prove_time_basis: String,
    /// Whether verification fits in one transaction, and why not when it does not.
    pub fits_one_transaction: bool,
    pub refusal: Option<String>,
}

/// Measured prover throughput used for the time estimate: seconds per M31
/// lane-point of the evaluation domain (`(base + 5 ext) 2^(n+b)`), fitted on
/// release-mode runs of the demo circuits on an Apple M-series laptop
/// (`tests/demos.rs`, printed timings) and rounded up.
pub const PROVE_SECONDS_PER_LANE_POINT: f64 = 1.4e-8;
pub const PROVE_SECONDS_FIXED: f64 = 0.2;

pub(crate) fn report(c: &Circuit, desc: &Desc, bytes: &[u8], shape: &Shape, ch: &Chosen) -> CostReport {
    let (verify, proof) = crate::params::cost(shape, ch.log_blowup, ch.queries, ch.ood_points);
    let cols = (desc.n_base + desc.n_c2 + desc.n_c1) as usize;
    let lane_pts = (desc.n_base as f64 + 5.0 * (desc.n_c2 + desc.n_c1) as f64) * (1u64 << (ch.log_rows + ch.log_blowup)) as f64;
    let est = (verify as f64 * MEASURED_RATIO_MAX).ceil() as u64;
    let refusal = if verify > crate::ceiling::MAX_VERIFY_CEILING {
        Some(format!(
            "the verifier program's static ceiling for this circuit is {verify} CU and it registers only circuits whose ceiling is at most {} CU (Solana's {CU_LIMIT} CU per transaction less 10,000 for the calling program); the constraints account for {} CU of it",
            crate::ceiling::MAX_VERIFY_CEILING,
            shape.ceiling
        ))
    } else {
        None
    };
    CostReport {
        rows: 1usize << desc.log_rows,
        columns: cols,
        circuit_columns: c.column_names().len(),
        column_limit: crate::compile::MAX_COLUMNS,
        lanes: desc.program.iter().filter(|i| matches!(i, Instr::Emit { .. })).count(),
        instructions: desc.program.len(),
        registers: desc.n_regs as usize,
        sumcheck_degree: shape.degree,
        config: *ch,
        interpreter_ceiling_cu: shape.ceiling,
        verify_ceiling_cu: verify,
        estimated_verify_cu: est,
        proof_bytes: proof,
        description_bytes: bytes.len(),
        proof_upload_txs: proof.div_ceil(CHUNK_BYTES),
        description_upload_txs: bytes.len().div_ceil(CHUNK_BYTES),
        register_instructions: (64 + bytes.len()).div_ceil(REGISTER_GROWTH),
        estimated_prove_seconds: PROVE_SECONDS_FIXED + PROVE_SECONDS_PER_LANE_POINT * lane_pts,
        prove_time_basis: "estimated from a measured throughput per domain lane-point on a laptop; see PROVE_SECONDS_PER_LANE_POINT".into(),
        fits_one_transaction: refusal.is_none(),
        refusal,
    }
}

/// Static interpreter ceiling of a description, summed with the air crate's
/// `cu::instruction_parts`, `cu::gated_worst` and `cu::epilogue` (equal to
/// `validate`'s figure; also defined when the ceiling exceeds the limit).
pub fn ceiling_of(bytes: &[u8]) -> u64 {
    let air = match solmath_stark_air::view(bytes) {
        Ok(a) => a,
        Err(_) => return 0,
    };
    let code = &bytes[air.code_at..air.code_end];
    let mut pc = 0usize;
    let mut total = 0u64;
    let mut ledger = vec![[0u64; 2]; air.n_pub as usize];
    while pc < code.len() {
        let ins = &code[pc..];
        let Some(len) = solmath_stark_air::air::instr_len(ins) else {
            break;
        };
        total += cu::instruction_parts(&air, ins, &mut |p, gate, e| {
            ledger[p as usize][if gate == 1 { 0 } else { 1 }] += e;
        });
        pc += len;
    }
    total + cu::gated_worst(&ledger) + cu::epilogue(&air)
}

impl std::fmt::Display for CostReport {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        let c = &self.config;
        writeln!(f, "rows: {} (2^{})", self.rows, c.log_rows)?;
        writeln!(f, "columns: {} committed of {} ({} circuit columns, the rest helper and mask columns)", self.columns, self.column_limit, self.circuit_columns)?;
        writeln!(f, "program: {} instructions, {} constraint lanes, {} registers", self.instructions, self.lanes, self.registers)?;
        writeln!(f, "sumcheck degree: {}", self.sumcheck_degree)?;
        writeln!(
            f,
            "configuration: blowup 2^{}, {} queries, {} out-of-domain points; registration bound 2^-{}",
            c.log_blowup, c.queries, c.ood_points, c.security_bits
        )?;
        writeln!(f, "interpreter ceiling: {} CU (static bound)", self.interpreter_ceiling_cu)?;
        writeln!(f, "verify ceiling: {} CU (verifier program's static bound; registration needs at most 1,390,000)", self.verify_ceiling_cu)?;
        writeln!(f, "verify cost: about {} CU (estimated: ceiling x 0.918, the highest measured ratio)", self.estimated_verify_cu)?;
        writeln!(f, "proof: {} bytes, {} staging transactions of {} bytes", self.proof_bytes, self.proof_upload_txs, CHUNK_BYTES)?;
        writeln!(
            f,
            "description: {} bytes, {} staging transactions, then {} REGISTER_AIR instruction(s) in one transaction",
            self.description_bytes, self.description_upload_txs, self.register_instructions
        )?;
        writeln!(f, "proving: about {:.2} s (estimated from measured prover throughput)", self.estimated_prove_seconds)?;
        match &self.refusal {
            None => write!(f, "fits one transaction under {CU_LIMIT} CU: yes"),
            Some(r) => write!(f, "fits one transaction under {CU_LIMIT} CU: no; {r}"),
        }
    }
}
