//! WebAssembly bindings of the solmath-stark prover and verifier core.
//!
//! Every function takes and returns plain bytes (`Uint8Array`) or JSON strings, so the
//! module works the same in a browser, a Web Worker and Node. Errors are thrown as a JS
//! `Error` whose `code` property names the failure (`"Description:Degree"`,
//! `"Prove:Unsatisfied"`, `"Trace:Magic"`, ...).
//!
//! * [`prove`]: proof bytes for a description, a trace file and the public input.
//! * [`verify`] / [`verify_detailed`]: the verifier core with the AIR interpreter, as the
//!   on-chain program runs it (AIR id bound into the transcript, `NoZk` weights).
//! * [`air_id`]: SHA-256 of the description (the AIR id and the seed of its account).
//! * [`info`]: what registration and verification will see: shape, proof length, whether
//!   registration accepts the description, the verify compute-unit ceiling.
//! * demo circuits and witnesses (Fibonacci, Poseidon2-24 chain) and a trace encoder.

use solmath_stark::{AirBinding, Digest32};
use solmath_stark_air::ceiling::{mask_cost, verify_ceiling};
use solmath_stark_air::stark_config;
use solmath_stark_prover::air::{
    prove_air, try_prove_air_fresh, AirEvaluator, AirProveError, AirRandomness, FreshProveError, MAX_FRESH_ATTEMPTS,
};
use solmath_stark_prover::trace::TraceFile;
use solmath_stark_prover::{Sha256, F};
use wasm_bindgen::prelude::*;

#[cfg(feature = "threads")]
pub use wasm_bindgen_rayon::init_thread_pool;

fn fail(code: &str, detail: &str) -> JsValue {
    let e = js_sys::Error::new(detail);
    let _ = js_sys::Reflect::set(&e, &JsValue::from_str("code"), &JsValue::from_str(code));
    e.into()
}

fn desc_err(e: solmath_stark_air::Error) -> JsValue {
    fail(&format!("Description:{e:?}"), &format!("the circuit description is invalid ({e:?})"))
}

/// Crate version and build flavour.
#[wasm_bindgen]
pub fn version() -> String {
    format!("{} {}", env!("CARGO_PKG_VERSION"), if cfg!(feature = "threads") { "threads" } else { "single-threaded" })
}

/// Bytes of WebAssembly linear memory in use. Linear memory never shrinks, so after a
/// proof this is the peak of the module's memory.
#[wasm_bindgen(js_name = memoryBytes)]
pub fn memory_bytes() -> f64 {
    #[cfg(target_arch = "wasm32")]
    {
        (core::arch::wasm32::memory_size(0) * 65536) as f64
    }
    #[cfg(not(target_arch = "wasm32"))]
    {
        0.0
    }
}

/// SHA-256 of the description: the AIR id.
#[wasm_bindgen(js_name = airId)]
pub fn air_id(description: &[u8]) -> Vec<u8> {
    Sha256.digest(&[description]).to_vec()
}

fn map_prove_error(err: AirProveError, explicit_seed: bool) -> JsValue {
    match err {
        AirProveError::Description(e) => desc_err(e),
        AirProveError::Prove(e) => {
            let name = format!("{e:?}");
            let short = name.split([' ', '{']).next().unwrap_or("").to_string();
            let msg = match e {
                solmath_stark_prover::ProveError::Unsatisfied { .. } => {
                    "the trace does not satisfy the circuit's constraints for these public inputs".to_string()
                }
                solmath_stark_prover::ProveError::Shape => {
                    "the trace has the wrong number of rows or columns for this circuit".to_string()
                }
                solmath_stark_prover::ProveError::NonCanonical => "a trace value is not below 2^31 - 1".to_string(),
                solmath_stark_prover::ProveError::Guard => {
                    if explicit_seed {
                        "the self-check failed for this seed; call again with a fresh seed".to_string()
                    } else {
                        format!(
                            "the self-check failed after {MAX_FRESH_ATTEMPTS} attempts with fresh seeds"
                        )
                    }
                }
                _ => format!("proving failed ({name})"),
            };
            fail(&format!("Prove:{short}"), &msg)
        }
    }
}

fn prove_result_object(proof: Vec<u8>, attempts: usize) -> JsValue {
    let o = js_sys::Object::new();
    let _ = js_sys::Reflect::set(&o, &"proof".into(), &js_sys::Uint8Array::from(&proof[..]).into());
    let _ = js_sys::Reflect::set(&o, &"attempts".into(), &JsValue::from_f64(attempts as f64));
    o.into()
}

fn prove_inner_wasm(
    description: &[u8],
    trace: &[u8],
    public_inputs: &[u8],
    seed: Option<Vec<u8>>,
) -> Result<(Vec<u8>, usize), JsValue> {
    let tr = TraceFile::decode(trace)
        .map_err(|e| fail(&format!("Trace:{e:?}"), &format!("the trace file is malformed ({e:?})")))?;
    match seed {
        Some(s) => {
            let arr: [u8; 32] = s
                .as_slice()
                .try_into()
                .map_err(|_| fail("Seed", "the seed must be 32 bytes"))?;
            let (proof, _) = prove_air(
                description,
                &[public_inputs],
                &tr.base,
                &tr.c1_ext,
                &AirRandomness::Seed(arr),
                false,
                Sha256,
            )
            .map_err(|e| map_prove_error(e, true))?;
            Ok((proof, 1))
        }
        None => {
            let res = try_prove_air_fresh(
                description,
                &[public_inputs],
                &tr.base,
                &tr.c1_ext,
                false,
                Sha256,
                || {
                    let mut s = [0u8; 32];
                    getrandom::fill(&mut s).map_err(|_| fail("Randomness", "no source of randomness"))?;
                    Ok(s)
                },
            )
            .map_err(|e| match e {
                FreshProveError::Seed(js_err) => js_err,
                FreshProveError::Prove(err) => map_prove_error(err, false),
            })?;
            Ok((res.proof, res.attempts))
        }
    }
}

/// Proves `trace` (a trace file, `ASTRACE1`) against `description` with public input
/// `public_inputs`. `seed` (32 bytes) fixes all prover randomness (leaf salts and the mask
/// column) and makes one attempt; without it, independent fresh 32-byte seeds are drawn
/// from `crypto.getRandomValues` / `getrandom` on `Prove:Guard` up to 8 attempts.
/// A seed must never be reused for two proofs that should stay unlinkable.
#[wasm_bindgen]
pub fn prove(description: &[u8], trace: &[u8], public_inputs: &[u8], seed: Option<Vec<u8>>) -> Result<Vec<u8>, JsValue> {
    prove_inner_wasm(description, trace, public_inputs, seed).map(|(proof, _)| proof)
}

/// Like [`prove`], returning `{ proof: Uint8Array, attempts: number }`.
/// `attempts` is a local diagnostic count (`1..=8`) and should not be published alongside the proof.
#[wasm_bindgen(js_name = proveWithAttempts)]
pub fn prove_with_attempts(
    description: &[u8],
    trace: &[u8],
    public_inputs: &[u8],
    seed: Option<Vec<u8>>,
) -> Result<JsValue, JsValue> {
    let (proof, attempts) = prove_inner_wasm(description, trace, public_inputs, seed)?;
    Ok(prove_result_object(proof, attempts))
}

/// Like [`prove_with_attempts`], drawing each independent 32-byte seed from `next_seed`.
/// Retries only on `Prove:Guard` up to 8 attempts; any other error or repeated seed stops at once.
#[wasm_bindgen(js_name = proveWithSeedSource)]
pub fn prove_with_seed_source(
    description: &[u8],
    trace: &[u8],
    public_inputs: &[u8],
    next_seed: &js_sys::Function,
) -> Result<JsValue, JsValue> {
    let tr = TraceFile::decode(trace)
        .map_err(|e| fail(&format!("Trace:{e:?}"), &format!("the trace file is malformed ({e:?})")))?;
    let res = try_prove_air_fresh(
        description,
        &[public_inputs],
        &tr.base,
        &tr.c1_ext,
        false,
        Sha256,
        || {
            let val = next_seed.call0(&JsValue::NULL)?;
            if !val.is_instance_of::<js_sys::Uint8Array>() {
                return Err(fail("Seed", "the seed source must return a 32-byte Uint8Array"));
            }
            let arr = js_sys::Uint8Array::from(val);
            if arr.length() != 32 {
                return Err(fail("Seed", "the seed must be 32 bytes"));
            }
            let mut s = [0u8; 32];
            arr.copy_to(&mut s);
            Ok(s)
        },
    )
    .map_err(|e| match e {
        FreshProveError::Seed(js_err) => js_err,
        FreshProveError::Prove(err) => map_prove_error(err, false),
    })?;
    Ok(prove_result_object(res.proof, res.attempts))
}

fn verify_inner(description: &[u8], public_inputs: &[u8], proof: &[u8]) -> Result<(), String> {
    let air = solmath_stark_air::view(description).map_err(|e| format!("Description:{e:?}"))?;
    let cfg = stark_config(&air, AirBinding::Hash(Sha256.digest(&[description])));
    solmath_stark::verify(&cfg, &[public_inputs], proof, &AirEvaluator { air }, &air.weights(), Sha256)
        .map_err(|e| format!("Verify:{e:?}"))
}

/// Verifies a proof off chain exactly as the on-chain `VERIFY` does (same core, same
/// interpreter, AIR id bound into the transcript).
#[wasm_bindgen]
pub fn verify(description: &[u8], public_inputs: &[u8], proof: &[u8]) -> bool {
    verify_inner(description, public_inputs, proof).is_ok()
}

/// [`verify`] with the reason: JSON `{"ok":true}` or `{"ok":false,"error":"Verify:Merkle"}`.
#[wasm_bindgen(js_name = verifyDetailed)]
pub fn verify_detailed(description: &[u8], public_inputs: &[u8], proof: &[u8]) -> String {
    match verify_inner(description, public_inputs, proof) {
        Ok(()) => "{\"ok\":true}".into(),
        Err(e) => format!("{{\"ok\":false,\"error\":\"{e}\"}}"),
    }
}

/// Checks a trace against `description` and `public_inputs` without generating a proof
/// (milliseconds instead of seconds). Returns JSON `{"ok":true}` or
/// `{"ok":false,"code":"...","row":...,"constraint":...,"message":"..."}`.
#[wasm_bindgen]
pub fn check(description: &[u8], trace: &[u8], public_inputs: &[u8]) -> String {
    use solmath_stark_prover::air::{build_helpers, check_rows};
    use solmath_stark_prover::poly::lift;

    let err_json = |code: &str, msg: &str| {
        let m = msg.replace('\\', "\\\\").replace('"', "\\\"");
        format!("{{\"ok\":false,\"code\":\"{code}\",\"message\":\"{m}\"}}")
    };

    if let Err(e) = solmath_stark_air::validate(description) {
        return err_json(&format!("Description:{e:?}"), &format!("the circuit description is invalid ({e:?})"));
    }
    let air = match solmath_stark_air::view(description) {
        Ok(a) => a,
        Err(e) => return err_json(&format!("Description:{e:?}"), &format!("the circuit description is invalid ({e:?})")),
    };
    let desc = match solmath_stark_air::builder::decode(description) {
        Ok(d) => d,
        Err(e) => return err_json(&format!("Description:{e:?}"), &format!("the circuit description is invalid ({e:?})")),
    };
    let tr = match TraceFile::decode(trace) {
        Ok(t) => t,
        Err(e) => return err_json(&format!("Trace:{e:?}"), &format!("the trace file is malformed ({e:?})")),
    };
    let id = Sha256.digest(&[description]);
    let cfg = stark_config(&air, AirBinding::Hash(id));
    let rows = 1usize << cfg.log_rows;
    if tr.log_rows != cfg.log_rows || tr.base.len() != cfg.base_cols || tr.base.iter().any(|c| c.len() != rows) {
        return err_json("Prove:Shape", "the trace has the wrong number of rows or columns for this circuit");
    }
    if tr.base.iter().any(|c| c.iter().any(|&v| v >= 0x7fff_ffff)) {
        return err_json("Prove:NonCanonical", "a trace value is not below 2^31 - 1");
    }
    let base_f: Vec<Vec<F>> = tr.base.iter().map(|c| c.iter().map(|&v| lift(v)).collect()).collect();
    let nb = cfg.base_cols;
    let n_c2 = cfg.c2_ext_cols;
    let mut c1_full = tr.c1_ext.clone();
    if let Some(z) = cfg.zk {
        if z.mask_col >= nb + n_c2 {
            let at = z.mask_col - nb - n_c2;
            if at > c1_full.len() {
                return err_json("Prove:Shape", "the trace C1 columns do not match the circuit");
            }
            c1_full.insert(at, vec![F::ZERO; rows]);
        }
    }
    if c1_full.len() != cfg.c1_ext_cols || c1_full.iter().any(|c| c.len() != rows) {
        return err_json("Prove:Shape", "the trace C1 columns do not match the circuit");
    }
    // Deterministic non-zero challenges for checking LogUp/batching consistency.
    let nch = cfg.num_challenges();
    let mut ch = Vec::with_capacity(nch);
    for i in 0..nch {
        let h = Sha256.digest(&[b"aspis-stark-check", &id, public_inputs, &(i as u32).to_le_bytes()]);
        let limb = |k: usize| (u32::from_le_bytes([h[k], h[k + 1], h[k + 2], h[k + 3]]) % 0x7fff_fffe) + 1;
        ch.push(F([limb(0), limb(4), limb(8), limb(12), limb(16)]));
    }
    let c2 = build_helpers(&desc, air, public_inputs, &base_f, &c1_full, n_c2, &ch);
    let mut cols: Vec<Vec<F>> = base_f;
    cols.extend(c2);
    cols.extend(c1_full);
    match check_rows(&desc, air, public_inputs, &cols, &ch) {
        Ok(()) => "{\"ok\":true}".into(),
        Err((usize::MAX, usize::MAX)) => {
            "{\"ok\":false,\"code\":\"Prove:Unsatisfied\",\"sumMismatch\":true,\"message\":\"lookup or copy sum terms do not sum to zero across the trace\"}".into()
        }
        Err((row, constraint)) => format!(
            "{{\"ok\":false,\"code\":\"Prove:Unsatisfied\",\"row\":{row},\"constraint\":{constraint},\"message\":\"constraint {constraint} is non-zero at row {row}\"}}"
        ),
    }
}

/// What the verifier program will see for this description, as JSON: the AIR id, the shape
/// (`logRows`, `logBlowup`, `queries`, column counts), `proofBytes` (the exact length of
/// every proof), the interpreter's `evalCeiling`, `register` (`"ok"` or the failing rule,
/// e.g. `"Security"`), and `verifyCeiling` (the compute-unit ceiling registration would
/// store for a public input of `public_len` bytes).
#[wasm_bindgen]
pub fn info(description: &[u8], public_len: usize) -> Result<String, JsValue> {
    let vinfo = solmath_stark_air::validate(description).map_err(desc_err)?;
    let air = solmath_stark_air::view(description).map_err(desc_err)?;
    let id = Sha256.digest(&[description]);
    let cfg = stark_config(&air, AirBinding::Hash(id));
    let proof_bytes = solmath_stark::layout::Layout::new(&cfg).proof_bytes;
    let reg = match solmath_stark_air::register(description) {
        Ok(_) => "ok".to_string(),
        Err(e) => format!("{e:?}"),
    };
    let ceil = verify_ceiling(&cfg, vinfo.cu_ceiling + mask_cost(&air), description.len(), public_len);
    let hex: String = id.iter().map(|b| format!("{b:02x}")).collect();
    Ok(format!(
        "{{\"airId\":\"{hex}\",\"descriptionBytes\":{},\"logRows\":{},\"logBlowup\":{},\"queries\":{},\"baseCols\":{},\"c1ExtCols\":{},\"c2ExtCols\":{},\"zk\":{},\"masked\":{},\"degree\":{},\"evalCeiling\":{},\"proofBytes\":{proof_bytes},\"register\":\"{reg}\",\"verifyCeiling\":{ceil}}}",
        description.len(),
        cfg.log_rows,
        cfg.log_blowup,
        cfg.queries,
        cfg.base_cols,
        cfg.c1_ext_cols,
        cfg.c2_ext_cols,
        cfg.zk.is_some(),
        air.masked,
        vinfo.degree,
        vinfo.cu_ceiling,
    ))
}

/// A demo circuit description: `kind` is `"fib"`, `"chain"`, `"masked-fib"`, or
/// `"masked-chain"`.
#[wasm_bindgen(js_name = demoCircuit)]
pub fn demo_circuit(kind: &str, log_rows: u8, log_blowup: u8, queries: u8) -> Result<Vec<u8>, JsValue> {
    use solmath_stark_prover::demo::{chain_air_tight, fib_air, masked_chain, masked_fib};
    if !(4..=20).contains(&log_rows) || !(1..=20).contains(&log_blowup) {
        return Err(fail("Demo", "log_rows must be 4..20 and log_blowup 1..20"));
    }
    let d = match kind {
        "fib" => fib_air(log_rows, log_blowup, queries, true),
        "chain" => chain_air_tight(log_rows, log_blowup, queries, true),
        "masked-fib" => masked_fib(log_rows, log_blowup, queries),
        "masked-chain" => masked_chain(log_rows, log_blowup, queries),
        _ => return Err(fail("Demo", "kind must be \"fib\", \"chain\", \"masked-fib\", or \"masked-chain\"")),
    };
    Ok(solmath_stark_air::builder::encode(&d))
}

fn witness_object(trace: Vec<u8>, public: Vec<u8>) -> JsValue {
    let o = js_sys::Object::new();
    let _ = js_sys::Reflect::set(&o, &"trace".into(), &js_sys::Uint8Array::from(&trace[..]).into());
    let _ = js_sys::Reflect::set(&o, &"publicInputs".into(), &js_sys::Uint8Array::from(&public[..]).into());
    o.into()
}

fn fib_witness_bytes(log_rows: u32, a0: u32, b0: u32) -> (Vec<u8>, Vec<u8>) {
    let (t, pv) = solmath_stark_prover::demo::fib_trace(log_rows, a0, b0);
    (TraceFile { log_rows, base: t, c1_ext: vec![] }.encode(), solmath_stark_prover::demo::pub_bytes(&pv))
}

/// Trace file and public input (`a0, b0, b_last` as little-endian `u32`) of the Fibonacci
/// demo from `(a0, b0)`: `{ trace, publicInputs }`.
#[wasm_bindgen(js_name = demoFibWitness)]
pub fn demo_fib_witness(log_rows: u32, a0: u32, b0: u32) -> Result<JsValue, JsValue> {
    if a0 >= 0x7fff_ffff || b0 >= 0x7fff_ffff || !(4..=20).contains(&log_rows) {
        return Err(fail("Demo", "a0 and b0 must be below 2^31 - 1, log_rows 4..20"));
    }
    let (t, p) = fib_witness_bytes(log_rows, a0, b0);
    Ok(witness_object(t, p))
}

/// Trace file and public input (24 initial lanes then 24 final lanes, `u32` LE) of the
/// Poseidon2-24 chain demo from its 24-lane initial state.
#[wasm_bindgen(js_name = demoChainWitness)]
pub fn demo_chain_witness(log_rows: u8, init: Vec<u32>) -> Result<JsValue, JsValue> {
    let init: [u32; 24] = init.as_slice().try_into().map_err(|_| fail("Demo", "the initial state has 24 lanes"))?;
    if init.iter().any(|&v| v >= 0x7fff_ffff) || !(4..=20).contains(&log_rows) {
        return Err(fail("Demo", "lanes must be below 2^31 - 1, log_rows 4..20"));
    }
    let (t, pv) = solmath_stark_prover::demo::chain_trace(log_rows, init);
    let trace = TraceFile { log_rows: log_rows as u32, base: t, c1_ext: vec![] }.encode();
    Ok(witness_object(trace, solmath_stark_prover::demo::pub_bytes(&pv)))
}

/// A trace file from base columns: `columns` holds `n_base` columns of `2^log_rows`
/// canonical M31 values, column after column. Circuits with C1 extension columns pass
/// `c1` with five `u32` limbs per row, column after column (or an empty array).
#[wasm_bindgen(js_name = encodeTrace)]
pub fn encode_trace(log_rows: u32, n_base: u32, columns: Vec<u32>, c1: Vec<u32>) -> Result<Vec<u8>, JsValue> {
    let rows = 1usize << log_rows;
    if columns.len() != rows * n_base as usize || c1.len() % (5 * rows) != 0 || log_rows > 24 {
        return Err(fail("Trace:Shape", "column data does not match log_rows and the column count"));
    }
    let base: Vec<Vec<u32>> = columns.chunks(rows).map(|c| c.to_vec()).collect();
    let c1_ext: Vec<Vec<F>> = c1.chunks(5 * rows).map(|c| c.chunks(5).map(|l| F([l[0], l[1], l[2], l[3], l[4]])).collect()).collect();
    Ok(TraceFile { log_rows, base, c1_ext }.encode())
}

// ---- diagnostics (`solmath-stark-explain`) ----

fn format_location(l: &solmath_stark_explain::Location) -> Option<String> {
    let mut parts: Vec<String> = Vec::new();
    if let Some(b) = l.byte_offset {
        parts.push(format!("byte {b}"));
    }
    if let Some(f) = &l.field {
        parts.push(format!("field {f}"));
    }
    if let Some(r) = l.transcript_row {
        parts.push(format!("transcript row {r}"));
    }
    if let Some(r) = l.round {
        parts.push(format!("round {r}"));
    }
    if let Some(q) = l.query {
        parts.push(format!("query {q}"));
    }
    if let Some(t) = &l.tree {
        parts.push(format!("tree {t}"));
    }
    if let Some(x) = l.leaf {
        parts.push(format!("leaf {x}"));
    }
    if let Some(x) = l.fold_level {
        parts.push(format!("fold level {x}"));
    }
    if let Some(x) = l.constraint {
        parts.push(format!("constraint {x}"));
    }
    if let Some(x) = l.instruction {
        parts.push(format!("instruction {x}"));
    }
    if let Some(x) = l.register {
        parts.push(format!("register {x}"));
    }
    if let Some(x) = l.public_input {
        parts.push(format!("public input {x}"));
    }
    if let Some(x) = l.row_set {
        parts.push(format!("row set {x}"));
    }
    if let Some(x) = l.table {
        parts.push(format!("table {x}"));
    }
    if let Some(x) = l.entry {
        parts.push(format!("entry {x}"));
    }
    if parts.is_empty() {
        None
    } else {
        Some(parts.join(", "))
    }
}

fn explain_report_json(report: &solmath_stark_explain::Report) -> String {
    use solmath_stark_explain::json::Json;
    let mut o = Json::obj()
        .with("ok", report.accepted.into())
        .with("consistent", report.consistent.into())
        .with("reference", (&report.reference).into())
        .with_opt("referenceError", report.reference_error.as_ref())
        .with("text", report.to_text().into())
        .with("raw", report.to_json());
    if let Some(f) = &report.failure {
        o = o
            .with("stage", f.stage.name().into())
            .with("check", (&f.check).into())
            .with_opt("rule", f.rule.as_ref())
            .with("failed", (&f.message).into())
            .with_opt("where", format_location(&f.location))
            .with_opt("expected", f.expected.as_ref())
            .with_opt("actual", f.actual.as_ref())
            .with("cause", (&f.cause).into())
            .with(
                "suggestions",
                Json::Arr(f.suggestions.iter().map(|s| s.into()).collect()),
            )
            .with(
                "details",
                Json::Arr(f.details.iter().map(|s| s.into()).collect()),
            );
    }
    o.render()
}

/// Runs `solmath-stark-explain` on a proof, returning a structured JSON diagnostics report
/// (`ok`, `stage`, `check`, `failed`, `where`, `expected`, `actual`, `cause`, `consistent`, `text`, `raw`).
#[wasm_bindgen(js_name = explainProof)]
pub fn explain_proof_wasm(description: &[u8], public_inputs: &[u8], proof: &[u8]) -> String {
    let report = solmath_stark_explain::explain_proof(description, &[public_inputs], proof, None);
    explain_report_json(&report)
}

/// Runs `solmath-stark-explain` on an AIR description (validity or full registration rules),
/// returning a structured JSON diagnostics report.
#[wasm_bindgen(js_name = explainDescription)]
pub fn explain_description_wasm(description: &[u8], registration: bool) -> String {
    let report = solmath_stark_explain::explain_description(description, registration);
    explain_report_json(&report)
}

// ---- template crypto helpers & public-input packing ----

const M31_P: u32 = solmath_stark_circuit::P;

fn check_m31_slice(label: &str, vals: &[u32]) -> Result<(), JsValue> {
    if vals.iter().any(|&v| v >= M31_P) {
        return Err(fail("Template:Field", &format!("{label}: every element must be < 2^31 - 1")));
    }
    Ok(())
}

fn check_domain(label: &str, d: u32) -> Result<(), JsValue> {
    if d == 0 || d >= M31_P {
        return Err(fail("Template:Domain", &format!("{label}: domain must be nonzero and < 2^31 - 1")));
    }
    Ok(())
}

fn to_digest10(label: &str, vals: &[u32]) -> Result<[u32; 10], JsValue> {
    check_m31_slice(label, vals)?;
    vals.try_into()
        .map_err(|_| fail("Template:Shape", &format!("{label}: expected 10 M31 elements, got {}", vals.len())))
}

fn to_siblings(label: &str, flat: &[u32], depth: usize) -> Result<Vec<[u32; 10]>, JsValue> {
    check_m31_slice(label, flat)?;
    if flat.len() != depth * 10 {
        return Err(fail(
            "Template:Shape",
            &format!("{label}: expected {} M31 elements (depth {depth} * 10), got {}", depth * 10, flat.len()),
        ));
    }
    Ok(flat.chunks_exact(10).map(|c| c.try_into().unwrap()).collect())
}

/// Encodes a 32-byte value (e.g. a Solana public key or SHA-256 digest) into 9 canonical
/// 30-bit M31 field elements (`solmath_stark_gadgets::templates::encode_bytes32`).
#[wasm_bindgen(js_name = encodeBytes32)]
pub fn encode_bytes32_wasm(bytes: &[u8]) -> Result<Vec<u32>, JsValue> {
    let arr: [u8; 32] = bytes
        .try_into()
        .map_err(|_| fail("Template:Shape", &format!("encodeBytes32 expects 32 bytes, got {}", bytes.len())))?;
    Ok(solmath_stark_gadgets::templates::encode_bytes32(&arr).to_vec())
}

/// Packs canonical M31 public-input values as little-endian `u32` bytes.
#[wasm_bindgen(js_name = packPublicInputs)]
pub fn pack_public_inputs_wasm(values: Vec<u32>) -> Result<Vec<u8>, JsValue> {
    check_m31_slice("publicInputs", &values)?;
    Ok(solmath_stark_circuit::prove::public_bytes(&values))
}

/// Computes a Poseidon2-24 Merkle leaf digest `hash(domain, secret)` (10 M31 elements).
#[wasm_bindgen(js_name = merkleLeaf)]
pub fn merkle_leaf_wasm(domain: u32, secret: Vec<u32>) -> Result<Vec<u32>, JsValue> {
    check_domain("leafDomain", domain)?;
    if secret.is_empty() {
        return Err(fail("Template:Shape", "secret must be non-empty"));
    }
    check_m31_slice("secret", &secret)?;
    Ok(solmath_stark_gadgets::poseidon::native_hash(domain, &secret).to_vec())
}

/// Builds a Merkle root and sibling path from a flat list of 10-element leaf digests.
/// Returns JSON `{"root":[...10],"siblings":[[...10],...]}`.
#[wasm_bindgen(js_name = merkleProof)]
pub fn merkle_proof_wasm(node_domain: u32, leaves_flat: Vec<u32>, depth: usize, index: usize) -> Result<String, JsValue> {
    use solmath_stark_explain::json::Json;
    check_domain("nodeDomain", node_domain)?;
    if depth == 0 || depth >= 32 {
        return Err(fail("Template:Shape", "depth must be in 1..32"));
    }
    if index >= (1usize << depth) {
        return Err(fail("Template:Shape", "leaf index out of range for depth"));
    }
    if leaves_flat.is_empty() || leaves_flat.len() % 10 != 0 {
        return Err(fail("Template:Shape", "leavesFlat length must be a positive multiple of 10"));
    }
    check_m31_slice("leavesFlat", &leaves_flat)?;
    let leaves: Vec<[u32; 10]> = leaves_flat.chunks_exact(10).map(|c| c.try_into().unwrap()).collect();
    let (root, siblings) = solmath_stark_gadgets::templates::merkle_proof(node_domain, &leaves, depth, index);
    let root_json = Json::Arr(root.into_iter().map(|v| v.into()).collect());
    let sibs_json = Json::Arr(
        siblings
            .into_iter()
            .map(|s| Json::Arr(s.into_iter().map(|v| v.into()).collect()))
            .collect(),
    );
    Ok(Json::obj().with("root", root_json).with("siblings", sibs_json).render())
}

/// Computes an application-scoped claim nullifier `hash(nullifier_domain, [secret..., app_id])` (10 M31 elements).
#[wasm_bindgen(js_name = deriveNullifier)]
pub fn derive_nullifier_wasm(nullifier_domain: u32, secret: Vec<u32>, app_id: u32) -> Result<Vec<u32>, JsValue> {
    check_domain("nullifierDomain", nullifier_domain)?;
    if secret.is_empty() {
        return Err(fail("Template:Shape", "secret must be non-empty"));
    }
    if app_id >= M31_P {
        return Err(fail("Template:Field", "appId must be < 2^31 - 1"));
    }
    check_m31_slice("secret", &secret)?;
    let mut msg = Vec::with_capacity(secret.len() + 1);
    msg.extend_from_slice(&secret);
    msg.push(app_id);
    Ok(solmath_stark_gadgets::poseidon::native_hash(nullifier_domain, &msg).to_vec())
}

/// Computes a range-check value commitment `hash(commitment_domain, [value, blinding...])` (10 M31 elements).
#[wasm_bindgen(js_name = deriveCommitment)]
pub fn derive_commitment_wasm(commitment_domain: u32, value: u32, blinding: Vec<u32>) -> Result<Vec<u32>, JsValue> {
    check_domain("commitmentDomain", commitment_domain)?;
    if value >= M31_P {
        return Err(fail("Template:Field", "value must be < 2^31 - 1"));
    }
    if blinding.is_empty() {
        return Err(fail("Template:Shape", "blinding must be non-empty"));
    }
    check_m31_slice("blinding", &blinding)?;
    let mut msg = Vec::with_capacity(1 + blinding.len());
    msg.push(value);
    msg.extend_from_slice(&blinding);
    Ok(solmath_stark_gadgets::poseidon::native_hash(commitment_domain, &msg).to_vec())
}

// ---- template compilation and witness builders ----

fn cost_report_json(r: &solmath_stark_circuit::CostReport, masked: bool) -> String {
    use solmath_stark_explain::json::Json;
    Json::obj()
        .with("rows", r.rows.into())
        .with("columns", r.columns.into())
        .with("circuitColumns", r.circuit_columns.into())
        .with("columnLimit", r.column_limit.into())
        .with("lanes", r.lanes.into())
        .with("instructions", r.instructions.into())
        .with("registers", r.registers.into())
        .with("sumcheckDegree", r.sumcheck_degree.into())
        .with("logRows", (r.config.log_rows as u32).into())
        .with("logBlowup", (r.config.log_blowup as u32).into())
        .with("queries", (r.config.queries as u32).into())
        .with("oodPoints", (r.config.ood_points as u32).into())
        .with("securityBits", r.config.security_bits.into())
        .with("masked", masked.into())
        .with("interpreterCeilingCu", r.interpreter_ceiling_cu.into())
        .with("verifyCeilingCu", r.verify_ceiling_cu.into())
        .with("estimatedVerifyCu", r.estimated_verify_cu.into())
        .with("proofBytes", r.proof_bytes.into())
        .with("descriptionBytes", r.description_bytes.into())
        .with("proofUploadTxs", r.proof_upload_txs.into())
        .with("descriptionUploadTxs", r.description_upload_txs.into())
        .with("registerInstructions", r.register_instructions.into())
        .with("fitsOneTransaction", r.fits_one_transaction.into())
        .with_opt("refusal", r.refusal.as_ref())
        .render()
}

fn compiled_template_object(compiled: &solmath_stark_circuit::Compiled) -> JsValue {
    let hex: String = compiled.id.iter().map(|b| format!("{b:02x}")).collect();
    let report = cost_report_json(&compiled.report, compiled.desc.masked);
    let o = js_sys::Object::new();
    let _ = js_sys::Reflect::set(
        &o,
        &"description".into(),
        &js_sys::Uint8Array::from(&compiled.description[..]).into(),
    );
    let _ = js_sys::Reflect::set(&o, &"airId".into(), &js_sys::Uint8Array::from(&compiled.id[..]).into());
    let _ = js_sys::Reflect::set(&o, &"airIdHex".into(), &JsValue::from_str(&hex));
    let _ = js_sys::Reflect::set(&o, &"report".into(), &JsValue::from_str(&report));
    o.into()
}

fn template_witness_object(
    circuit: &solmath_stark_circuit::Circuit,
    compiled: &solmath_stark_circuit::Compiled,
    trace: &solmath_stark_circuit::Trace,
    publics: &[u32],
) -> Result<JsValue, JsValue> {
    let rep = circuit.check(trace);
    if !rep.ok() {
        return Err(fail("Prove:Unsatisfied", &format!("{rep}")));
    }
    let target_rows = 1usize << compiled.desc.log_rows;
    let mut base = trace
        .columns()
        .ok_or_else(|| fail("Template:Witness", "trace has unassigned cells"))?;
    if compiled.desc.masked {
        for v in &mut base {
            if v.len() < target_rows {
                v.resize(target_rows, 0);
            }
        }
    }
    let trace_bytes = TraceFile { log_rows: compiled.desc.log_rows as u32, base, c1_ext: vec![] }.encode();
    let pub_bytes = solmath_stark_circuit::prove::public_bytes(publics);
    let o = js_sys::Object::new();
    let _ = js_sys::Reflect::set(&o, &"trace".into(), &js_sys::Uint8Array::from(&trace_bytes[..]).into());
    let _ = js_sys::Reflect::set(&o, &"publicInputs".into(), &js_sys::Uint8Array::from(&pub_bytes[..]).into());
    let _ = js_sys::Reflect::set(&o, &"publics".into(), &js_sys::Uint32Array::from(publics).into());
    Ok(o.into())
}

fn allowlist_cfg(
    depth: usize,
    secret_len: usize,
    bound_len: usize,
    leaf_domain: u32,
    node_domain: u32,
    masked: bool,
) -> Result<solmath_stark_gadgets::templates::AllowlistConfig, JsValue> {
    if depth == 0 || secret_len == 0 {
        return Err(fail("Template:Shape", "depth and secretLen must be >= 1"));
    }
    check_domain("leafDomain", leaf_domain)?;
    check_domain("nodeDomain", node_domain)?;
    if leaf_domain == node_domain {
        return Err(fail("Template:Domain", "leafDomain and nodeDomain must be distinct"));
    }
    Ok(solmath_stark_gadgets::templates::AllowlistConfig {
        depth,
        secret_len,
        bound_len,
        domains: solmath_stark_gadgets::MerkleDomains { leaf: leaf_domain, node: node_domain },
        masked,
    })
}

#[wasm_bindgen(js_name = templateAllowlistCompile)]
pub fn template_allowlist_compile(
    depth: usize,
    secret_len: usize,
    bound_len: usize,
    leaf_domain: u32,
    node_domain: u32,
    masked: bool,
) -> Result<JsValue, JsValue> {
    let cfg = allowlist_cfg(depth, secret_len, bound_len, leaf_domain, node_domain, masked)?;
    let tpl = solmath_stark_gadgets::templates::allowlist(cfg)
        .map_err(|e| fail("Template:Compile", &e.to_string()))?;
    Ok(compiled_template_object(&tpl.compiled))
}

#[wasm_bindgen(js_name = templateAllowlistWitness)]
#[allow(clippy::too_many_arguments)]
pub fn template_allowlist_witness(
    depth: usize,
    secret_len: usize,
    bound_len: usize,
    leaf_domain: u32,
    node_domain: u32,
    masked: bool,
    root: Vec<u32>,
    bound: Vec<u32>,
    secret: Vec<u32>,
    index: u64,
    siblings_flat: Vec<u32>,
) -> Result<JsValue, JsValue> {
    let cfg = allowlist_cfg(depth, secret_len, bound_len, leaf_domain, node_domain, masked)?;
    if secret.len() != secret_len {
        return Err(fail("Template:Shape", "secret length does not match secretLen"));
    }
    if bound.len() != bound_len {
        return Err(fail("Template:Shape", "bound length does not match boundLen"));
    }
    check_m31_slice("secret", &secret)?;
    check_m31_slice("bound", &bound)?;
    let root_arr = to_digest10("root", &root)?;
    let siblings = to_siblings("siblings", &siblings_flat, depth)?;
    let tpl = solmath_stark_gadgets::templates::allowlist(cfg)
        .map_err(|e| fail("Template:Compile", &e.to_string()))?;
    let public = solmath_stark_gadgets::templates::AllowlistPublic { root: root_arr, bound };
    let witness = solmath_stark_gadgets::templates::AllowlistWitness { secret, index, siblings };
    let trace = tpl
        .witness(&public, &witness)
        .map_err(|e| fail("Template:Witness", &e.to_string()))?;
    template_witness_object(&tpl.circuit, &tpl.compiled, &trace, &public.to_publics())
}

#[allow(clippy::too_many_arguments)]
fn claim_cfg(
    depth: usize,
    secret_len: usize,
    app_id: u32,
    bound_len: usize,
    leaf_domain: u32,
    node_domain: u32,
    nullifier_domain: u32,
    masked: bool,
) -> Result<solmath_stark_gadgets::templates::ClaimConfig, JsValue> {
    if depth == 0 || secret_len == 0 {
        return Err(fail("Template:Shape", "depth and secretLen must be >= 1"));
    }
    if app_id >= M31_P {
        return Err(fail("Template:Field", "appId must be < 2^31 - 1"));
    }
    check_domain("leafDomain", leaf_domain)?;
    check_domain("nodeDomain", node_domain)?;
    check_domain("nullifierDomain", nullifier_domain)?;
    if leaf_domain == node_domain || leaf_domain == nullifier_domain || node_domain == nullifier_domain {
        return Err(fail("Template:Domain", "leaf, node, and nullifier domains must be pairwise distinct"));
    }
    Ok(solmath_stark_gadgets::templates::ClaimConfig {
        depth,
        secret_len,
        app_id,
        bound_len,
        domains: solmath_stark_gadgets::templates::ClaimDomains {
            leaf: leaf_domain,
            node: node_domain,
            nullifier: nullifier_domain,
        },
        masked,
    })
}

#[wasm_bindgen(js_name = templateClaimCompile)]
#[allow(clippy::too_many_arguments)]
pub fn template_claim_compile(
    depth: usize,
    secret_len: usize,
    app_id: u32,
    bound_len: usize,
    leaf_domain: u32,
    node_domain: u32,
    nullifier_domain: u32,
    masked: bool,
) -> Result<JsValue, JsValue> {
    let cfg = claim_cfg(depth, secret_len, app_id, bound_len, leaf_domain, node_domain, nullifier_domain, masked)?;
    let tpl = solmath_stark_gadgets::templates::claim(cfg)
        .map_err(|e| fail("Template:Compile", &e.to_string()))?;
    Ok(compiled_template_object(&tpl.compiled))
}

#[wasm_bindgen(js_name = templateClaimWitness)]
#[allow(clippy::too_many_arguments)]
pub fn template_claim_witness(
    depth: usize,
    secret_len: usize,
    app_id: u32,
    bound_len: usize,
    leaf_domain: u32,
    node_domain: u32,
    nullifier_domain: u32,
    masked: bool,
    root: Vec<u32>,
    nullifier: Vec<u32>,
    bound: Vec<u32>,
    secret: Vec<u32>,
    index: u64,
    siblings_flat: Vec<u32>,
) -> Result<JsValue, JsValue> {
    let cfg = claim_cfg(depth, secret_len, app_id, bound_len, leaf_domain, node_domain, nullifier_domain, masked)?;
    if secret.len() != secret_len {
        return Err(fail("Template:Shape", "secret length does not match secretLen"));
    }
    if bound.len() != bound_len {
        return Err(fail("Template:Shape", "bound length does not match boundLen"));
    }
    check_m31_slice("secret", &secret)?;
    check_m31_slice("bound", &bound)?;
    let root_arr = to_digest10("root", &root)?;
    let nf_arr = to_digest10("nullifier", &nullifier)?;
    let siblings = to_siblings("siblings", &siblings_flat, depth)?;
    let tpl = solmath_stark_gadgets::templates::claim(cfg)
        .map_err(|e| fail("Template:Compile", &e.to_string()))?;
    let public = solmath_stark_gadgets::templates::ClaimPublic { root: root_arr, nullifier: nf_arr, bound };
    let witness = solmath_stark_gadgets::templates::ClaimWitness { secret, index, siblings };
    let trace = tpl
        .witness(&public, &witness)
        .map_err(|e| fail("Template:Witness", &e.to_string()))?;
    template_witness_object(&tpl.circuit, &tpl.compiled, &trace, &public.to_publics())
}

#[wasm_bindgen(js_name = templatePreimageCompile)]
pub fn template_preimage_compile(len: usize, bound_len: usize, domain: u32, masked: bool) -> Result<JsValue, JsValue> {
    if len == 0 {
        return Err(fail("Template:Shape", "len must be >= 1"));
    }
    check_domain("domain", domain)?;
    let tpl = solmath_stark_gadgets::templates::preimage(solmath_stark_gadgets::templates::PreimageConfig {
        len,
        bound_len,
        domain,
        masked,
    })
    .map_err(|e| fail("Template:Compile", &e.to_string()))?;
    Ok(compiled_template_object(&tpl.compiled))
}

#[wasm_bindgen(js_name = templatePreimageWitness)]
pub fn template_preimage_witness(
    len: usize,
    bound_len: usize,
    domain: u32,
    masked: bool,
    digest: Vec<u32>,
    bound: Vec<u32>,
    preimage: Vec<u32>,
) -> Result<JsValue, JsValue> {
    if len == 0 || preimage.len() != len {
        return Err(fail("Template:Shape", "preimage length must equal len >= 1"));
    }
    if bound.len() != bound_len {
        return Err(fail("Template:Shape", "bound length does not match boundLen"));
    }
    check_domain("domain", domain)?;
    check_m31_slice("preimage", &preimage)?;
    check_m31_slice("bound", &bound)?;
    let digest_arr = to_digest10("digest", &digest)?;
    let tpl = solmath_stark_gadgets::templates::preimage(solmath_stark_gadgets::templates::PreimageConfig {
        len,
        bound_len,
        domain,
        masked,
    })
    .map_err(|e| fail("Template:Compile", &e.to_string()))?;
    let public = solmath_stark_gadgets::templates::PreimagePublic { digest: digest_arr, bound };
    let witness = solmath_stark_gadgets::templates::PreimageWitness { preimage };
    let trace = tpl
        .witness(&public, &witness)
        .map_err(|e| fail("Template:Witness", &e.to_string()))?;
    template_witness_object(&tpl.circuit, &tpl.compiled, &trace, &public.to_publics())
}

#[wasm_bindgen(js_name = templateRangeCheckCompile)]
pub fn template_range_check_compile(
    bits: u32,
    blinding_len: usize,
    bound_len: usize,
    domain: u32,
    masked: bool,
) -> Result<JsValue, JsValue> {
    if !(1..=30).contains(&bits) || blinding_len == 0 {
        return Err(fail("Template:Shape", "bits must be in 1..=30 and blindingLen >= 1"));
    }
    check_domain("domain", domain)?;
    let tpl = solmath_stark_gadgets::templates::range_check(solmath_stark_gadgets::templates::RangeCheckConfig {
        bits,
        blinding_len,
        bound_len,
        domain,
        masked,
    })
    .map_err(|e| fail("Template:Compile", &e.to_string()))?;
    Ok(compiled_template_object(&tpl.compiled))
}

#[wasm_bindgen(js_name = templateRangeCheckWitness)]
#[allow(clippy::too_many_arguments)]
pub fn template_range_check_witness(
    bits: u32,
    blinding_len: usize,
    bound_len: usize,
    domain: u32,
    masked: bool,
    commitment: Vec<u32>,
    min: u32,
    max: u32,
    bound: Vec<u32>,
    value: u32,
    blinding: Vec<u32>,
) -> Result<JsValue, JsValue> {
    if !(1..=30).contains(&bits) || blinding_len == 0 || blinding.len() != blinding_len {
        return Err(fail("Template:Shape", "bits must be in 1..=30 and blinding length must equal blindingLen >= 1"));
    }
    if bound.len() != bound_len {
        return Err(fail("Template:Shape", "bound length does not match boundLen"));
    }
    check_domain("domain", domain)?;
    if min >= M31_P || max >= M31_P || value >= M31_P {
        return Err(fail("Template:Field", "min, max, and value must be < 2^31 - 1"));
    }
    check_m31_slice("blinding", &blinding)?;
    check_m31_slice("bound", &bound)?;
    let cm_arr = to_digest10("commitment", &commitment)?;
    let tpl = solmath_stark_gadgets::templates::range_check(solmath_stark_gadgets::templates::RangeCheckConfig {
        bits,
        blinding_len,
        bound_len,
        domain,
        masked,
    })
    .map_err(|e| fail("Template:Compile", &e.to_string()))?;
    let public = solmath_stark_gadgets::templates::RangeCheckPublic { commitment: cm_arr, min, max, bound };
    let witness = solmath_stark_gadgets::templates::RangeCheckWitness { value, blinding };
    let trace = tpl
        .witness(&public, &witness)
        .map_err(|e| fail("Template:Witness", &e.to_string()))?;
    template_witness_object(&tpl.circuit, &tpl.compiled, &trace, &public.to_publics())
}

#[cfg(test)]
mod tests {
    use super::*;

    /// Fixed-seed proofs of the native build; the Node test compares the wasm32 proofs
    /// with these digests byte for byte.
    #[test]
    fn native_fixed_seed_digests() {
        for (kind, n) in [("fib", 10u8), ("chain", 10u8)] {
            let d = demo_circuit(kind, n, 13, 21).unwrap();
            let (t, p) = if kind == "fib" {
                fib_witness_bytes(n as u32, 2, 3)
            } else {
                let init: [u32; 24] = core::array::from_fn(|i| 1000 + 17 * i as u32);
                let (t, pv) = solmath_stark_prover::demo::chain_trace(n, init);
                (TraceFile { log_rows: n as u32, base: t, c1_ext: vec![] }.encode(), solmath_stark_prover::demo::pub_bytes(&pv))
            };
            let proof = prove(&d, &t, &p, Some(vec![7u8; 32])).ok().unwrap();
            assert!(verify(&d, &p, &proof));
            let h: String = Sha256.digest(&[&proof]).iter().map(|b| format!("{b:02x}")).collect();
            println!("{kind} n={n} proof {} bytes sha256 {h}", proof.len());
        }
    }
}
