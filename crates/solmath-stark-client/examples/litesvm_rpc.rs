//! Minimal Solana JSON-RPC HTTP server backed by LiteSVM 0.16.0 (Agave 4.2.1 sBPF v3).
//!
//! Used for local end-to-end tests of `@solmath/stark` (Node and headless browser) against
//! the exact production sBPF v3 ELFs (`$STARK_ELF_DIR/{solmath_stark_verifier,solmath_stark_example_caller,aspis_upload}.so`).
//!
//! Usage:
//!   STARK_ELF_DIR=/path/to/elfs cargo run --manifest-path aspis-stark-workspace/Cargo.toml \
//!     --release -p solmath-stark-client --example litesvm_rpc -- 127.0.0.1:18999

use solmath_stark_client::{Address, Programs};
use base64::Engine;
use litesvm::LiteSVM;
use serde_json::{json, Value};
use solana_account::Account;
use solana_compute_budget::compute_budget::ComputeBudget;
use solana_transaction::versioned::VersionedTransaction;
use solana_transaction_error::TransactionError;
use std::collections::HashMap;
use std::io::{BufRead, BufReader, Read, Write};
use std::net::TcpListener;
use std::path::Path;
use std::sync::{Arc, Mutex};

struct TxRecord {
    slot: u64,
    err: Option<Value>,
    fee: u64,
    cu: u64,
    logs: Vec<String>,
    return_data: Option<(String, String)>,
}

struct State {
    svm: LiteSVM,
    slot: u64,
    records: HashMap<String, TxRecord>,
}

fn tx_err_json(e: &TransactionError) -> Value {
    match e {
        TransactionError::InstructionError(i, ie) => match ie {
            solana_instruction::error::InstructionError::Custom(c) => {
                json!({ "InstructionError": [i, { "Custom": c }] })
            }
            other => json!({ "InstructionError": [i, format!("{other:?}")] }),
        },
        other => json!(format!("{other:?}")),
    }
}

fn decode_tx(b64: &str) -> Result<VersionedTransaction, String> {
    let bytes = base64::engine::general_purpose::STANDARD
        .decode(b64)
        .map_err(|e| format!("base64 decode: {e}"))?;
    wincode::deserialize::<VersionedTransaction>(&bytes).map_err(|e| format!("tx deserialize: {e}"))
}

fn handle_rpc(state: &Mutex<State>, req: &Value) -> Value {
    let id = req.get("id").cloned().unwrap_or(json!(1));
    let method = req.get("method").and_then(Value::as_str).unwrap_or("");
    let params = req.get("params").and_then(Value::as_array);
    let mut st = state.lock().unwrap();

    let res: Result<Value, (i64, String)> = match method {
        "getHealth" => Ok(json!("ok")),
        "getBlockHeight" => Ok(json!(st.slot)),
        "getLatestBlockhash" => {
            st.svm.expire_blockhash();
            let bh = bs58::encode(st.svm.latest_blockhash().to_bytes()).into_string();
            let lvh = st.slot + 300;
            Ok(json!({
                "context": { "slot": st.slot },
                "value": { "blockhash": bh, "lastValidBlockHeight": lvh }
            }))
        }
        "getMinimumBalanceForRentExemption" => {
            let len = params.and_then(|p| p.first()).and_then(Value::as_u64).unwrap_or(0) as usize;
            Ok(json!(st.svm.minimum_balance_for_rent_exemption(len)))
        }
        "getBalance" => {
            let addr_str = params.and_then(|p| p.first()).and_then(Value::as_str).unwrap_or("");
            match addr_str.parse::<Address>() {
                Ok(addr) => Ok(json!({
                    "context": { "slot": st.slot },
                    "value": st.svm.get_balance(&addr).unwrap_or(0)
                })),
                Err(e) => Err((-32602, format!("invalid address: {e}"))),
            }
        }
        "getAccountInfo" => {
            let addr_str = params.and_then(|p| p.first()).and_then(Value::as_str).unwrap_or("");
            match addr_str.parse::<Address>() {
                Ok(addr) => {
                    let val = match st.svm.get_account(&addr).filter(|a| a.lamports > 0) {
                        Some(a) => json!({
                            "data": [base64::engine::general_purpose::STANDARD.encode(&a.data), "base64"],
                            "executable": a.executable,
                            "lamports": a.lamports,
                            "owner": a.owner.to_string(),
                            "rentEpoch": a.rent_epoch,
                            "space": a.data.len()
                        }),
                        None => Value::Null,
                    };
                    Ok(json!({ "context": { "slot": st.slot }, "value": val }))
                }
                Err(e) => Err((-32602, format!("invalid address: {e}"))),
            }
        }
        "requestAirdrop" => {
            let addr_str = params.and_then(|p| p.first()).and_then(Value::as_str).unwrap_or("");
            let lamports = params.and_then(|p| p.get(1)).and_then(Value::as_u64).unwrap_or(0);
            match addr_str.parse::<Address>() {
                Ok(addr) => {
                    let mut acc = st.svm.get_account(&addr).unwrap_or(Account {
                        lamports: 0,
                        data: vec![],
                        owner: Address::default(),
                        executable: false,
                        rent_epoch: 0,
                    });
                    acc.lamports = acc.lamports.saturating_add(lamports);
                    st.svm.set_account(addr, acc).unwrap();
                    st.slot += 1;
                    let mut sig_bytes = [0u8; 64];
                    sig_bytes[0..8].copy_from_slice(&st.slot.to_le_bytes());
                    sig_bytes[8..40].copy_from_slice(addr.as_ref());
                    let sig = bs58::encode(sig_bytes).into_string();
                    let slot = st.slot;
                    st.records.insert(
                        sig.clone(),
                        TxRecord {
                            slot,
                            err: None,
                            fee: 0,
                            cu: 0,
                            logs: vec![],
                            return_data: None,
                        },
                    );
                    Ok(json!(sig))
                }
                Err(e) => Err((-32602, format!("invalid address: {e}"))),
            }
        }
        "simulateTransaction" => {
            let b64 = params.and_then(|p| p.first()).and_then(Value::as_str).unwrap_or("");
            match decode_tx(b64) {
                Ok(tx) => match st.svm.simulate_transaction(tx) {
                    Ok(sim) => {
                        let rd = if sim.meta.return_data.data.is_empty() {
                            Value::Null
                        } else {
                            json!({
                                "programId": sim.meta.return_data.program_id.to_string(),
                                "data": [base64::engine::general_purpose::STANDARD.encode(&sim.meta.return_data.data), "base64"]
                            })
                        };
                        Ok(json!({
                            "context": { "slot": st.slot },
                            "value": {
                                "err": Value::Null,
                                "logs": sim.meta.logs,
                                "unitsConsumed": sim.meta.compute_units_consumed,
                                "returnData": rd
                            }
                        }))
                    }
                    Err(f) => Ok(json!({
                        "context": { "slot": st.slot },
                        "value": {
                            "err": tx_err_json(&f.err),
                            "logs": f.meta.logs,
                            "unitsConsumed": f.meta.compute_units_consumed,
                            "returnData": Value::Null
                        }
                    })),
                },
                Err(e) => Err((-32602, e)),
            }
        }
        "sendTransaction" => {
            let b64 = params.and_then(|p| p.first()).and_then(Value::as_str).unwrap_or("");
            match decode_tx(b64) {
                Ok(tx) => {
                    let sig = tx.signatures[0].to_string();
                    let fee = 5_000 * tx.signatures.len() as u64;
                    st.slot += 1;
                    match st.svm.send_transaction(tx) {
                        Ok(meta) => {
                            let rd = if meta.return_data.data.is_empty() {
                                None
                            } else {
                                Some((
                                    meta.return_data.program_id.to_string(),
                                    base64::engine::general_purpose::STANDARD.encode(&meta.return_data.data),
                                ))
                            };
                            let slot = st.slot;
                            st.records.insert(
                                sig.clone(),
                                TxRecord {
                                    slot,
                                    err: None,
                                    fee,
                                    cu: meta.compute_units_consumed,
                                    logs: meta.logs,
                                    return_data: rd,
                                },
                            );
                            Ok(json!(sig))
                        }
                        Err(f) => {
                            let ej = tx_err_json(&f.err);
                            let slot = st.slot;
                            st.records.insert(
                                sig.clone(),
                                TxRecord {
                                    slot,
                                    err: Some(ej.clone()),
                                    fee,
                                    cu: f.meta.compute_units_consumed,
                                    logs: f.meta.logs,
                                    return_data: None,
                                },
                            );
                            Ok(json!(sig))
                        }
                    }
                }
                Err(e) => Err((-32602, e)),
            }
        }
        "getSignatureStatuses" => {
            let sigs = params.and_then(|p| p.first()).and_then(Value::as_array);
            let vals: Vec<Value> = sigs
                .map(|arr| {
                    arr.iter()
                        .map(|s| match s.as_str().and_then(|k| st.records.get(k)) {
                            Some(rec) => json!({
                                "slot": rec.slot,
                                "confirmations": 1,
                                "err": rec.err,
                                "confirmationStatus": "confirmed"
                            }),
                            None => Value::Null,
                        })
                        .collect()
                })
                .unwrap_or_default();
            Ok(json!({ "context": { "slot": st.slot }, "value": vals }))
        }
        "getTransaction" => {
            let sig = params.and_then(|p| p.first()).and_then(Value::as_str).unwrap_or("");
            match st.records.get(sig) {
                Some(rec) => {
                    let rd = match &rec.return_data {
                        Some((pid, b64)) => json!({ "programId": pid, "data": [b64, "base64"] }),
                        None => Value::Null,
                    };
                    Ok(json!({
                        "slot": rec.slot,
                        "meta": {
                            "err": rec.err,
                            "fee": rec.fee,
                            "computeUnitsConsumed": rec.cu,
                            "logMessages": rec.logs,
                            "returnData": rd
                        }
                    }))
                }
                None => Ok(Value::Null),
            }
        }
        other => Err((-32601, format!("Method not found: {other}"))),
    };

    match res {
        Ok(result) => json!({ "jsonrpc": "2.0", "id": id, "result": result }),
        Err((code, message)) => json!({ "jsonrpc": "2.0", "id": id, "error": { "code": code, "message": message } }),
    }
}

fn handle_conn(mut stream: std::net::TcpStream, state: Arc<Mutex<State>>) {
    let mut reader = BufReader::new(stream.try_clone().unwrap());
    let mut req_line = String::new();
    if reader.read_line(&mut req_line).unwrap_or(0) == 0 {
        return;
    }
    let is_options = req_line.starts_with("OPTIONS ");
    let mut content_len = 0usize;
    loop {
        let mut line = String::new();
        if reader.read_line(&mut line).unwrap_or(0) == 0 || line == "\r\n" || line == "\n" {
            break;
        }
        if let Some((k, v)) = line.split_once(':') {
            if k.eq_ignore_ascii_case("content-length") {
                content_len = v.trim().parse().unwrap_or(0);
            }
        }
    }
    if is_options {
        let resp = "HTTP/1.1 204 No Content\r\nAccess-Control-Allow-Origin: *\r\nAccess-Control-Allow-Methods: POST, OPTIONS\r\nAccess-Control-Allow-Headers: Content-Type, solana-client\r\nContent-Length: 0\r\nConnection: close\r\n\r\n";
        let _ = stream.write_all(resp.as_bytes());
        return;
    }
    let mut body = vec![0u8; content_len];
    if content_len > 0 && reader.read_exact(&mut body).is_err() {
        return;
    }
    let parsed: Value = serde_json::from_slice(&body).unwrap_or(Value::Null);
    let reply = if let Some(batch) = parsed.as_array() {
        Value::Array(batch.iter().map(|r| handle_rpc(&state, r)).collect())
    } else {
        handle_rpc(&state, &parsed)
    };
    let out = serde_json::to_vec(&reply).unwrap();
    let header = format!(
        "HTTP/1.1 200 OK\r\nContent-Type: application/json\r\nAccess-Control-Allow-Origin: *\r\nContent-Length: {}\r\nConnection: close\r\n\r\n",
        out.len()
    );
    let _ = stream.write_all(header.as_bytes());
    let _ = stream.write_all(&out);
}

fn main() {
    let bind = std::env::args().nth(1).unwrap_or_else(|| "127.0.0.1:18999".to_string());
    let elf_dir = std::env::var("STARK_ELF_DIR").expect("set STARK_ELF_DIR");
    let read_elf = |n: &str| std::fs::read(Path::new(&elf_dir).join(n)).unwrap_or_else(|e| panic!("{n}: {e}"));

    let p = Programs::devnet();
    let mut budget = ComputeBudget::new_with_defaults(false);
    budget.compute_unit_limit = 1_400_000;
    budget.heap_size = 256 * 1024;
    let mut svm = LiteSVM::new()
        .with_sigverify(true)
        .with_blockhash_check(false)
        .with_sysvars()
        .with_builtins()
        .with_default_programs()
        .with_compute_budget(budget);
    svm.add_program(p.verifier, &read_elf("solmath_stark_verifier.so")).unwrap();
    svm.add_program(p.caller, &read_elf("solmath_stark_example_caller.so")).unwrap();
    svm.add_program(p.upload, &read_elf("aspis_upload.so")).unwrap();

    let state = Arc::new(Mutex::new(State { svm, slot: 1000, records: HashMap::new() }));
    let listener = TcpListener::bind(&bind).unwrap_or_else(|e| panic!("bind {bind}: {e}"));
    eprintln!("LITESVM_RPC_READY http://{bind}");
    for conn in listener.incoming().flatten() {
        let st = state.clone();
        std::thread::spawn(move || handle_conn(conn, st));
    }
}
