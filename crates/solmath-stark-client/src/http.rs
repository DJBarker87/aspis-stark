//! [`Rpc`] over Solana JSON-RPC (HTTPS), blocking, with retries on rate limits and
//! transient errors. The endpoint URL is held privately and never appears in an
//! error message, a log line or a `Debug` output.

use crate::rpc::*;
use base64::{engine::general_purpose::STANDARD as B64, Engine};
use serde_json::{json, Value};
use solana_address::Address;
use solana_hash::Hash;
use solana_signature::Signature;
use std::str::FromStr;
use std::time::Duration;

/// JSON-RPC client. `Debug` prints no URL.
pub struct HttpRpc {
    url: String,
    agent: ureq::Agent,
    /// Attempts per call on HTTP 429, 5xx, timeouts and transport errors.
    pub max_attempts: u32,
}

impl core::fmt::Debug for HttpRpc {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.write_str("HttpRpc { url: <hidden> }")
    }
}

fn transport(e: ureq::Error) -> (bool, String) {
    use ureq::Error::*;
    match e {
        StatusCode(429) => (true, "the endpoint is rate limiting (HTTP 429)".into()),
        StatusCode(c) if c >= 500 => (true, format!("the endpoint returned HTTP {c}")),
        StatusCode(c) => (false, format!("the endpoint returned HTTP {c}")),
        Timeout(_) => (true, "the request timed out".into()),
        Io(_) | ConnectionFailed => (true, "the connection to the endpoint failed".into()),
        HostNotFound => (false, "the endpoint's host name could not be resolved".into()),
        BadUri(_) => (false, "the RPC URL is not a valid URL".into()),
        BodyExceedsLimit(_) => (false, "the response is larger than the client accepts".into()),
        _ => (true, "HTTP transport error".into()),
    }
}

impl HttpRpc {
    /// A client for `url` (for example read from an environment variable).
    pub fn new(url: impl Into<String>) -> HttpRpc {
        let agent: ureq::Agent = ureq::Agent::config_builder().timeout_global(Some(Duration::from_secs(60))).http_status_as_error(true).build().into();
        HttpRpc { url: url.into(), agent, max_attempts: 6 }
    }

    /// One JSON-RPC call; returns `result`.
    pub fn call(&self, method: &str, params: Value) -> Result<Value, RpcError> {
        let body = json!({"jsonrpc": "2.0", "id": 1, "method": method, "params": params}).to_string();
        let mut last = String::new();
        for attempt in 0..self.max_attempts.max(1) {
            if attempt > 0 {
                std::thread::sleep(Duration::from_millis(250u64 << attempt.min(5)));
            }
            let resp = self.agent.post(&self.url).content_type("application/json").send(body.as_bytes());
            let text = match resp {
                Ok(mut r) => match r.body_mut().with_config().limit(64 << 20).read_to_string() {
                    Ok(t) => t,
                    Err(e) => {
                        let (retry, m) = transport(e);
                        last = m;
                        if retry {
                            continue;
                        }
                        break;
                    }
                },
                Err(e) => {
                    let (retry, m) = transport(e);
                    last = m;
                    if retry {
                        continue;
                    }
                    break;
                }
            };
            let v: Value = serde_json::from_str(&text).map_err(|_| RpcError(format!("{method}: the endpoint returned malformed JSON")))?;
            if let Some(err) = v.get("error").filter(|e| !e.is_null()) {
                let code = err["code"].as_i64().unwrap_or(0);
                // -32005 node behind, -32004 block not available, -32007/-32009 slot
                // skipped or missing in storage, -32014 status not available, -32019
                // history not available yet, 429 rate limiting through JSON.
                if matches!(code, -32005 | -32004 | -32014 | -32019 | 429) {
                    last = format!("{method}: {}", err["message"].as_str().unwrap_or("transient error"));
                    continue;
                }
                return Err(RpcError(format!("{method}: {}", err["message"].as_str().unwrap_or("error"))));
            }
            return Ok(v["result"].clone());
        }
        Err(RpcError(format!("{method}: {last}")))
    }
}

fn b58(a: &Address) -> String {
    bs58::encode(a.as_ref()).into_string()
}

fn parse_address(v: &Value) -> Option<Address> {
    Address::from_str(v.as_str()?).ok()
}

/// Parses a JSON transaction error (`{"InstructionError":[i,{"Custom":c}]}` and the like).
pub(crate) fn parse_tx_error(v: &Value) -> Option<TxError> {
    if v.is_null() {
        return None;
    }
    let mut e = TxError { instruction: None, custom: None, description: v.to_string() };
    if let Some(ie) = v.get("InstructionError").and_then(Value::as_array) {
        e.instruction = ie.first().and_then(Value::as_u64).map(|i| i as u8);
        if let Some(inner) = ie.get(1) {
            e.custom = inner.get("Custom").and_then(Value::as_u64).map(|c| c as u32);
            e.description = inner.to_string();
        }
    }
    Some(e)
}

fn parse_return_data(v: &Value) -> Option<(Address, Vec<u8>)> {
    if v.is_null() {
        return None;
    }
    let who = parse_address(&v["programId"])?;
    let data = B64.decode(v["data"][0].as_str()?).ok()?;
    Some((who, data))
}

fn logs(v: &Value) -> Vec<String> {
    v.as_array().map(|a| a.iter().filter_map(|l| l.as_str().map(String::from)).collect()).unwrap_or_default()
}

impl Rpc for HttpRpc {
    fn get_account(&self, address: &Address) -> Result<Option<Account>, RpcError> {
        let r = self.call("getAccountInfo", json!([b58(address), {"encoding": "base64", "commitment": "confirmed"}]))?;
        let v = &r["value"];
        if v.is_null() {
            return Ok(None);
        }
        let data = B64.decode(v["data"][0].as_str().unwrap_or("")).map_err(|_| RpcError("getAccountInfo: bad base64".into()))?;
        Ok(Some(Account {
            lamports: v["lamports"].as_u64().unwrap_or(0),
            owner: parse_address(&v["owner"]).ok_or_else(|| RpcError("getAccountInfo: bad owner".into()))?,
            data,
            executable: v["executable"].as_bool().unwrap_or(false),
        }))
    }

    fn get_latest_blockhash(&self) -> Result<Blockhash, RpcError> {
        let r = self.call("getLatestBlockhash", json!([{"commitment": "confirmed"}]))?;
        let hash = Hash::from_str(r["value"]["blockhash"].as_str().unwrap_or("")).map_err(|_| RpcError("getLatestBlockhash: bad hash".into()))?;
        Ok(Blockhash { hash, last_valid_block_height: r["value"]["lastValidBlockHeight"].as_u64().unwrap_or(0) })
    }

    fn get_block_height(&self) -> Result<u64, RpcError> {
        self.call("getBlockHeight", json!([{"commitment": "confirmed"}]))?.as_u64().ok_or_else(|| RpcError("getBlockHeight: bad result".into()))
    }

    fn send_transaction(&self, wire: &[u8]) -> Result<(), RpcError> {
        self.call("sendTransaction", json!([B64.encode(wire), {"encoding": "base64", "skipPreflight": true, "maxRetries": 0}]))?;
        Ok(())
    }

    fn simulate_transaction(&self, wire: &[u8]) -> Result<Simulation, RpcError> {
        let r = self.call(
            "simulateTransaction",
            json!([B64.encode(wire), {"encoding": "base64", "sigVerify": false, "replaceRecentBlockhash": false, "commitment": "confirmed"}]),
        )?;
        let v = &r["value"];
        Ok(Simulation {
            err: parse_tx_error(&v["err"]),
            logs: logs(&v["logs"]),
            units_consumed: v["unitsConsumed"].as_u64(),
            return_data: parse_return_data(&v["returnData"]),
        })
    }

    fn get_signature_statuses(&self, signatures: &[Signature]) -> Result<Vec<Option<SignatureStatus>>, RpcError> {
        let mut out = Vec::with_capacity(signatures.len());
        for part in signatures.chunks(256) {
            let s: Vec<String> = part.iter().map(|s| s.to_string()).collect();
            let r = self.call("getSignatureStatuses", json!([s]))?;
            let vals = r["value"].as_array().cloned().unwrap_or_default();
            for i in 0..part.len() {
                let v = vals.get(i).cloned().unwrap_or(Value::Null);
                let confirmed = matches!(v["confirmationStatus"].as_str(), Some("confirmed") | Some("finalized"));
                out.push(if v.is_null() || !confirmed { None } else { Some(SignatureStatus { slot: v["slot"].as_u64().unwrap_or(0), err: parse_tx_error(&v["err"]) }) });
            }
        }
        Ok(out)
    }

    fn get_transaction(&self, signature: &Signature) -> Result<Option<TxDetails>, RpcError> {
        let r = self.call("getTransaction", json!([signature.to_string(), {"encoding": "base64", "commitment": "confirmed", "maxSupportedTransactionVersion": 1}]))?;
        if r.is_null() {
            return Ok(None);
        }
        let m = &r["meta"];
        Ok(Some(TxDetails {
            slot: r["slot"].as_u64().unwrap_or(0),
            fee: m["fee"].as_u64().unwrap_or(0),
            compute_units: m["computeUnitsConsumed"].as_u64(),
            err: parse_tx_error(&m["err"]),
            logs: logs(&m["logMessages"]),
            return_data: parse_return_data(&m["returnData"]),
        }))
    }

    fn get_minimum_balance_for_rent_exemption(&self, len: usize) -> Result<u64, RpcError> {
        self.call("getMinimumBalanceForRentExemption", json!([len]))?.as_u64().ok_or_else(|| RpcError("getMinimumBalanceForRentExemption: bad result".into()))
    }

    fn get_balance(&self, address: &Address) -> Result<u64, RpcError> {
        self.call("getBalance", json!([b58(address), {"commitment": "confirmed"}]))?["value"].as_u64().ok_or_else(|| RpcError("getBalance: bad result".into()))
    }

    fn get_recent_prioritization_fees(&self, writable: &[Address]) -> Result<Vec<u64>, RpcError> {
        let a: Vec<String> = writable.iter().take(128).map(b58).collect();
        let r = self.call("getRecentPrioritizationFees", json!([a]))?;
        Ok(r.as_array().map(|v| v.iter().filter_map(|x| x["prioritizationFee"].as_u64()).collect()).unwrap_or_default())
    }
}
