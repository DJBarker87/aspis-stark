//! Command-line client for the solmath-stark verifier on Solana.
//!
//! Subcommands: `register`, `upload`, `verify`, `close`, `cost`, `status`.
//!
//! Reads the RPC URL from `--rpc-url`, `--rpc-url-file`, `SOLMATH_STARK_RPC_URL`,
//! `SOLMATH_STARK_RPC_URL_FILE`, or `SOLANA_RPC_URL`, and the payer keypair path from
//! `--keypair`, `SOLMATH_STARK_KEYPAIR`, or `SOLANA_KEYPAIR`. Never prints either.

use solmath_stark_client::{
    cost_estimate, ix, read_keypair_file, staging_seed, Address, AirStatus, Client, FeeSchedule, HttpRpc, Keypair, Options, PriorityFee, Programs, ProofAccount, Rpc,
};
use sha2::{Digest, Sha256};
use solana_signer::Signer;
use std::env;
use std::fs;
use std::process::ExitCode;
use std::str::FromStr;

fn usage() -> &'static str {
    "Usage: solmath-stark [OPTIONS] <SUBCOMMAND> [ARGS]\n\
\n\
Subcommands:\n\
  register <description-file>\n\
  upload   <proof-file>\n\
  verify   (--air-id <hex> | --description <file>) (--proof <file> | --proof-account <pubkey>) --public <file>\n\
           (or: verify <air-id-hex> <proof-file> <public-file>)\n\
  close    (--proof <file> | --description <file> | --seed <seed>)\n\
           (or: close <proof-file>)\n\
  cost     <description-file> <proof-file-or-bytes>\n\
  status   [--air-id <hex> | --description <file>] [--proof <file>]\n\
\n\
Options (before or after the subcommand):\n\
  --rpc-url <url>             RPC endpoint (env: SOLMATH_STARK_RPC_URL, SOLANA_RPC_URL)\n\
  --rpc-url-file <path>       Read RPC endpoint from file (env: SOLMATH_STARK_RPC_URL_FILE)\n\
  --keypair <path>            Payer keypair JSON file (env: SOLMATH_STARK_KEYPAIR, SOLANA_KEYPAIR)\n\
  --verifier <pubkey>         Override verifier program id (default: devnet)\n\
  --caller <pubkey>           Override example caller program id (default: devnet)\n\
  --upload <pubkey>           Override staging program id (default: devnet)\n\
  --priority-fee <lamports>   Fixed priority fee per transaction in lamports (default: 0)\n\
  --concurrency <n>           Parallel chunk writes for upload (default: 8)\n\
  --no-simulate               Skip pre-send simulation\n\
  --no-check-proof            Skip on-chain proof hash check before verify\n\
  --json                      Print JSON output\n\
  -h, --help                  Show this help"
}

struct GlobalOpts {
    rpc_url: Option<String>,
    rpc_url_file: Option<String>,
    keypair: Option<String>,
    programs: Programs,
    priority_fee: u64,
    concurrency: usize,
    simulate: bool,
    check_proof: bool,
    json: bool,
}

impl Default for GlobalOpts {
    fn default() -> Self {
        Self {
            rpc_url: None,
            rpc_url_file: None,
            keypair: None,
            programs: Programs::devnet(),
            priority_fee: 0,
            concurrency: Options::default().concurrency,
            simulate: true,
            check_proof: true,
            json: false,
        }
    }
}

fn sha256(bytes: &[u8]) -> [u8; 32] {
    Sha256::digest(bytes).into()
}

fn to_hex(bytes: &[u8]) -> String {
    bytes.iter().map(|b| format!("{b:02x}")).collect()
}

fn parse_hex_32(s: &str) -> Result<[u8; 32], String> {
    let s = s.strip_prefix("0x").unwrap_or(s);
    if s.len() != 64 {
        return Err("expected a 64-character hexadecimal AIR id".into());
    }
    let mut out = [0u8; 32];
    for i in 0..32 {
        out[i] = u8::from_str_radix(&s[2 * i..2 * i + 2], 16).map_err(|_| "invalid hexadecimal digit in AIR id".to_string())?;
    }
    Ok(out)
}

fn parse_address(label: &str, value: &str) -> Result<Address, String> {
    Address::from_str(value).map_err(|_| format!("invalid base58 address for {label}"))
}

fn read_bytes(label: &str, path: &str) -> Result<Vec<u8>, String> {
    fs::read(path).map_err(|e| format!("could not read {label} file: {e}"))
}

fn resolve_rpc_url(opts: &GlobalOpts) -> Result<Option<String>, String> {
    if let Some(u) = &opts.rpc_url {
        let u = u.trim();
        if !u.is_empty() {
            return Ok(Some(u.to_string()));
        }
    }
    if let Some(path) = &opts.rpc_url_file {
        let u = fs::read_to_string(path).map_err(|_| "could not read the RPC URL file".to_string())?;
        let u = u.trim();
        if !u.is_empty() {
            return Ok(Some(u.to_string()));
        }
    }
    for var in ["SOLMATH_STARK_RPC_URL", "SOLANA_RPC_URL"] {
        if let Ok(u) = env::var(var) {
            let u = u.trim().to_string();
            if !u.is_empty() {
                return Ok(Some(u));
            }
        }
    }
    if let Ok(path) = env::var("SOLMATH_STARK_RPC_URL_FILE") {
        let path = path.trim();
        if !path.is_empty() {
            let u = fs::read_to_string(path).map_err(|_| "could not read the RPC URL file".to_string())?;
            let u = u.trim();
            if !u.is_empty() {
                return Ok(Some(u.to_string()));
            }
        }
    }
    Ok(None)
}

fn require_rpc(opts: &GlobalOpts) -> Result<HttpRpc, String> {
    let url = resolve_rpc_url(opts)?.ok_or_else(|| "no RPC URL provided (set --rpc-url, --rpc-url-file, SOLMATH_STARK_RPC_URL, or SOLANA_RPC_URL)".to_string())?;
    Ok(HttpRpc::new(url))
}

fn resolve_keypair(opts: &GlobalOpts) -> Result<Option<Keypair>, String> {
    let path = if let Some(p) = &opts.keypair {
        Some(p.clone())
    } else if let Ok(p) = env::var("SOLMATH_STARK_KEYPAIR") {
        (!p.trim().is_empty()).then_some(p)
    } else if let Ok(p) = env::var("SOLANA_KEYPAIR") {
        (!p.trim().is_empty()).then_some(p)
    } else {
        None
    };
    match path {
        Some(p) => read_keypair_file(p).map(Some).map_err(|e| e.to_string()),
        None => Ok(None),
    }
}

fn require_keypair(opts: &GlobalOpts) -> Result<Keypair, String> {
    resolve_keypair(opts)?.ok_or_else(|| "no keypair provided (set --keypair, SOLMATH_STARK_KEYPAIR, or SOLANA_KEYPAIR)".to_string())
}

fn make_client<'a>(rpc: &'a HttpRpc, payer: &'a Keypair, opts: &GlobalOpts) -> Client<'a, HttpRpc> {
    let mut c = Client::new(rpc, payer);
    c.programs = opts.programs;
    c.options.priority_fee = if opts.priority_fee > 0 { PriorityFee::Lamports(opts.priority_fee) } else { PriorityFee::None };
    c.options.concurrency = opts.concurrency.max(1);
    c.options.simulate = opts.simulate;
    c.options.check_proof_account = opts.check_proof;
    c
}

fn parse_global_and_rest(args: Vec<String>) -> Result<(GlobalOpts, Option<String>, Vec<String>), String> {
    let mut opts = GlobalOpts::default();
    let mut subcmd: Option<String> = None;
    let mut rest: Vec<String> = Vec::new();
    let mut i = 0;
    while i < args.len() {
        let a = args[i].as_str();
        let next = |idx: &mut usize, flag: &str| -> Result<String, String> {
            *idx += 1;
            args.get(*idx).cloned().ok_or_else(|| format!("missing value for {flag}"))
        };
        match a {
            "-h" | "--help" => {
                println!("{}", usage());
                std::process::exit(0);
            }
            "--rpc-url" => opts.rpc_url = Some(next(&mut i, "--rpc-url")?),
            "--rpc-url-file" => opts.rpc_url_file = Some(next(&mut i, "--rpc-url-file")?),
            "--keypair" => opts.keypair = Some(next(&mut i, "--keypair")?),
            "--verifier" => opts.programs.verifier = parse_address("--verifier", &next(&mut i, "--verifier")?)?,
            "--caller" => opts.programs.caller = parse_address("--caller", &next(&mut i, "--caller")?)?,
            "--upload" => opts.programs.upload = parse_address("--upload", &next(&mut i, "--upload")?)?,
            "--priority-fee" => {
                let v = next(&mut i, "--priority-fee")?;
                opts.priority_fee = v.parse().map_err(|_| "invalid integer for --priority-fee".to_string())?;
            }
            "--concurrency" => {
                let v = next(&mut i, "--concurrency")?;
                opts.concurrency = v.parse().map_err(|_| "invalid integer for --concurrency".to_string())?;
            }
            "--no-simulate" => opts.simulate = false,
            "--no-check-proof" => opts.check_proof = false,
            "--json" => opts.json = true,
            _ => {
                if subcmd.is_none() && !a.starts_with('-') {
                    subcmd = Some(args[i].clone());
                } else {
                    rest.push(args[i].clone());
                }
            }
        }
        i += 1;
    }
    Ok((opts, subcmd, rest))
}

fn cmd_register(opts: &GlobalOpts, args: &[String]) -> Result<(), String> {
    let path = match args {
        [p] => p,
        _ => return Err("usage: solmath-stark register <description-file>".into()),
    };
    let desc = read_bytes("description", path)?;
    let rpc = require_rpc(opts)?;
    let payer = require_keypair(opts)?;
    let client = make_client(&rpc, &payer, opts);
    let air = client.register_air(&desc).map_err(|e| e.to_string())?;
    if opts.json {
        let sigs: Vec<String> = air.transactions.iter().map(|t| t.signature.to_string()).collect();
        let fees: u64 = air.transactions.iter().map(|t| t.base_fee + t.priority_fee).sum();
        println!(
            "{}",
            serde_json::json!({
                "air_id": to_hex(&air.id),
                "air_account": air.address.to_string(),
                "verify_ceiling": air.verify_ceiling,
                "transactions": air.transactions.len(),
                "signatures": sigs,
                "fees_lamports": fees,
            })
        );
    } else {
        println!("air_id: {}", to_hex(&air.id));
        println!("air_account: {}", air.address);
        println!("verify_ceiling: {}", air.verify_ceiling);
        println!("transactions: {}", air.transactions.len());
        for t in &air.transactions {
            println!("  sig: {} (slot {}, {} B)", t.signature, t.slot, t.bytes);
        }
    }
    Ok(())
}

fn cmd_upload(opts: &GlobalOpts, args: &[String]) -> Result<(), String> {
    let path = match args {
        [p] => p,
        _ => return Err("usage: solmath-stark upload <proof-file>".into()),
    };
    let proof = read_bytes("proof", path)?;
    let rpc = require_rpc(opts)?;
    let payer = require_keypair(opts)?;
    let client = make_client(&rpc, &payer, opts);
    let staged = client.upload_proof(&proof).map_err(|e| e.to_string())?;
    if opts.json {
        let sigs: Vec<String> = staged.transactions.iter().map(|t| t.signature.to_string()).collect();
        let max_tx_bytes = staged.transactions.iter().map(|t| t.bytes).max().unwrap_or(0);
        let fees: u64 = staged.transactions.iter().map(|t| t.base_fee + t.priority_fee).sum();
        println!(
            "{}",
            serde_json::json!({
                "proof_account": staged.address.to_string(),
                "seed": staged.seed,
                "len": staged.len,
                "sha256": to_hex(&staged.sha256),
                "chunks": staged.chunks,
                "chunks_written": staged.chunks_written,
                "transactions": staged.transactions.len(),
                "max_tx_bytes": max_tx_bytes,
                "fees_lamports": fees,
                "signatures": sigs,
            })
        );
    } else {
        println!("proof_account: {}", staged.address);
        println!("seed: {}", staged.seed);
        println!("len: {}", staged.len);
        println!("sha256: {}", to_hex(&staged.sha256));
        println!("chunks: {} (written: {})", staged.chunks, staged.chunks_written);
        println!("transactions: {}", staged.transactions.len());
    }
    Ok(())
}

fn cmd_verify(opts: &GlobalOpts, args: &[String]) -> Result<(), String> {
    let mut air_id_hex: Option<String> = None;
    let mut desc_path: Option<String> = None;
    let mut proof_path: Option<String> = None;
    let mut proof_acct: Option<String> = None;
    let mut public_path: Option<String> = None;
    let mut positional: Vec<String> = Vec::new();
    let mut i = 0;
    while i < args.len() {
        let next = |idx: &mut usize, flag: &str| -> Result<String, String> {
            *idx += 1;
            args.get(*idx).cloned().ok_or_else(|| format!("missing value for {flag}"))
        };
        match args[i].as_str() {
            "--air-id" => air_id_hex = Some(next(&mut i, "--air-id")?),
            "--description" => desc_path = Some(next(&mut i, "--description")?),
            "--proof" => proof_path = Some(next(&mut i, "--proof")?),
            "--proof-account" => proof_acct = Some(next(&mut i, "--proof-account")?),
            "--public" => public_path = Some(next(&mut i, "--public")?),
            _ => positional.push(args[i].clone()),
        }
        i += 1;
    }
    if positional.len() == 3 && air_id_hex.is_none() && desc_path.is_none() && proof_path.is_none() && proof_acct.is_none() && public_path.is_none() {
        air_id_hex = Some(positional[0].clone());
        proof_path = Some(positional[1].clone());
        public_path = Some(positional[2].clone());
    } else if !positional.is_empty() {
        return Err("unexpected positional arguments to verify".into());
    }

    let air_id = match (air_id_hex, desc_path) {
        (Some(h), None) => parse_hex_32(&h)?,
        (None, Some(p)) => sha256(&read_bytes("description", &p)?),
        _ => return Err("verify requires exactly one of --air-id <hex> or --description <file>".into()),
    };
    let public = read_bytes("public input", public_path.as_deref().ok_or("verify requires --public <file>")?)?;
    let rpc = require_rpc(opts)?;
    let payer = require_keypair(opts)?;
    let mut client = make_client(&rpc, &payer, opts);

    let proof_handle = match (proof_path, proof_acct) {
        (Some(p), None) => {
            let bytes = read_bytes("proof", &p)?;
            let seed = staging_seed('p', &bytes);
            let address = ix::with_seed(&payer.pubkey(), &seed, &client.programs.upload);
            ProofAccount { address, seed, len: bytes.len(), sha256: sha256(&bytes), transactions: vec![], chunks: bytes.len().div_ceil(solmath_stark_client::CHUNK_BYTES), chunks_written: 0 }
        }
        (None, Some(a)) => {
            let address = parse_address("--proof-account", &a)?;
            let acc = rpc.get_account(&address).map_err(|e| e.to_string())?.ok_or_else(|| format!("proof account {address} does not exist"))?;
            client.options.check_proof_account = false;
            ProofAccount { address, seed: String::new(), len: acc.data.len(), sha256: sha256(&acc.data), transactions: vec![], chunks: 0, chunks_written: 0 }
        }
        _ => return Err("verify requires exactly one of --proof <file> or --proof-account <pubkey>".into()),
    };

    let verdict = client.verify(&air_id, &proof_handle, &public).map_err(|e| e.to_string())?;
    if opts.json {
        let setup_sigs: Vec<String> = verdict.setup.iter().map(|t| t.signature.to_string()).collect();
        println!(
            "{}",
            serde_json::json!({
                "signature": verdict.signature.to_string(),
                "slot": verdict.slot,
                "air_id": to_hex(&verdict.air_id),
                "public_hash": to_hex(&verdict.public_hash),
                "compute_units": verdict.compute_units,
                "compute_unit_limit": verdict.compute_unit_limit,
                "fee_lamports": verdict.fee,
                "tx_bytes": verdict.tx_bytes,
                "setup_transactions": verdict.setup.len(),
                "setup_signatures": setup_sigs,
            })
        );
    } else {
        println!("verdict: accepted");
        println!("signature: {}", verdict.signature);
        println!("slot: {}", verdict.slot);
        println!("air_id: {}", to_hex(&verdict.air_id));
        println!("public_hash: {}", to_hex(&verdict.public_hash));
        println!("compute_units: {:?} (limit {})", verdict.compute_units, verdict.compute_unit_limit);
        println!("fee_lamports: {}", verdict.fee);
        println!("tx_bytes: {}", verdict.tx_bytes);
        println!("setup_transactions: {}", verdict.setup.len());
    }
    Ok(())
}

fn cmd_close(opts: &GlobalOpts, args: &[String]) -> Result<(), String> {
    let mut proof_path: Option<String> = None;
    let mut desc_path: Option<String> = None;
    let mut seed_opt: Option<String> = None;
    let mut positional: Vec<String> = Vec::new();
    let mut i = 0;
    while i < args.len() {
        let next = |idx: &mut usize, flag: &str| -> Result<String, String> {
            *idx += 1;
            args.get(*idx).cloned().ok_or_else(|| format!("missing value for {flag}"))
        };
        match args[i].as_str() {
            "--proof" => proof_path = Some(next(&mut i, "--proof")?),
            "--description" => desc_path = Some(next(&mut i, "--description")?),
            "--seed" => seed_opt = Some(next(&mut i, "--seed")?),
            _ => positional.push(args[i].clone()),
        }
        i += 1;
    }
    if positional.len() == 1 && proof_path.is_none() && desc_path.is_none() && seed_opt.is_none() {
        proof_path = Some(positional[0].clone());
    } else if !positional.is_empty() {
        return Err("unexpected positional arguments to close".into());
    }
    let seed = match (proof_path, desc_path, seed_opt) {
        (Some(p), None, None) => staging_seed('p', &read_bytes("proof", &p)?),
        (None, Some(d), None) => staging_seed('d', &read_bytes("description", &d)?),
        (None, None, Some(s)) => s,
        _ => return Err("close requires one of <proof-file>, --proof <file>, --description <file>, or --seed <seed>".into()),
    };
    let rpc = require_rpc(opts)?;
    let payer = require_keypair(opts)?;
    let client = make_client(&rpc, &payer, opts);
    let addr = ix::with_seed(&payer.pubkey(), &seed, &client.programs.upload);
    let (refunded, sent) = client.close_staged(&addr, &seed).map_err(|e| e.to_string())?;
    if opts.json {
        println!(
            "{}",
            serde_json::json!({
                "closed_account": addr.to_string(),
                "seed": seed,
                "refunded_lamports": refunded,
                "signature": sent.signature.to_string(),
                "slot": sent.slot,
                "fee_lamports": sent.base_fee + sent.priority_fee,
            })
        );
    } else {
        println!("closed_account: {addr}");
        println!("seed: {seed}");
        println!("refunded_lamports: {refunded}");
        println!("signature: {}", sent.signature);
    }
    Ok(())
}

fn cmd_cost(opts: &GlobalOpts, args: &[String]) -> Result<(), String> {
    let (desc_path, proof_arg) = match args {
        [d, p] => (d.as_str(), p.as_str()),
        _ => return Err("usage: solmath-stark cost <description-file> <proof-file-or-bytes>".into()),
    };
    let desc = read_bytes("description", desc_path)?;
    let proof_len: usize = match proof_arg.parse::<usize>() {
        Ok(n) => n,
        Err(_) => fs::metadata(proof_arg).map_err(|e| format!("could not stat proof file: {e}"))?.len() as usize,
    };
    let (fees, source) = match resolve_rpc_url(opts)? {
        Some(url) => {
            let rpc = HttpRpc::new(url);
            (FeeSchedule::fetch(&rpc, opts.priority_fee).map_err(|e| e.to_string())?, "cluster")
        }
        None => (FeeSchedule::solana_default(opts.priority_fee), "offline-default"),
    };
    let est = cost_estimate(&desc, proof_len, &fees).map_err(|e| e.to_string())?;
    if opts.json {
        println!(
            "{}",
            serde_json::json!({
                "rent_source": source,
                "rent_base_lamports": fees.rent_base,
                "rent_per_byte_lamports": fees.rent_per_byte,
                "verify_ceiling": est.verify_ceiling,
                "register_transactions": est.register_transactions,
                "upload_transactions": est.upload_transactions,
                "verify_transactions": est.verify_transactions,
                "close_transactions": est.close_transactions,
                "total_transactions": est.total_transactions,
                "air_rent_lamports": est.air_rent,
                "record_rent_lamports": est.record_rent,
                "description_staging_rent_lamports": est.description_staging_rent,
                "proof_rent_lamports": est.proof_rent,
                "public_staging_rent_lamports": est.public_staging_rent,
                "rent_not_refundable_lamports": est.rent_not_refundable,
                "rent_refundable_lamports": est.rent_refundable,
                "fees_lamports": est.fees,
            })
        );
    } else {
        println!("rent_source: {source} (base {}, {} per byte)", fees.rent_base, fees.rent_per_byte);
        println!("verify_ceiling: {}", est.verify_ceiling);
        println!(
            "transactions: {} total (register {}, upload {}, verify {}, close {})",
            est.total_transactions, est.register_transactions, est.upload_transactions, est.verify_transactions, est.close_transactions
        );
        println!("rent_not_refundable: {} lamports (air {}, record {})", est.rent_not_refundable, est.air_rent, est.record_rent);
        println!(
            "rent_refundable: {} lamports (description {}, proof {}, public {})",
            est.rent_refundable, est.description_staging_rent, est.proof_rent, est.public_staging_rent
        );
        println!("fees: {} lamports", est.fees);
    }
    Ok(())
}

fn cmd_status(opts: &GlobalOpts, args: &[String]) -> Result<(), String> {
    let mut air_id_hex: Option<String> = None;
    let mut desc_path: Option<String> = None;
    let mut proof_path: Option<String> = None;
    let mut i = 0;
    while i < args.len() {
        let next = |idx: &mut usize, flag: &str| -> Result<String, String> {
            *idx += 1;
            args.get(*idx).cloned().ok_or_else(|| format!("missing value for {flag}"))
        };
        match args[i].as_str() {
            "--air-id" => air_id_hex = Some(next(&mut i, "--air-id")?),
            "--description" => desc_path = Some(next(&mut i, "--description")?),
            "--proof" => proof_path = Some(next(&mut i, "--proof")?),
            other => return Err(format!("unexpected argument to status: {other}")),
        }
        i += 1;
    }
    let rpc = require_rpc(opts)?;
    let payer = resolve_keypair(opts)?;
    let dummy = Keypair::new_from_array([0u8; 32]);
    let client = make_client(&rpc, payer.as_ref().unwrap_or(&dummy), opts);

    let mut report = serde_json::Map::new();
    let v_ok = rpc.get_account(&opts.programs.verifier).map_err(|e| e.to_string())?.map(|a| a.executable).unwrap_or(false);
    let c_ok = rpc.get_account(&opts.programs.caller).map_err(|e| e.to_string())?.map(|a| a.executable).unwrap_or(false);
    let u_ok = rpc.get_account(&opts.programs.upload).map_err(|e| e.to_string())?.map(|a| a.executable).unwrap_or(false);
    report.insert(
        "programs".into(),
        serde_json::json!({
            "verifier": {"address": opts.programs.verifier.to_string(), "executable": v_ok},
            "caller": {"address": opts.programs.caller.to_string(), "executable": c_ok},
            "upload": {"address": opts.programs.upload.to_string(), "executable": u_ok},
        }),
    );
    if !opts.json {
        println!("verifier: {} (executable={v_ok})", opts.programs.verifier);
        println!("caller:   {} (executable={c_ok})", opts.programs.caller);
        println!("upload:   {} (executable={u_ok})", opts.programs.upload);
    }

    if let Some(kp) = &payer {
        let bal = rpc.get_balance(&kp.pubkey()).map_err(|e| e.to_string())?;
        report.insert("payer".into(), serde_json::json!({"address": kp.pubkey().to_string(), "balance_lamports": bal}));
        if !opts.json {
            println!("payer:    {} ({bal} lamports)", kp.pubkey());
        }
    }

    let air_id = match (air_id_hex, desc_path) {
        (Some(h), None) => Some(parse_hex_32(&h)?),
        (None, Some(p)) => Some(sha256(&read_bytes("description", &p)?)),
        (None, None) => None,
        (Some(_), Some(_)) => return Err("specify at most one of --air-id or --description".into()),
    };
    if let Some(id) = air_id {
        let (addr, _) = ix::air_address(&opts.programs.verifier, &id);
        let st = client.air_status(&id).map_err(|e| e.to_string())?;
        let val = match st {
            AirStatus::NotRegistered => serde_json::json!({"air_id": to_hex(&id), "address": addr.to_string(), "state": "not_registered"}),
            AirStatus::Allocating => serde_json::json!({"air_id": to_hex(&id), "address": addr.to_string(), "state": "allocating"}),
            AirStatus::Registered { verify_ceiling, description_len } => {
                serde_json::json!({"air_id": to_hex(&id), "address": addr.to_string(), "state": "registered", "verify_ceiling": verify_ceiling, "description_len": description_len})
            }
        };
        report.insert("air".into(), val);
        if !opts.json {
            println!("air:      {} ({st:?})", addr);
        }
    }

    if let Some(p) = proof_path {
        if payer.is_none() {
            return Err("status --proof requires a keypair to derive the payer's staging address".into());
        }
        let bytes = read_bytes("proof", &p)?;
        let (addr, state) = client.staged_status('p', &bytes).map_err(|e| e.to_string())?;
        let label = match state {
            None => "missing",
            Some(false) => "partial_or_mismatch",
            Some(true) => "complete",
        };
        report.insert("proof".into(), serde_json::json!({"address": addr.to_string(), "state": label, "len": bytes.len()}));
        if !opts.json {
            println!("proof:    {addr} ({label}, {} bytes)", bytes.len());
        }
    }

    if opts.json {
        println!("{}", serde_json::Value::Object(report));
    }
    Ok(())
}

fn run() -> Result<(), String> {
    let args: Vec<String> = env::args().skip(1).collect();
    if args.is_empty() {
        println!("{}", usage());
        return Ok(());
    }
    let (opts, subcmd, rest) = parse_global_and_rest(args)?;
    match subcmd.as_deref() {
        Some("register") => cmd_register(&opts, &rest),
        Some("upload") => cmd_upload(&opts, &rest),
        Some("verify") => cmd_verify(&opts, &rest),
        Some("close") => cmd_close(&opts, &rest),
        Some("cost") => cmd_cost(&opts, &rest),
        Some("status") => cmd_status(&opts, &rest),
        Some(other) => Err(format!("unknown subcommand '{other}'\n\n{}", usage())),
        None => {
            println!("{}", usage());
            Ok(())
        }
    }
}

fn main() -> ExitCode {
    match run() {
        Ok(()) => ExitCode::SUCCESS,
        Err(e) => {
            eprintln!("error: {e}");
            ExitCode::FAILURE
        }
    }
}
