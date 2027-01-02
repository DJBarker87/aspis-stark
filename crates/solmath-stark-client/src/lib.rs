//! Client for the solmath-stark verifier on Solana.
//!
//! * [`register_air`] puts an AIR description on chain once (idempotent).
//! * [`upload_proof`] stages a proof in a raw buffer account, writing 960-byte chunks
//!   in parallel; it can be resumed after a failure.
//! * [`verify`] verifies a staged proof through the example caller program and checks
//!   the verifier's return data; [`verify_instruction`] gives the verifier's `VERIFY`
//!   instruction for a program's own transaction.
//! * [`close_proof`] closes the staging account and refunds its rent.
//! * [`cost_estimate`] gives transaction counts, rent and fees before anything is sent.
//!
//! Proving is separate (the `solmath-stark-prover` crate). Every call is blocking; the
//! chain is reached through the [`Rpc`] trait, implemented over JSON-RPC by
//! [`HttpRpc`] (feature `http`, on by default).

mod error;
#[cfg(feature = "http")]
mod http;
pub mod ix;
pub mod rpc;
pub mod tx;

pub use error::{Error, ProofRejection, VerifierError};
#[cfg(feature = "http")]
pub use http::HttpRpc;
pub use rpc::Rpc;
pub use solana_address::Address;
pub use solana_keypair::Keypair;
pub use solana_signature::Signature;
pub use tx::{Sent, TxConfig};

use solmath_stark_verifier::layout::{self as layout, read_header, AIR_HEADER, MAX_VERIFY_CEILING, STATE_ALLOCATING, STATE_REGISTERED};
use ix::PublicSource;
use sha2::{Digest, Sha256};
use solana_instruction::Instruction;
use solana_signer::Signer;
use std::time::Duration;
use tx::{Sender, MAX_COMPUTE_UNITS, PACKET_BYTES};

/// Bytes per staging `WRITE`: with a 12-byte seed and a priority fee the write
/// transaction is at most 1,219 bytes (a 1,000-byte chunk made a 1,247-byte
/// transaction in the program's matrix).
pub const CHUNK_BYTES: usize = 960;
/// Length of a staging seed: one kind letter and 11 hexadecimal digits of SHA-256 of
/// the staged bytes.
pub const SEED_LEN: usize = 12;
/// The verifier's heap frame (the transaction must request it).
pub const HEAP_BYTES: u32 = layout::HEAP_BYTES as u32;
/// Loaded-account-data limit of register and verify transactions.
pub const LOADED_DATA_LIMIT: u32 = 8 * 1024 * 1024;
/// Compute units requested for one staging write (measured below 2,000 in LiteSVM).
pub const WRITE_COMPUTE_UNITS: u32 = 5_000;
/// Compute units requested for account creation and close transactions.
pub const SMALL_COMPUTE_UNITS: u32 = 10_000;

/// Program ids of one deployment.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Programs {
    pub verifier: Address,
    pub caller: Address,
    pub upload: Address,
}

impl Programs {
    /// The Solana devnet deployment.
    pub const fn devnet() -> Programs {
        Programs {
            verifier: Address::new_from_array(solmath_stark_cpi::devnet::VERIFIER),
            caller: Address::new_from_array(solmath_stark_cpi::devnet::EXAMPLE_CALLER),
            upload: Address::new_from_array(solmath_stark_cpi::devnet::UPLOAD),
        }
    }
}

/// Priority fee of each transaction.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum PriorityFee {
    None,
    /// A fixed number of lamports per transaction.
    Lamports(u64),
    /// A price per requested compute unit, in micro-lamports.
    MicroLamportsPerCu(u64),
    /// The given percentile of the endpoint's recent per-unit fees for the written
    /// accounts, capped at `max_lamports` per transaction.
    Recent { percentile: u8, max_lamports: u64 },
}

/// Sending behaviour.
#[derive(Clone, Debug)]
pub struct Options {
    pub priority_fee: PriorityFee,
    /// Staging writes in flight at once.
    pub concurrency: usize,
    /// Signing attempts per transaction (a new attempt only after the previous
    /// blockhash expired).
    pub max_attempts: u32,
    pub poll_interval: Duration,
    pub resend_interval: Duration,
    /// Upper bound on waiting for one attempt.
    pub confirm_timeout: Duration,
    /// Simulate register and verify transactions first (a refusal then costs nothing).
    pub simulate: bool,
    /// Before verify, re-read the proof account and compare its SHA-256.
    pub check_proof_account: bool,
    /// Rounds of re-reading and re-sending differing chunks in an upload.
    pub upload_rounds: u32,
}

impl Default for Options {
    fn default() -> Options {
        Options {
            priority_fee: PriorityFee::None,
            concurrency: 8,
            max_attempts: 4,
            poll_interval: Duration::from_millis(400),
            resend_interval: Duration::from_secs(2),
            confirm_timeout: Duration::from_secs(90),
            simulate: true,
            check_proof_account: true,
            upload_rounds: 3,
        }
    }
}

/// A registered AIR.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct AirId {
    /// SHA-256 of the description.
    pub id: [u8; 32],
    /// The AIR account (program-derived address under the verifier).
    pub address: Address,
    /// Verify ceiling stored at registration, in compute units.
    pub verify_ceiling: u64,
    /// The transactions this call sent (empty if the AIR was already registered).
    pub transactions: Vec<Sent>,
}

/// A staged buffer (proof, description or public input).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ProofAccount {
    pub address: Address,
    pub seed: String,
    pub len: usize,
    pub sha256: [u8; 32],
    /// Transactions this call sent (account creation and writes).
    pub transactions: Vec<Sent>,
    /// Chunks of the buffer and chunks this call wrote.
    pub chunks: usize,
    pub chunks_written: usize,
}

/// An accepted verification.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Verdict {
    pub signature: Signature,
    pub slot: u64,
    pub air_id: [u8; 32],
    /// SHA-256 of the public input, as the verifier returned it.
    pub public_hash: [u8; 32],
    /// Compute units of the whole transaction (from the transaction metadata).
    pub compute_units: Option<u64>,
    /// Compute-unit limit requested.
    pub compute_unit_limit: u32,
    /// Fee of the verify transaction in lamports.
    pub fee: u64,
    pub tx_bytes: usize,
    /// Other transactions this call sent (record creation, public-input staging).
    pub setup: Vec<Sent>,
}

/// Registration state of an AIR.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum AirStatus {
    NotRegistered,
    /// Created by a first `REGISTER_AIR` but not yet validated.
    Allocating,
    Registered { verify_ceiling: u64, description_len: u32 },
}

fn sha256(b: &[u8]) -> [u8; 32] {
    Sha256::digest(b).into()
}

fn hex(b: &[u8]) -> String {
    b.iter().map(|x| format!("{x:02x}")).collect()
}

/// The staging seed of `bytes` of kind `kind` (`p` proof, `d` description, `u` public
/// input).
pub fn staging_seed(kind: char, bytes: &[u8]) -> String {
    let mut s = String::with_capacity(SEED_LEN);
    s.push(kind);
    s.push_str(&hex(&sha256(bytes))[..SEED_LEN - 1]);
    s
}

/// Local checks of a description: `solmath_stark_air::register` (the same rules the
/// program applies) and the verify ceiling the program will store.
pub fn check_description(description: &[u8]) -> Result<u64, Error> {
    let info = solmath_stark_air::register(description).map_err(Error::Description)?;
    let air = solmath_stark_air::view(description).map_err(Error::Description)?;
    let cfg = solmath_stark_air::stark_config(&air, solmath_stark::AirBinding::Hash(sha256(description)));
    cfg.validate().map_err(|_| Error::InvalidInput("the description gives a verifier configuration the core does not accept".into()))?;
    Ok(solmath_stark_air::ceiling::air_verify_ceiling(&air, &cfg, info.cu_ceiling))
}

/// Verifies `proof` against `description` and `public_inputs` locally, with the same
/// core, interpreter and weights as the program (and SHA-256 in software).
pub fn verify_locally(description: &[u8], public_inputs: &[u8], proof: &[u8]) -> Result<(), Error> {
    let air = solmath_stark_air::view(description).map_err(Error::Description)?;
    let cfg = solmath_stark_air::stark_config(&air, solmath_stark::AirBinding::Hash(sha256(description)));
    solmath_stark::verify(&cfg, &[public_inputs], proof, &solmath_stark_verifier::AirEvaluator { air }, &air.weights(), solmath_stark_verifier::SolanaDigest).map_err(|e| {
        let code = match e {
            solmath_stark::Error::Parse => 0,
            solmath_stark::Error::Semantic => 1,
            solmath_stark::Error::Transcript => 2,
            solmath_stark::Error::Relation => 3,
            solmath_stark::Error::Merkle => 4,
            solmath_stark::Error::Query => 5,
            solmath_stark::Error::Allocation => 6,
            solmath_stark::Error::Config => 7,
        };
        Error::Rejected(VerifierError::from_code(layout::ERR_VERIFY_BASE + code))
    })
}

/// Compute-unit limit for a transaction whose only program work is a call of the
/// example caller (or another program within the caller allowance) plus `VERIFY`.
pub fn verify_compute_limit(verify_ceiling: u64) -> u32 {
    (verify_ceiling + solmath_stark_cpi::CALLER_ALLOWANCE as u64).min(MAX_COMPUTE_UNITS as u64) as u32
}

/// The verifier's `VERIFY` instruction for the AIR `air_id` and the proof in
/// `proof_account` under the devnet deployment, for a program's own transaction. The
/// transaction must request a 256 KiB heap and [`verify_compute_limit`] compute units
/// (see [`ix::compute_budget_instructions`]).
pub fn verify_instruction(air_id: &[u8; 32], proof_account: &Address, public_inputs: &[u8]) -> Instruction {
    verify_instruction_for(&Programs::devnet(), air_id, proof_account, public_inputs)
}

/// [`verify_instruction`] for another deployment.
pub fn verify_instruction_for(programs: &Programs, air_id: &[u8; 32], proof_account: &Address, public_inputs: &[u8]) -> Instruction {
    let (air, _) = ix::air_address(&programs.verifier, air_id);
    ix::verify(programs, &air, proof_account, public_inputs)
}

/// Reads a keypair file (a JSON array of 64 bytes, as `solana-keygen` writes it).
/// Errors never contain the file's contents.
pub fn read_keypair_file(path: impl AsRef<std::path::Path>) -> Result<Keypair, Error> {
    let p = path.as_ref();
    solana_keypair::read_keypair_file(p).map_err(|_| Error::Keypair("the file is missing, unreadable or not a 64-byte JSON keypair".into()))
}

/// A client bound to an RPC endpoint, a payer, a deployment and sending options.
pub struct Client<'a, R: Rpc + ?Sized> {
    pub rpc: &'a R,
    pub payer: &'a Keypair,
    pub programs: Programs,
    pub options: Options,
}

fn tx_failure(what: &str, sim_err: rpc::TxError, logs: Vec<String>, refusal: fn(VerifierError) -> Error) -> Error {
    match sim_err.custom {
        Some(c) if (solmath_stark_cpi::ERROR_BASE..solmath_stark_cpi::ERROR_BASE + 0x100).contains(&c) => {
            let e = [
                solmath_stark_cpi::Error::NoReturnData,
                solmath_stark_cpi::Error::WrongProgram,
                solmath_stark_cpi::Error::Malformed,
                solmath_stark_cpi::Error::WrongAir,
                solmath_stark_cpi::Error::WrongPublicInput,
                solmath_stark_cpi::Error::PublicInputTooLarge,
            ]
            .into_iter()
            .find(|e| e.code() == c);
            match e {
                Some(e) => Error::ResultMismatch(e),
                None => Error::TransactionFailed { what: what.into(), error: sim_err, logs },
            }
        }
        Some(c) => refusal(VerifierError::from_code(c)),
        None => Error::TransactionFailed { what: what.into(), error: sim_err, logs },
    }
}

impl<'a, R: Rpc + ?Sized> Client<'a, R> {
    /// A client for the devnet deployment with default options.
    pub fn new(rpc: &'a R, payer: &'a Keypair) -> Self {
        Client { rpc, payer, programs: Programs::devnet(), options: Options::default() }
    }

    fn sender(&self) -> Sender<'_, R> {
        Sender::new(self.rpc, self.payer, &self.options)
    }

    fn payer_address(&self) -> Address {
        self.payer.pubkey()
    }

    fn small_cfg(&self) -> TxConfig {
        TxConfig { compute_unit_limit: SMALL_COMPUTE_UNITS, heap_bytes: None, loaded_accounts_data_size_limit: 1024 * 1024 }
    }

    /// Registration state of `air_id`.
    pub fn air_status(&self, air_id: &[u8; 32]) -> Result<AirStatus, Error> {
        let (addr, _) = ix::air_address(&self.programs.verifier, air_id);
        let Some(acc) = self.rpc.get_account(&addr)? else { return Ok(AirStatus::NotRegistered) };
        if acc.owner != self.programs.verifier {
            return Ok(AirStatus::NotRegistered);
        }
        let h = read_header(&acc.data).ok_or_else(|| Error::InvalidInput(format!("the account at {addr} has no AIR header")))?;
        if h.air_id != *air_id {
            return Err(Error::InvalidInput(format!("the account at {addr} holds another AIR id")));
        }
        Ok(match h.state {
            STATE_REGISTERED if acc.data.len() == AIR_HEADER + h.desc_len as usize => AirStatus::Registered { verify_ceiling: h.ceiling, description_len: h.desc_len },
            STATE_ALLOCATING => AirStatus::Allocating,
            _ => AirStatus::Allocating,
        })
    }

    /// Registers `description` (see [`register_air`]).
    pub fn register_air(&self, description: &[u8]) -> Result<AirId, Error> {
        let ceiling = check_description(description)?;
        if ceiling > MAX_VERIFY_CEILING {
            return Err(Error::CeilingTooLarge { ceiling, max: MAX_VERIFY_CEILING });
        }
        let id = sha256(description);
        let (air, _) = ix::air_address(&self.programs.verifier, &id);
        if let AirStatus::Registered { verify_ceiling, .. } = self.air_status(&id)? {
            return Ok(AirId { id, address: air, verify_ceiling, transactions: vec![] });
        }
        let payer = self.payer_address();
        let k = layout::register_instructions(description.len());
        let ixs: Vec<Instruction> = {
            let staged = ix::with_seed(&payer, &staging_seed('d', description), &self.programs.upload);
            (0..k).map(|_| ix::register_air(&self.programs, &payer, &air, &staged)).collect()
        };
        let cfg = TxConfig { compute_unit_limit: MAX_COMPUTE_UNITS, heap_bytes: Some(HEAP_BYTES), loaded_accounts_data_size_limit: LOADED_DATA_LIMIT };
        let bytes = tx::transaction_size(&payer, &ixs, &cfg, 1)?;
        if bytes > PACKET_BYTES {
            return Err(Error::TransactionTooLarge { what: "register".into(), bytes });
        }
        let staged = self.stage('d', description)?;
        let mut transactions = staged.transactions.clone();
        let s = self.sender();
        let close_staged = || {
            let _ = s.send("close description staging", &[ix::upload_close(&self.programs, &payer, &staged.seed)], &self.small_cfg());
        };
        if self.options.simulate {
            let sim = match s.simulate(&ixs, &cfg) {
                Ok(sim) => sim,
                Err(e) => {
                    close_staged();
                    return Err(e);
                }
            };
            if let Some(e) = sim.err {
                close_staged();
                return Err(tx_failure("register", e, sim.logs, Error::RegisterRefused));
            }
        }
        let sent = match s.send("register", &ixs, &cfg) {
            Ok(sent) => sent,
            Err(e) => {
                close_staged();
                return Err(match e {
                    Error::TransactionFailed { what, error, logs } => tx_failure(&what, error, logs, Error::RegisterRefused),
                    e => e,
                });
            }
        };
        transactions.push(sent);
        let acc = self.rpc.get_account(&air)?.ok_or_else(|| Error::NotRegistered { air: air.to_string() })?;
        let h = read_header(&acc.data).ok_or_else(|| Error::NotRegistered { air: air.to_string() })?;
        if acc.owner != self.programs.verifier || h.state != STATE_REGISTERED || h.air_id != id || acc.data[AIR_HEADER..] != *description {
            close_staged();
            return Err(Error::NotRegistered { air: air.to_string() });
        }
        transactions.push(s.send("close description staging", &[ix::upload_close(&self.programs, &payer, &staged.seed)], &self.small_cfg())?);
        Ok(AirId { id, address: air, verify_ceiling: h.ceiling, transactions })
    }

    /// Stages `proof` (see [`upload_proof`]).
    pub fn upload_proof(&self, proof: &[u8]) -> Result<ProofAccount, Error> {
        self.stage('p', proof)
    }

    /// The staging account of `bytes` of kind `kind` and whether it exists with the
    /// right content.
    pub fn staged_status(&self, kind: char, bytes: &[u8]) -> Result<(Address, Option<bool>), Error> {
        let seed = staging_seed(kind, bytes);
        let addr = ix::with_seed(&self.payer_address(), &seed, &self.programs.upload);
        Ok((addr, self.rpc.get_account(&addr)?.map(|a| a.owner == self.programs.upload && a.data == bytes)))
    }

    /// Stages `bytes` in the account `(payer, staging_seed(kind, bytes))` of the
    /// staging program: creates it if needed, writes the chunks that differ from the
    /// local bytes with bounded parallelism, re-reads and repeats for chunks that still
    /// differ, and returns once the account's SHA-256 equals that of `bytes`.
    pub fn stage(&self, kind: char, bytes: &[u8]) -> Result<ProofAccount, Error> {
        if bytes.is_empty() {
            return Err(Error::InvalidInput("nothing to upload: the buffer is empty".into()));
        }
        if bytes.len() > 10 * 1024 * 1024 {
            return Err(Error::InvalidInput("the buffer is larger than the 10 MiB account limit".into()));
        }
        let payer = self.payer_address();
        let seed = staging_seed(kind, bytes);
        let addr = ix::with_seed(&payer, &seed, &self.programs.upload);
        let want = sha256(bytes);
        let chunks = bytes.len().div_ceil(CHUNK_BYTES);
        let mut transactions = Vec::new();
        let mut written = 0usize;
        let s = self.sender();
        let mut onchain = match self.rpc.get_account(&addr)? {
            Some(a) if a.owner == self.programs.upload && a.data.len() == bytes.len() => a.data,
            Some(a) => {
                return Err(Error::StagingAccountInUse {
                    account: addr.to_string(),
                    detail: format!("it holds {} bytes owned by {} (expected {} bytes owned by the staging program)", a.data.len(), a.owner, bytes.len()),
                })
            }
            None => {
                let rent = self.rpc.get_minimum_balance_for_rent_exemption(bytes.len())?;
                let fees = (chunks as u64 + 2) * (tx::LAMPORTS_PER_SIGNATURE + 0);
                let available = self.rpc.get_balance(&payer)?;
                if available < rent + fees {
                    return Err(Error::InsufficientFunds { needed: rent + fees, available });
                }
                let create = ix::create_with_seed(&payer, &seed, rent, bytes.len() as u64, &self.programs.upload);
                transactions.push(s.send("create staging account", &[create], &self.small_cfg())?);
                vec![0u8; bytes.len()]
            }
        };
        let cfg = TxConfig {
            compute_unit_limit: WRITE_COMPUTE_UNITS,
            heap_bytes: None,
            loaded_accounts_data_size_limit: (bytes.len() as u32).saturating_add(256 * 1024),
        };
        for _round in 0..self.options.upload_rounds.max(1) {
            let differ: Vec<usize> = (0..chunks)
                .filter(|&i| {
                    let r = i * CHUNK_BYTES..((i + 1) * CHUNK_BYTES).min(bytes.len());
                    onchain[r.clone()] != bytes[r]
                })
                .collect();
            if differ.is_empty() {
                break;
            }
            let txs: Vec<Vec<Instruction>> = differ
                .iter()
                .map(|&i| {
                    let off = i * CHUNK_BYTES;
                    vec![ix::upload_write(&self.programs, &payer, &seed, off as u32, &bytes[off..(off + CHUNK_BYTES).min(bytes.len())])]
                })
                .collect();
            let mut first_err = None;
            for r in s.send_parallel("staging write", &txs, &cfg) {
                match r {
                    Ok(sent) => {
                        written += 1;
                        transactions.push(sent);
                    }
                    // A write that did not confirm is retried in the next round; any
                    // other failure stops the upload (it can be resumed later).
                    Err(Error::NotConfirmed { .. }) => {}
                    Err(e) => {
                        first_err.get_or_insert(e);
                    }
                }
            }
            if let Some(e) = first_err {
                return Err(e);
            }
            onchain = match self.rpc.get_account(&addr)? {
                Some(a) if a.data.len() == bytes.len() => a.data,
                _ => return Err(Error::StagingAccountInUse { account: addr.to_string(), detail: "it disappeared or changed size during the upload".into() }),
            };
        }
        if sha256(&onchain) != want {
            let differing = (0..chunks)
                .filter(|&i| {
                    let r = i * CHUNK_BYTES..((i + 1) * CHUNK_BYTES).min(bytes.len());
                    onchain[r.clone()] != bytes[r]
                })
                .count();
            return Err(Error::UploadMismatch { account: addr.to_string(), differing_chunks: differing });
        }
        Ok(ProofAccount { address: addr, seed, len: bytes.len(), sha256: want, transactions, chunks, chunks_written: written })
    }

    /// The payer's record account of the example caller, created if missing.
    fn ensure_record(&self) -> Result<(Address, Option<Sent>), Error> {
        let payer = self.payer_address();
        let record = ix::with_seed(&payer, ix::RECORD_SEED, &self.programs.caller);
        match self.rpc.get_account(&record)? {
            Some(a) if a.owner == self.programs.caller && a.data.len() == ix::RECORD_BYTES => Ok((record, None)),
            Some(_) => Err(Error::StagingAccountInUse { account: record.to_string(), detail: "the record address holds an account the example caller does not own".into() }),
            None => {
                let rent = self.rpc.get_minimum_balance_for_rent_exemption(ix::RECORD_BYTES)?;
                let create = ix::create_with_seed(&payer, ix::RECORD_SEED, rent, ix::RECORD_BYTES as u64, &self.programs.caller);
                let sent = self.sender().send("create record account", &[create], &self.small_cfg())?;
                Ok((record, Some(sent)))
            }
        }
    }

    /// Verifies the staged proof (see [`verify`]).
    pub fn verify(&self, air_id: &[u8; 32], proof: &ProofAccount, public_inputs: &[u8]) -> Result<Verdict, Error> {
        let (air, _) = ix::air_address(&self.programs.verifier, air_id);
        let ceiling = match self.air_status(air_id)? {
            AirStatus::Registered { verify_ceiling, .. } => verify_ceiling,
            _ => return Err(Error::NotRegistered { air: air.to_string() }),
        };
        if self.options.check_proof_account {
            let found = self.rpc.get_account(&proof.address)?.map(|a| sha256(&a.data));
            if found != Some(proof.sha256) {
                return Err(Error::ProofAccountChanged { account: proof.address.to_string(), expected: proof.sha256, found });
            }
        }
        let (record, created) = self.ensure_record()?;
        let mut setup: Vec<Sent> = created.into_iter().collect();
        let payer = self.payer_address();
        let cfg = TxConfig { compute_unit_limit: verify_compute_limit(ceiling), heap_bytes: Some(HEAP_BYTES), loaded_accounts_data_size_limit: LOADED_DATA_LIMIT };
        let inline = ix::caller_check(&self.programs, air_id, &air, &proof.address, &record, &payer, PublicSource::Inline(public_inputs));
        let mut staged_public = None;
        let check = if tx::transaction_size(&payer, std::slice::from_ref(&inline), &cfg, 1)? <= PACKET_BYTES {
            inline
        } else {
            let st = self.stage('u', public_inputs)?;
            setup.extend(st.transactions.iter().cloned());
            let c = ix::caller_check(&self.programs, air_id, &air, &proof.address, &record, &payer, PublicSource::Account(st.address));
            staged_public = Some(st);
            c
        };
        let s = self.sender();
        let ixs = [check];
        let close_public = || {
            if let Some(st) = &staged_public {
                let _ = s.send("close public-input staging", &[ix::upload_close(&self.programs, &payer, &st.seed)], &self.small_cfg());
            }
        };
        if self.options.simulate {
            let sim = match s.simulate(&ixs, &cfg) {
                Ok(sim) => sim,
                Err(e) => {
                    close_public();
                    return Err(e);
                }
            };
            if let Some(e) = sim.err {
                close_public();
                return Err(tx_failure("verify", e, sim.logs, Error::Rejected));
            }
        }
        let sent = match s.send("verify", &ixs, &cfg) {
            Ok(sent) => sent,
            Err(e) => {
                close_public();
                return Err(match e {
                    Error::TransactionFailed { what, error, logs } => tx_failure(&what, error, logs, Error::Rejected),
                    e => e,
                });
            }
        };
        if let Some(st) = staged_public {
            setup.push(s.send("close public-input staging", &[ix::upload_close(&self.programs, &payer, &st.seed)], &self.small_cfg())?);
        }
        // The verifier's return data is the transaction's final return data (the
        // example caller sets none after the CPI).
        let mut details = None;
        for _ in 0..30 {
            if let Some(d) = self.rpc.get_transaction(&sent.signature)? {
                details = Some(d);
                break;
            }
            std::thread::sleep(self.options.poll_interval);
        }
        let d = details.ok_or_else(|| Error::Rpc("getTransaction: the endpoint returned no metadata for the confirmed verify transaction".into()))?;
        let public_hash = sha256(public_inputs);
        let (who, data) = d.return_data.clone().ok_or(Error::ResultMismatch(solmath_stark_cpi::Error::NoReturnData))?;
        solmath_stark_cpi::check_result(&who.to_bytes(), &data, &self.programs.verifier.to_bytes(), air_id, &public_hash).map_err(Error::ResultMismatch)?;
        Ok(Verdict {
            signature: sent.signature,
            slot: sent.slot,
            air_id: *air_id,
            public_hash,
            compute_units: d.compute_units,
            compute_unit_limit: cfg.compute_unit_limit,
            fee: d.fee,
            tx_bytes: sent.bytes,
            setup,
        })
    }

    /// Closes a staging account (see [`close_proof`]). Returns the lamports refunded.
    pub fn close_proof(&self, proof: &ProofAccount) -> Result<(u64, Sent), Error> {
        self.close_staged(&proof.address, &proof.seed)
    }

    /// Closes the staging account `(payer, seed)`; returns the lamports refunded.
    pub fn close_staged(&self, address: &Address, seed: &str) -> Result<(u64, Sent), Error> {
        let payer = self.payer_address();
        if ix::with_seed(&payer, seed, &self.programs.upload) != *address {
            return Err(Error::InvalidInput("the account is not the payer's staging account for this seed".into()));
        }
        let lamports = match self.rpc.get_account(address)? {
            Some(a) if a.owner == self.programs.upload => a.lamports,
            _ => return Err(Error::InvalidInput(format!("there is no open staging account at {address}"))),
        };
        let sent = self.sender().send("close staging", &[ix::upload_close(&self.programs, &payer, seed)], &self.small_cfg())?;
        Ok((lamports, sent))
    }
}

/// Registers `description` with the verifier of the devnet deployment. Checks the
/// description locally first; if the AIR is already registered, returns its id
/// without sending anything. Otherwise stages the description, sends the
/// `REGISTER_AIR` instruction(s) in one transaction (several for a description over
/// 10,176 bytes), checks the registered account byte for byte and closes the staging
/// account.
pub fn register_air<R: Rpc + ?Sized>(rpc: &R, payer: &Keypair, description: &[u8]) -> Result<AirId, Error> {
    Client::new(rpc, payer).register_air(description)
}

/// Stages `proof` for verification under the devnet deployment: parallel 960-byte
/// writes, retries, and a final SHA-256 comparison with the on-chain bytes. Calling it
/// again after a failure re-reads the account and sends only the missing chunks.
pub fn upload_proof<R: Rpc + ?Sized>(rpc: &R, payer: &Keypair, proof: &[u8]) -> Result<ProofAccount, Error> {
    Client::new(rpc, payer).upload_proof(proof)
}

/// Verifies the staged proof for `air_id` and `public_inputs` through the example
/// caller of the devnet deployment, with the compute-unit limit taken from the AIR's
/// stored ceiling, and checks the verifier's return data (AIR id and public-input
/// hash). A rejection is [`Error::Rejected`].
pub fn verify<R: Rpc + ?Sized>(rpc: &R, payer: &Keypair, air_id: &[u8; 32], proof_account: &ProofAccount, public_inputs: &[u8]) -> Result<Verdict, Error> {
    Client::new(rpc, payer).verify(air_id, proof_account, public_inputs)
}

/// Closes the staging account of `proof_account` and refunds its rent to the payer.
pub fn close_proof<R: Rpc + ?Sized>(rpc: &R, payer: &Keypair, proof_account: &ProofAccount) -> Result<u64, Error> {
    Client::new(rpc, payer).close_proof(proof_account).map(|(l, _)| l)
}

/// Rent and fee parameters of a cluster.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct FeeSchedule {
    /// Rent-exempt minimum of an empty account (the 128-byte account overhead).
    pub rent_base: u64,
    /// Additional rent-exempt lamports per data byte.
    pub rent_per_byte: u64,
    pub lamports_per_signature: u64,
    /// Priority fee per transaction.
    pub priority_fee: u64,
}

impl FeeSchedule {
    /// Reads the rent parameters from the cluster.
    pub fn fetch<R: Rpc + ?Sized>(rpc: &R, priority_fee: u64) -> Result<FeeSchedule, Error> {
        let base = rpc.get_minimum_balance_for_rent_exemption(0)?;
        let one = rpc.get_minimum_balance_for_rent_exemption(1)?;
        Ok(FeeSchedule { rent_base: base, rent_per_byte: one - base, lamports_per_signature: tx::LAMPORTS_PER_SIGNATURE, priority_fee })
    }

    /// Standard Solana rent schedule (6,960 lamports per byte plus 128-byte account
    /// overhead) for offline estimates when no RPC endpoint is queried.
    pub const fn solana_default(priority_fee: u64) -> FeeSchedule {
        FeeSchedule { rent_base: 128 * 6_960, rent_per_byte: 6_960, lamports_per_signature: tx::LAMPORTS_PER_SIGNATURE, priority_fee }
    }

    pub fn rent(&self, len: usize) -> u64 {
        self.rent_base + self.rent_per_byte * len as u64
    }
}

/// What registering a description, staging and verifying one proof and closing the
/// staging account cost, assuming the AIR is not yet registered, the payer has no
/// record account yet, and no transaction needs a second attempt.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct CostEstimate {
    pub verify_ceiling: u64,
    /// Description staging (create, writes), `REGISTER_AIR`, staging close.
    pub register_transactions: usize,
    /// Rent of the AIR account, never refunded.
    pub air_rent: u64,
    /// Rent of the description staging account, refunded in the same call.
    pub description_staging_rent: u64,
    /// Proof staging: create and writes.
    pub upload_transactions: usize,
    /// Rent of the proof staging account, refunded by `close_proof`.
    pub proof_rent: u64,
    /// The verify transaction, the record account creation, and public-input staging
    /// when the public input does not fit in the verify transaction.
    pub verify_transactions: usize,
    /// Rent of the example caller's record account (once per payer, not refundable).
    pub record_rent: u64,
    /// Rent of public-input staging (refunded in the same call), 0 when inline.
    pub public_staging_rent: u64,
    pub close_transactions: usize,
    pub total_transactions: usize,
    /// Base and priority fees of all transactions.
    pub fees: u64,
    /// Rent that stays locked: AIR account and record account.
    pub rent_not_refundable: u64,
    /// Rent that comes back: proof staging (at close), description and public staging.
    pub rent_refundable: u64,
}

/// Cost of the whole flow for `description` and a proof of `proof_len` bytes under
/// `fees`, computed locally (no transaction is sent).
pub fn cost_estimate(description: &[u8], proof_len: usize, fees: &FeeSchedule) -> Result<CostEstimate, Error> {
    let verify_ceiling = check_description(description)?;
    let air = solmath_stark_air::view(description).map_err(Error::Description)?;
    let public_len = solmath_stark_air::air::public_buffer_len(&air);
    let chunks = |n: usize| n.div_ceil(CHUNK_BYTES);
    let register_transactions = 1 + chunks(description.len()) + 1 + 1;
    let upload_transactions = 1 + chunks(proof_len);
    // The verify transaction with an inline public input: 34 bytes of caller data plus
    // the public input, about 390 bytes of accounts and header (measured 373 to 394).
    let inline = 400 + public_len <= PACKET_BYTES;
    let public_txs = if inline { 0 } else { 1 + chunks(public_len) + 1 };
    let verify_transactions = 1 + 1 + public_txs;
    let close_transactions = 1;
    let total = register_transactions + upload_transactions + verify_transactions + close_transactions;
    let air_rent = fees.rent(AIR_HEADER + description.len());
    let record_rent = fees.rent(ix::RECORD_BYTES);
    let description_staging_rent = fees.rent(description.len());
    let proof_rent = fees.rent(proof_len);
    let public_staging_rent = if inline { 0 } else { fees.rent(public_len) };
    Ok(CostEstimate {
        verify_ceiling,
        register_transactions,
        air_rent,
        description_staging_rent,
        upload_transactions,
        proof_rent,
        verify_transactions,
        record_rent,
        public_staging_rent,
        close_transactions,
        total_transactions: total,
        fees: total as u64 * (fees.lamports_per_signature + fees.priority_fee),
        rent_not_refundable: air_rent + record_rent,
        rent_refundable: description_staging_rent + proof_rent + public_staging_rent,
    })
}
