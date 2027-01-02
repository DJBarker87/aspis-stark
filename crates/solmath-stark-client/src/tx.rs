//! Building, signing, sending and confirming SIMD-0385 (v1) transactions.
//!
//! A v1 transaction carries its compute-unit limit, heap size, loaded-account-data
//! limit and priority fee (in lamports) in the message header, as the Aspis V2
//! wallet's transactions do. The sender signs with a recent blockhash, sends without
//! preflight, polls the signature status at `confirmed` commitment, re-sends the same
//! bytes every `resend_interval` while the blockhash is valid, and re-signs with a
//! fresh blockhash only after the old one has expired (so a transaction can never land
//! twice).

use crate::rpc::{Blockhash, Rpc, SignatureStatus};
use crate::{Error, Options, PriorityFee};
use solana_address::Address;
use solana_hash::Hash;
use solana_instruction::Instruction;
use solana_keypair::Keypair;
use solana_message::{v1, VersionedMessage};
use solana_signature::Signature;
use solana_signer::Signer;
use solana_transaction::versioned::VersionedTransaction;
use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::Mutex;
use std::time::{Duration, Instant};

/// The packet limit for a serialised transaction.
pub const PACKET_BYTES: usize = 1_232;
/// The transaction compute-unit maximum.
pub const MAX_COMPUTE_UNITS: u32 = 1_400_000;

/// Resource requests of one transaction.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct TxConfig {
    pub compute_unit_limit: u32,
    /// Heap frame in bytes; `None` is the default 32 KiB.
    pub heap_bytes: Option<u32>,
    pub loaded_accounts_data_size_limit: u32,
}

/// A confirmed transaction.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Sent {
    pub signature: Signature,
    pub slot: u64,
    /// Serialised size in bytes.
    pub bytes: usize,
    /// Signing attempts (1 unless a blockhash expired).
    pub attempts: u32,
    /// Priority fee in lamports carried by the transaction.
    pub priority_fee: u64,
    /// Base fee in lamports (5,000 per signature).
    pub base_fee: u64,
}

/// Lamports per signature of the base fee.
pub const LAMPORTS_PER_SIGNATURE: u64 = 5_000;

pub(crate) fn v1_message(payer: &Address, ixs: &[Instruction], hash: Hash, cfg: &TxConfig, priority_fee: u64) -> Result<VersionedMessage, Error> {
    let mut c = v1::TransactionConfig::empty()
        .with_priority_fee(priority_fee)
        .with_compute_unit_limit(cfg.compute_unit_limit)
        .with_loaded_accounts_data_size_limit(cfg.loaded_accounts_data_size_limit);
    if let Some(h) = cfg.heap_bytes {
        c = c.with_heap_size(h);
    }
    let m = v1::Message::try_compile_with_config(payer, ixs, hash, c).map_err(|e| Error::InvalidInput(format!("the transaction does not compile: {e:?}")))?;
    Ok(VersionedMessage::V1(m))
}

/// Wire bytes of a signed v1 transaction: the message, then the signatures.
pub(crate) fn wire(tx: &VersionedTransaction) -> Vec<u8> {
    let mut w = tx.message.serialize();
    for s in &tx.signatures {
        w.extend_from_slice(s.as_ref());
    }
    w
}

/// Serialised size of the transaction `ixs` with `cfg`, signed by `signers` signers.
pub fn transaction_size(payer: &Address, ixs: &[Instruction], cfg: &TxConfig, signers: usize) -> Result<usize, Error> {
    let m = v1_message(payer, ixs, Hash::default(), cfg, 0)?;
    Ok(m.serialize().len() + 64 * signers)
}

pub(crate) struct Sender<'a, R: Rpc + ?Sized> {
    pub rpc: &'a R,
    pub payer: &'a Keypair,
    pub opts: &'a Options,
    blockhash: Mutex<Option<(Blockhash, Instant)>>,
}

impl<'a, R: Rpc + ?Sized> Sender<'a, R> {
    pub fn new(rpc: &'a R, payer: &'a Keypair, opts: &'a Options) -> Self {
        Sender { rpc, payer, opts, blockhash: Mutex::new(None) }
    }

    fn blockhash(&self, fresh: bool) -> Result<Blockhash, Error> {
        let mut g = self.blockhash.lock().unwrap_or_else(|p| p.into_inner());
        if let Some((b, t)) = *g {
            if !fresh && t.elapsed() < Duration::from_secs(20) {
                return Ok(b);
            }
        }
        let b = self.rpc.get_latest_blockhash()?;
        *g = Some((b, Instant::now()));
        Ok(b)
    }

    pub fn priority_fee(&self, cfg: &TxConfig, writable: &[Address]) -> Result<u64, Error> {
        let per_cu = |micro: u64| (micro as u128 * cfg.compute_unit_limit as u128).div_ceil(1_000_000) as u64;
        Ok(match self.opts.priority_fee {
            PriorityFee::None => 0,
            PriorityFee::Lamports(l) => l,
            PriorityFee::MicroLamportsPerCu(m) => per_cu(m),
            PriorityFee::Recent { percentile, max_lamports } => {
                let mut fees = self.rpc.get_recent_prioritization_fees(writable)?;
                if fees.is_empty() {
                    0
                } else {
                    fees.sort_unstable();
                    let i = ((fees.len() - 1) * percentile.min(100) as usize) / 100;
                    per_cu(fees[i]).min(max_lamports)
                }
            }
        })
    }

    fn sign(&self, ixs: &[Instruction], cfg: &TxConfig, hash: Hash, fee: u64, extra: &[&Keypair]) -> Result<VersionedTransaction, Error> {
        let msg = v1_message(&self.payer.pubkey(), ixs, hash, cfg, fee)?;
        let mut signers: Vec<&Keypair> = vec![self.payer];
        signers.extend_from_slice(extra);
        VersionedTransaction::try_new(msg, &signers).map_err(|e| Error::InvalidInput(format!("signing failed: {e}")))
    }

    /// Signs, sends and confirms `ixs`. `what` names the transaction in errors.
    pub fn send(&self, what: &str, ixs: &[Instruction], cfg: &TxConfig) -> Result<Sent, Error> {
        let writable: Vec<Address> = ixs.iter().flat_map(|i| i.accounts.iter().filter(|m| m.is_writable).map(|m| m.pubkey)).collect();
        let fee = self.priority_fee(cfg, &writable)?;
        let mut attempts = 0u32;
        for attempt in 0..self.opts.max_attempts.max(1) {
            attempts += 1;
            let bh = self.blockhash(attempt > 0)?;
            let tx = self.sign(ixs, cfg, bh.hash, fee, &[])?;
            let w = wire(&tx);
            if w.len() > PACKET_BYTES {
                return Err(Error::TransactionTooLarge { what: what.into(), bytes: w.len() });
            }
            let sig = tx.signatures[0];
            let sent = |st: SignatureStatus| -> Result<Sent, Error> {
                if let Some(e) = st.err {
                    let logs = self.rpc.get_transaction(&sig).ok().flatten().map(|d| d.logs).unwrap_or_default();
                    return Err(Error::TransactionFailed { what: what.into(), error: e, logs });
                }
                Ok(Sent { signature: sig, slot: st.slot, bytes: w.len(), attempts, priority_fee: fee, base_fee: LAMPORTS_PER_SIGNATURE * tx.signatures.len() as u64 })
            };
            // A send error (rate limit, transient) is retried by the re-send below.
            let _ = self.rpc.send_transaction(&w);
            let mut last_send = Instant::now();
            let started = Instant::now();
            loop {
                std::thread::sleep(self.opts.poll_interval);
                if let Some(st) = self.rpc.get_signature_statuses(&[sig])?.pop().flatten() {
                    return sent(st);
                }
                let expired = self.rpc.get_block_height()? > bh.last_valid_block_height || started.elapsed() > self.opts.confirm_timeout;
                if expired {
                    // One last look: it may have landed just before expiry.
                    std::thread::sleep(self.opts.poll_interval);
                    if let Some(st) = self.rpc.get_signature_statuses(&[sig])?.pop().flatten() {
                        return sent(st);
                    }
                    if started.elapsed() > self.opts.confirm_timeout && self.rpc.get_block_height()? <= bh.last_valid_block_height {
                        // Timed out while the blockhash is still valid: do not re-sign
                        // (the old transaction could still land).
                        return Err(Error::NotConfirmed { what: what.into(), attempts });
                    }
                    break;
                }
                if last_send.elapsed() >= self.opts.resend_interval {
                    let _ = self.rpc.send_transaction(&w);
                    last_send = Instant::now();
                }
            }
        }
        Err(Error::NotConfirmed { what: what.into(), attempts })
    }

    /// Simulates `ixs` (signed with the current blockhash).
    pub fn simulate(&self, ixs: &[Instruction], cfg: &TxConfig) -> Result<crate::rpc::Simulation, Error> {
        let bh = self.blockhash(false)?;
        let tx = self.sign(ixs, cfg, bh.hash, 0, &[])?;
        Ok(self.rpc.simulate_transaction(&wire(&tx))?)
    }

    /// Sends the transactions `txs` with at most `opts.concurrency` in flight, each with
    /// its own retries. Results are in input order.
    pub fn send_parallel(&self, what: &str, txs: &[Vec<Instruction>], cfg: &TxConfig) -> Vec<Result<Sent, Error>> {
        let n = txs.len();
        let next = AtomicUsize::new(0);
        let results: Mutex<Vec<Option<Result<Sent, Error>>>> = Mutex::new((0..n).map(|_| None).collect());
        let workers = self.opts.concurrency.max(1).min(n.max(1));
        std::thread::scope(|s| {
            for _ in 0..workers {
                s.spawn(|| loop {
                    let i = next.fetch_add(1, Ordering::Relaxed);
                    if i >= n {
                        break;
                    }
                    let r = self.send(what, &txs[i], cfg);
                    results.lock().unwrap_or_else(|p| p.into_inner())[i] = Some(r);
                });
            }
        });
        results.into_inner().unwrap_or_else(|p| p.into_inner()).into_iter().map(|r| r.expect("every index sent")).collect()
    }
}
