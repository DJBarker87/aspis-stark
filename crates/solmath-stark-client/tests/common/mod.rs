//! `Rpc` over LiteSVM 0.16.0 (Agave 4.2.1 program runtime) for the client tests, with
//! injectable faults: dropped sends and an RPC outage after a number of sends.
//!
//! ELFs come from `$STARK_ELF_DIR` (`solmath_stark_verifier.so`,
//! `solmath_stark_example_caller.so`, `aspis_upload.so`) and are deployed at the devnet
//! program ids, so the example caller is the devnet build.
#![allow(dead_code)]

use solmath_stark_client::rpc::*;
use solmath_stark_client::{Address, Keypair, Programs, Signature};
use litesvm::LiteSVM;
use solana_account::Account as SvmAccount;
use solana_hash::Hash;
use solana_signer::Signer;
use solana_transaction::versioned::VersionedTransaction;
use solana_transaction_error::TransactionError;
use std::collections::HashMap;
use std::sync::atomic::{AtomicU64, AtomicUsize, Ordering};
use std::sync::Mutex;

pub struct SvmRpc {
    pub svm: Mutex<LiteSVM>,
    height: AtomicU64,
    statuses: Mutex<HashMap<Signature, SignatureStatus>>,
    details: Mutex<HashMap<Signature, TxDetails>>,
    /// Every transaction handed to `send_transaction`: (serialised size, executed).
    pub wires: Mutex<Vec<(usize, bool)>>,
    /// Drop the first send of every `drop_every`-th distinct transaction (0: never).
    pub drop_every: AtomicUsize,
    dropped: Mutex<HashMap<Signature, bool>>,
    distinct: AtomicUsize,
    /// After this many executed transactions every send and status call fails.
    pub fail_after: AtomicUsize,
    pub executed: AtomicUsize,
}

fn tx_error(e: &TransactionError) -> TxError {
    match e {
        TransactionError::InstructionError(i, ie) => {
            let custom = match ie {
                solana_instruction::error::InstructionError::Custom(c) => Some(*c),
                _ => None,
            };
            TxError { instruction: Some(*i), custom, description: format!("{ie:?}") }
        }
        e => TxError { instruction: None, custom: None, description: format!("{e:?}") },
    }
}

pub fn elf(name: &str) -> Vec<u8> {
    let dir = std::env::var("STARK_ELF_DIR").expect("set STARK_ELF_DIR");
    std::fs::read(std::path::Path::new(&dir).join(name)).unwrap_or_else(|e| panic!("{name}: {e}"))
}

impl SvmRpc {
    pub fn new(payer: &Keypair) -> SvmRpc {
        let p = Programs::devnet();
        let mut s = LiteSVM::new().with_sigverify(true).with_blockhash_check(false).with_sysvars().with_builtins().with_default_programs();
        s.add_program(p.verifier, &elf("solmath_stark_verifier.so")).unwrap();
        s.add_program(p.caller, &elf("solmath_stark_example_caller.so")).unwrap();
        s.add_program(p.upload, &elf("aspis_upload.so")).unwrap();
        s.set_account(payer.pubkey(), SvmAccount { lamports: 100_000_000_000, data: vec![], owner: Address::default(), executable: false, rent_epoch: 0 }).unwrap();
        SvmRpc {
            svm: Mutex::new(s),
            height: AtomicU64::new(1000),
            statuses: Mutex::default(),
            details: Mutex::default(),
            wires: Mutex::default(),
            drop_every: AtomicUsize::new(0),
            dropped: Mutex::default(),
            distinct: AtomicUsize::new(0),
            fail_after: AtomicUsize::new(usize::MAX),
            executed: AtomicUsize::new(0),
        }
    }

    fn outage(&self) -> Result<(), RpcError> {
        if self.executed.load(Ordering::SeqCst) >= self.fail_after.load(Ordering::SeqCst) {
            return Err(RpcError("simulated outage".into()));
        }
        Ok(())
    }

    pub fn max_wire(&self) -> usize {
        self.wires.lock().unwrap().iter().map(|w| w.0).max().unwrap_or(0)
    }

    pub fn executed_count(&self) -> usize {
        self.executed.load(Ordering::SeqCst)
    }

    pub fn set_data(&self, k: &Address, f: impl FnOnce(&mut Vec<u8>)) {
        let mut s = self.svm.lock().unwrap();
        let mut a = s.get_account(k).unwrap();
        f(&mut a.data);
        s.set_account(*k, a).unwrap();
    }

    pub fn balance(&self, k: &Address) -> u64 {
        self.svm.lock().unwrap().get_balance(k).unwrap_or(0)
    }
}

impl Rpc for SvmRpc {
    fn get_account(&self, address: &Address) -> Result<Option<Account>, RpcError> {
        Ok(self.svm.lock().unwrap().get_account(address).filter(|a| a.lamports > 0).map(|a| Account { lamports: a.lamports, owner: a.owner, data: a.data, executable: a.executable }))
    }

    fn get_latest_blockhash(&self) -> Result<Blockhash, RpcError> {
        let mut s = self.svm.lock().unwrap();
        s.expire_blockhash();
        Ok(Blockhash { hash: Hash::new_from_array(s.latest_blockhash().to_bytes()), last_valid_block_height: self.height.load(Ordering::SeqCst) + 150 })
    }

    fn get_block_height(&self) -> Result<u64, RpcError> {
        Ok(self.height.fetch_add(1, Ordering::SeqCst))
    }

    fn send_transaction(&self, wire: &[u8]) -> Result<(), RpcError> {
        // Held across the outage check and the execution, so that the outage starts
        // after exactly `fail_after` executed transactions.
        let mut svm = self.svm.lock().unwrap();
        self.outage()?;
        let tx: VersionedTransaction = wincode::deserialize(wire).map_err(|_| RpcError("undecodable transaction".into()))?;
        assert_eq!(wincode::serialize(&tx).unwrap(), wire, "wire bytes are the canonical serialisation");
        let sig = tx.signatures[0];
        if self.statuses.lock().unwrap().contains_key(&sig) {
            return Ok(());
        }
        let k = self.drop_every.load(Ordering::SeqCst);
        {
            let mut d = self.dropped.lock().unwrap();
            if !d.contains_key(&sig) {
                let n = self.distinct.fetch_add(1, Ordering::SeqCst) + 1;
                let drop = k > 0 && n % k == 0;
                d.insert(sig, drop);
                if drop {
                    self.wires.lock().unwrap().push((wire.len(), false));
                    return Ok(());
                }
            }
        }
        self.wires.lock().unwrap().push((wire.len(), true));
        let r = svm.send_transaction(tx);
        let slot = self.height.load(Ordering::SeqCst);
        let (meta, err) = match r {
            Ok(m) => (m, None),
            Err(f) => (f.meta, Some(tx_error(&f.err))),
        };
        self.details.lock().unwrap().insert(
            sig,
            TxDetails {
                slot,
                fee: meta.fee,
                compute_units: Some(meta.compute_units_consumed),
                err: err.clone(),
                logs: meta.logs,
                return_data: if meta.return_data.data.is_empty() { None } else { Some((meta.return_data.program_id, meta.return_data.data)) },
            },
        );
        self.statuses.lock().unwrap().insert(sig, SignatureStatus { slot, err });
        self.executed.fetch_add(1, Ordering::SeqCst);
        drop(svm);
        Ok(())
    }

    fn simulate_transaction(&self, wire: &[u8]) -> Result<Simulation, RpcError> {
        let tx: VersionedTransaction = wincode::deserialize(wire).map_err(|_| RpcError("undecodable transaction".into()))?;
        let r = self.svm.lock().unwrap().simulate_transaction(tx);
        Ok(match r {
            Ok(i) => Simulation {
                err: None,
                units_consumed: Some(i.meta.compute_units_consumed),
                return_data: Some((i.meta.return_data.program_id, i.meta.return_data.data)),
                logs: i.meta.logs,
            },
            Err(f) => Simulation { err: Some(tx_error(&f.err)), units_consumed: Some(f.meta.compute_units_consumed), return_data: None, logs: f.meta.logs },
        })
    }

    fn get_signature_statuses(&self, signatures: &[Signature]) -> Result<Vec<Option<SignatureStatus>>, RpcError> {
        self.outage()?;
        let s = self.statuses.lock().unwrap();
        Ok(signatures.iter().map(|x| s.get(x).cloned()).collect())
    }

    fn get_transaction(&self, signature: &Signature) -> Result<Option<TxDetails>, RpcError> {
        Ok(self.details.lock().unwrap().get(signature).cloned())
    }

    fn get_minimum_balance_for_rent_exemption(&self, len: usize) -> Result<u64, RpcError> {
        Ok(self.svm.lock().unwrap().minimum_balance_for_rent_exemption(len))
    }
}
