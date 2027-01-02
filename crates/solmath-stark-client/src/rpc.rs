//! The RPC interface the client needs, as a trait: [`crate::HttpRpc`] implements it
//! over JSON-RPC, and tests implement it over LiteSVM.

use core::fmt;
use solana_address::Address;
use solana_hash::Hash;
use solana_signature::Signature;

/// An account as the client reads it.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Account {
    pub lamports: u64,
    pub owner: Address,
    pub data: Vec<u8>,
    pub executable: bool,
}

/// A recent blockhash and the last block height at which a transaction using it can land.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Blockhash {
    pub hash: Hash,
    pub last_valid_block_height: u64,
}

/// A transaction error, as the runtime reports it.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct TxError {
    /// Index of the failing instruction, for an instruction error.
    pub instruction: Option<u8>,
    /// The `Custom` code, for a custom program error.
    pub custom: Option<u32>,
    /// The runtime's description of the error.
    pub description: String,
}

impl fmt::Display for TxError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match (self.instruction, self.custom) {
            (Some(i), Some(c)) => write!(f, "instruction {i} failed with custom code {c:#x}"),
            (Some(i), None) => write!(f, "instruction {i} failed: {}", self.description),
            _ => write!(f, "{}", self.description),
        }
    }
}

/// Status of a sent transaction at `confirmed` commitment or better.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SignatureStatus {
    pub slot: u64,
    pub err: Option<TxError>,
}

/// Result of a transaction simulation.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Simulation {
    pub err: Option<TxError>,
    pub logs: Vec<String>,
    pub units_consumed: Option<u64>,
    pub return_data: Option<(Address, Vec<u8>)>,
}

/// Metadata of a confirmed transaction.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct TxDetails {
    pub slot: u64,
    pub fee: u64,
    pub compute_units: Option<u64>,
    pub err: Option<TxError>,
    pub logs: Vec<String>,
    pub return_data: Option<(Address, Vec<u8>)>,
}

/// Transport or endpoint error. The message never contains the endpoint URL.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RpcError(pub String);

impl fmt::Display for RpcError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(&self.0)
    }
}

impl From<RpcError> for crate::Error {
    fn from(e: RpcError) -> crate::Error {
        crate::Error::Rpc(e.0)
    }
}

/// The calls the client makes. Every call is blocking; implementations must be
/// `Sync`, because chunk uploads run on several threads.
pub trait Rpc: Sync {
    /// The account at `address` at `confirmed` commitment, or `None` if it does not exist.
    fn get_account(&self, address: &Address) -> Result<Option<Account>, RpcError>;
    /// A recent blockhash at `confirmed` commitment.
    fn get_latest_blockhash(&self) -> Result<Blockhash, RpcError>;
    /// The current block height at `confirmed` commitment.
    fn get_block_height(&self) -> Result<u64, RpcError>;
    /// Sends a signed transaction (wire bytes) without preflight and without
    /// endpoint-side retries.
    fn send_transaction(&self, wire: &[u8]) -> Result<(), RpcError>;
    /// Simulates a signed transaction (signature verification off).
    fn simulate_transaction(&self, wire: &[u8]) -> Result<Simulation, RpcError>;
    /// Statuses of `signatures` that have reached `confirmed` commitment or better;
    /// `None` for a signature not seen (or not yet confirmed).
    fn get_signature_statuses(&self, signatures: &[Signature]) -> Result<Vec<Option<SignatureStatus>>, RpcError>;
    /// Metadata of a confirmed transaction, or `None` if the endpoint has none yet.
    fn get_transaction(&self, signature: &Signature) -> Result<Option<TxDetails>, RpcError>;
    /// Lamports for rent exemption of an account with `len` data bytes.
    fn get_minimum_balance_for_rent_exemption(&self, len: usize) -> Result<u64, RpcError>;
    /// Lamports held by `address` (0 if it does not exist).
    fn get_balance(&self, address: &Address) -> Result<u64, RpcError> {
        Ok(self.get_account(address)?.map(|a| a.lamports).unwrap_or(0))
    }
    /// Recent per-compute-unit priority fees (micro-lamports) paid by transactions
    /// writing `writable`; empty if the endpoint does not report them.
    fn get_recent_prioritization_fees(&self, _writable: &[Address]) -> Result<Vec<u64>, RpcError> {
        Ok(Vec::new())
    }
}

impl<T: Rpc + ?Sized> Rpc for &T {
    fn get_account(&self, a: &Address) -> Result<Option<Account>, RpcError> {
        (**self).get_account(a)
    }
    fn get_latest_blockhash(&self) -> Result<Blockhash, RpcError> {
        (**self).get_latest_blockhash()
    }
    fn get_block_height(&self) -> Result<u64, RpcError> {
        (**self).get_block_height()
    }
    fn send_transaction(&self, w: &[u8]) -> Result<(), RpcError> {
        (**self).send_transaction(w)
    }
    fn simulate_transaction(&self, w: &[u8]) -> Result<Simulation, RpcError> {
        (**self).simulate_transaction(w)
    }
    fn get_signature_statuses(&self, s: &[Signature]) -> Result<Vec<Option<SignatureStatus>>, RpcError> {
        (**self).get_signature_statuses(s)
    }
    fn get_transaction(&self, s: &Signature) -> Result<Option<TxDetails>, RpcError> {
        (**self).get_transaction(s)
    }
    fn get_minimum_balance_for_rent_exemption(&self, len: usize) -> Result<u64, RpcError> {
        (**self).get_minimum_balance_for_rent_exemption(len)
    }
    fn get_balance(&self, a: &Address) -> Result<u64, RpcError> {
        (**self).get_balance(a)
    }
    fn get_recent_prioritization_fees(&self, w: &[Address]) -> Result<Vec<u64>, RpcError> {
        (**self).get_recent_prioritization_fees(w)
    }
}
