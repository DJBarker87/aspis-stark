//! Errors of the client, with plain-English messages.

use crate::rpc::TxError;
use solmath_stark_verifier::layout::{StarkProgramError, ERR_REGISTER_BASE, ERR_VERIFY_BASE};
use core::fmt;

/// A failure of the verifier program, decoded from its custom error code.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum VerifierError {
    /// One of the account checks of `REGISTER_AIR` or `VERIFY` (codes `0x10` to `0x16`).
    Account(StarkProgramError),
    /// Registration rule `e` of `solmath_stark_air::register` (code `0x100 + e`).
    Register(u32),
    /// The core verifier rejected the proof (code `0x200 + k`).
    Proof(ProofRejection),
    /// Another code (a runtime error, or a code this client does not know).
    Other(u32),
}

/// Why the core verifier rejected a proof (`ERR_VERIFY_BASE + k`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ProofRejection {
    Parse,
    Semantic,
    Transcript,
    Relation,
    Merkle,
    Query,
    Allocation,
    Config,
}

impl VerifierError {
    /// Decodes a `Custom` error code of the verifier program.
    pub fn from_code(code: u32) -> VerifierError {
        use StarkProgramError::*;
        let account = [DescriptionLength, AirHeader, AirAddress, AirOwner, NotRegistered, Config, CeilingTooLarge];
        if let Some(e) = account.iter().find(|e| **e as u32 == code) {
            return VerifierError::Account(*e);
        }
        if (ERR_VERIFY_BASE..ERR_VERIFY_BASE + 8).contains(&code) {
            use ProofRejection as P;
            let k = [P::Parse, P::Semantic, P::Transcript, P::Relation, P::Merkle, P::Query, P::Allocation, P::Config];
            return VerifierError::Proof(k[(code - ERR_VERIFY_BASE) as usize]);
        }
        if (ERR_REGISTER_BASE..ERR_VERIFY_BASE).contains(&code) {
            return VerifierError::Register(code - ERR_REGISTER_BASE);
        }
        VerifierError::Other(code)
    }
}

impl fmt::Display for VerifierError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        use StarkProgramError::*;
        match self {
            VerifierError::Account(DescriptionLength) => write!(f, "the description account's length does not match the length field of the description"),
            VerifierError::Account(AirHeader) => write!(f, "the AIR account does not have a valid AIR header"),
            VerifierError::Account(AirAddress) => write!(f, "the AIR account is not at the address derived from its AIR id"),
            VerifierError::Account(AirOwner) => write!(f, "the AIR account is not owned by the verifier (the AIR is not registered)"),
            VerifierError::Account(NotRegistered) => write!(f, "the AIR account exists but its registration is not complete"),
            VerifierError::Account(Config) => write!(f, "the description gives a verifier configuration the core does not accept"),
            VerifierError::Account(CeilingTooLarge) => write!(f, "the AIR's verify ceiling is above the verifier's maximum, so it cannot be registered"),
            VerifierError::Register(e) => write!(f, "the description fails registration rule {e} of solmath_stark_air::register"),
            VerifierError::Proof(ProofRejection::Parse) => write!(f, "the proof does not parse for this AIR (wrong length or layout)"),
            VerifierError::Proof(ProofRejection::Semantic) => write!(f, "the proof contains a value outside its field or range"),
            VerifierError::Proof(ProofRejection::Transcript) => write!(f, "the proof does not match the transcript for this AIR and public input"),
            VerifierError::Proof(ProofRejection::Relation) => write!(f, "the proof does not satisfy the AIR's constraints for this AIR and public input"),
            VerifierError::Proof(ProofRejection::Merkle) => write!(f, "a Merkle opening in the proof does not match its commitment"),
            VerifierError::Proof(ProofRejection::Query) => write!(f, "a query answer in the proof is inconsistent with the commitments"),
            VerifierError::Proof(ProofRejection::Allocation) => write!(f, "the verifier ran out of heap while checking the proof"),
            VerifierError::Proof(ProofRejection::Config) => write!(f, "the AIR's verifier configuration was refused"),
            VerifierError::Other(c) => write!(f, "the verifier failed with code {c:#x}"),
        }
    }
}

/// Errors of the client operations.
#[derive(Debug)]
pub enum Error {
    /// The RPC endpoint could not be reached or returned an error. The message never
    /// contains the endpoint's URL.
    Rpc(String),
    /// The description fails local validation (`solmath_stark_air::register`); nothing
    /// was sent.
    Description(solmath_stark_air::Error),
    /// The description is valid but its verify ceiling exceeds the verifier's maximum;
    /// nothing was sent.
    CeilingTooLarge { ceiling: u64, max: u64 },
    /// An argument is unusable (empty proof, too long, and so on).
    InvalidInput(String),
    /// The verifier refused to register the description.
    RegisterRefused(VerifierError),
    /// The verifier rejected the proof.
    Rejected(VerifierError),
    /// The AIR is not registered at the address derived from its id.
    NotRegistered { air: String },
    /// The proof account on chain does not hold the bytes this proof handle names.
    ProofAccountChanged { account: String, expected: [u8; 32], found: Option<[u8; 32]> },
    /// The staging address is taken by an account of another size or owner.
    StagingAccountInUse { account: String, detail: String },
    /// After every retry the staged bytes still differ from the local bytes.
    UploadMismatch { account: String, differing_chunks: usize },
    /// A transaction failed on chain (or in simulation) for a reason other than a
    /// verifier rejection.
    TransactionFailed { what: String, error: TxError, logs: Vec<String> },
    /// A transaction did not confirm before its blockhash expired, after every retry.
    NotConfirmed { what: String, attempts: u32 },
    /// A transaction would exceed the 1,232-byte packet limit.
    TransactionTooLarge { what: String, bytes: usize },
    /// The verifier accepted, but the return data is not the expected result.
    ResultMismatch(solmath_stark_cpi::Error),
    /// The payer cannot cover the rent and fees of the operation.
    InsufficientFunds { needed: u64, available: u64 },
    /// The keypair file could not be read.
    Keypair(String),
}

impl fmt::Display for Error {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Error::Rpc(m) => write!(f, "RPC request failed: {m}"),
            Error::Description(e) => write!(f, "the AIR description is not valid ({e:?}); nothing was sent"),
            Error::CeilingTooLarge { ceiling, max } => {
                write!(f, "the AIR's verify ceiling is {ceiling} compute units, above the verifier's maximum of {max}; nothing was sent")
            }
            Error::InvalidInput(m) => write!(f, "{m}"),
            Error::RegisterRefused(e) => write!(f, "the verifier refused to register the AIR: {e}"),
            Error::Rejected(e) => write!(f, "the verifier rejected the proof: {e}"),
            Error::NotRegistered { air } => write!(f, "no registered AIR at {air}; register the description first"),
            Error::ProofAccountChanged { account, .. } => {
                write!(f, "the proof account {account} no longer holds this proof's bytes; upload the proof again (only the differing chunks are re-sent)")
            }
            Error::StagingAccountInUse { account, detail } => write!(f, "the staging account {account} is in use: {detail}; close it first"),
            Error::UploadMismatch { account, differing_chunks } => {
                write!(f, "the staging account {account} still differs from the local bytes in {differing_chunks} chunk(s) after every retry")
            }
            Error::TransactionFailed { what, error, .. } => write!(f, "the {what} transaction failed: {error}"),
            Error::NotConfirmed { what, attempts } => write!(f, "the {what} transaction was not confirmed after {attempts} attempt(s)"),
            Error::TransactionTooLarge { what, bytes } => write!(f, "the {what} transaction would be {bytes} bytes, above the 1,232-byte limit"),
            Error::ResultMismatch(e) => write!(f, "the verifier's result does not match the request: {e}"),
            Error::InsufficientFunds { needed, available } => {
                write!(f, "the payer has {available} lamports but the operation needs about {needed} lamports for rent and fees")
            }
            Error::Keypair(m) => write!(f, "could not read the keypair: {m}"),
        }
    }
}

impl std::error::Error for Error {}
