//! Template for a program that accepts a solmath-stark proof, written with the
//! `solmath-stark-cpi` crate.
//!
//! Two instructions:
//!
//! * `CHECK = 0x01`:
//!   - accounts `[verifier program, AIR account, proof account, record (writable,
//!     owned by this program, RECORD_BYTES long), authority (signer)]` and, for
//!     `SOURCE_ACCOUNT`, a sixth read-only account whose whole data is the public
//!     input;
//!   - data `[0x01] ‖ air_id (32) ‖ source (1) ‖ rest`, where `source` is
//!     - `SOURCE_FIB`: the rest is `a0, b0, b_last` as three `u32`, from which this
//!       program builds the 12-byte public input of the Fibonacci AIR;
//!     - `SOURCE_ACCOUNT`: the rest is empty and the public input is the whole data of
//!       the sixth account;
//!     - `SOURCE_INLINE`: the rest is the public input;
//!     - `SOURCE_BOUND_INLINE`: the rest is the public input whose trailing 36 bytes
//!       encode the bound recipient (the optional sixth account, or `authority` if
//!       omitted), verified in one call via
//!       [`solmath_stark_cpi::invoke_verify_trailing_bound_with_id`];
//!     - `SOURCE_BOUND_ACCOUNT`: the rest is empty, the sixth account holds the public
//!       input, and its trailing 36 bytes must encode the bound recipient (the optional
//!       seventh account, or `authority` if omitted), verified in one call via
//!       [`solmath_stark_cpi::invoke_verify_trailing_bound_with_id`].
//!   - `authority` must sign and must either be the record owner
//!     (`create_with_seed(authority, RECORD_SEED, program_id) == record`) or the
//!     single-use delegate stored in `record[73..105]` by `DELEGATE`.
//! * `DELEGATE = 0x02`:
//!   - accounts `[record (writable, owned by this program, RECORD_BYTES long),
//!     owner (signer)]`;
//!   - data `[0x02] ‖ delegate (32)` (`[0; 32]` clears any delegation).
//!   - `owner` must sign and satisfy
//!     `create_with_seed(owner, RECORD_SEED, program_id) == record`. Writes `delegate`
//!     to `record[73..105]`, allowing an ephemeral session key to invoke `CHECK` once
//!     without a second wallet approval; a delegated `CHECK` clears `record[73..105]`
//!     on completion.
//!
//! On `CHECK`, the program checks `public.len() <= solmath_stark_cpi::MAX_PUBLIC_INPUT_BYTES`
//! and calls [`solmath_stark_cpi::invoke_verify_with_id`], which clears the return data,
//! calls `VERIFY` by CPI with the AIR and proof accounts, and requires the return data
//! to come from the verifier and to equal `ASTKRES1 ‖ air_id ‖ SHA-256(public input) ‖
//! 0x01` exactly. A rejected proof fails the CPI and with it this instruction. On
//! acceptance it writes `[1] ‖ air_id ‖ SHA-256(public input) ‖ count (u64)` to
//! `record[0..73]`, incrementing the count.
//!
//! A production caller fixes the AIR id it accepts (a constant, or a field of its own
//! configuration account) instead of reading it from instruction data, and derives
//! the public input from its own state; the verifier binds the AIR id and the public
//! input into the proof's transcript, and the return data tells the caller which
//! AIR and which public input were verified.

#![allow(unexpected_cfgs)]

use solmath_stark_cpi::{
    invoke_verify_trailing_bound_with_id, invoke_verify_with_id, Error as CpiError,
    MAX_PUBLIC_INPUT_BYTES,
};
use solana_program::{account_info::AccountInfo, entrypoint::ProgramResult, program_error::ProgramError, pubkey::Pubkey};

/// The verifier this program accepts results from: the devnet deployment
/// ([`solmath_stark_cpi::ID`]), or `[0x53; 32]` in the test-harness build.
#[cfg(not(feature = "harness-ids"))]
pub const STARK_VERIFIER: Pubkey = solmath_stark_cpi::ID;
#[cfg(feature = "harness-ids")]
pub const STARK_VERIFIER: Pubkey = Pubkey::new_from_array([0x53; 32]);

pub const TAG_CHECK: u8 = 0x01;
pub const TAG_DELEGATE: u8 = 0x02;
pub const SOURCE_FIB: u8 = 0;
pub const SOURCE_ACCOUNT: u8 = 1;
pub const SOURCE_INLINE: u8 = 2;
pub const SOURCE_BOUND_INLINE: u8 = 3;
pub const SOURCE_BOUND_ACCOUNT: u8 = 4;
pub const RECORD_SEED: &str = "aspis-stark-record";
pub const RECORD_BYTES: usize = 1 + 32 + 32 + 8 + 32;

#[cfg(not(feature = "no-entrypoint"))]
solana_program::entrypoint!(process_instruction);

#[inline(always)]
fn mark() {
    #[cfg(feature = "cu-marks")]
    solana_program::log::sol_log_compute_units();
}

pub fn process_instruction(program_id: &Pubkey, accounts: &[AccountInfo], data: &[u8]) -> ProgramResult {
    match data.first() {
        Some(&TAG_CHECK) => process_check(program_id, accounts, data),
        Some(&TAG_DELEGATE) => process_delegate(program_id, accounts, data),
        _ => Err(ProgramError::InvalidInstructionData),
    }
}

fn process_delegate(program_id: &Pubkey, accounts: &[AccountInfo], data: &[u8]) -> ProgramResult {
    if data.len() != 33 {
        return Err(ProgramError::InvalidInstructionData);
    }
    let [record, owner] = accounts else {
        return Err(ProgramError::NotEnoughAccountKeys);
    };
    if !owner.is_signer {
        return Err(ProgramError::MissingRequiredSignature);
    }
    if record.owner != program_id || !record.is_writable || record.data_len() != RECORD_BYTES {
        return Err(ProgramError::InvalidAccountData);
    }
    let expected = Pubkey::create_with_seed(owner.key, RECORD_SEED, program_id).map_err(|_| ProgramError::InvalidSeeds)?;
    if record.key != &expected {
        return Err(ProgramError::InvalidSeeds);
    }
    let mut r = record.try_borrow_mut_data()?;
    r[73..105].copy_from_slice(&data[1..33]);
    Ok(())
}

fn process_check(program_id: &Pubkey, accounts: &[AccountInfo], data: &[u8]) -> ProgramResult {
    if data.len() < 34 {
        return Err(ProgramError::InvalidInstructionData);
    }
    let air_id: [u8; 32] = data[1..33].try_into().map_err(|_| ProgramError::InvalidInstructionData)?;
    let source = data[33];
    let rest = &data[34..];
    let (verifier, air, proof, record, authority, extra, extra2) = match accounts {
        [v, a, p, r, auth] => (v, a, p, r, auth, None, None),
        [v, a, p, r, auth, x] => (v, a, p, r, auth, Some(x), None),
        [v, a, p, r, auth, x, y] => (v, a, p, r, auth, Some(x), Some(y)),
        _ => return Err(ProgramError::NotEnoughAccountKeys),
    };
    if !authority.is_signer {
        return Err(ProgramError::MissingRequiredSignature);
    }
    if record.owner != program_id || !record.is_writable || record.data_len() != RECORD_BYTES {
        return Err(ProgramError::InvalidAccountData);
    }
    let owner_record = Pubkey::create_with_seed(authority.key, RECORD_SEED, program_id).map_err(|_| ProgramError::InvalidSeeds)?;
    let is_owner = record.key == &owner_record;
    if !is_owner {
        let r = record.try_borrow_data()?;
        let del = &r[73..105];
        if del == [0u8; 32] || del != authority.key.as_ref() {
            return Err(ProgramError::MissingRequiredSignature);
        }
    }

    mark();
    let account_data;
    let (public, bound_target): (&[u8], Option<[u8; 32]>) = match (source, extra, extra2) {
        (SOURCE_FIB, None, None) if rest.len() == 12 => (rest, None),
        (SOURCE_INLINE, None, None) => (rest, None),
        (SOURCE_ACCOUNT, Some(x), None) if rest.is_empty() => {
            if x.key == record.key {
                return Err(ProgramError::InvalidArgument);
            }
            account_data = x.try_borrow_data()?;
            (&account_data, None)
        }
        (SOURCE_BOUND_INLINE, recipient, None) => {
            let target = recipient.map_or(authority.key.to_bytes(), |r| r.key.to_bytes());
            (rest, Some(target))
        }
        (SOURCE_BOUND_ACCOUNT, Some(x), recipient) if rest.is_empty() => {
            if x.key == record.key {
                return Err(ProgramError::InvalidArgument);
            }
            account_data = x.try_borrow_data()?;
            let target = recipient.map_or(authority.key.to_bytes(), |r| r.key.to_bytes());
            (&account_data, Some(target))
        }
        _ => return Err(ProgramError::InvalidInstructionData),
    };
    if public.len() > MAX_PUBLIC_INPUT_BYTES {
        return Err(CpiError::PublicInputTooLarge.into());
    }
    mark();

    let public_hash = match bound_target {
        Some(expected_bound) => invoke_verify_trailing_bound_with_id(
            &STARK_VERIFIER,
            verifier,
            air,
            proof,
            &air_id,
            public,
            &expected_bound,
        )?,
        None => invoke_verify_with_id(&STARK_VERIFIER, verifier, air, proof, &air_id, public)?,
    };
    mark();

    // Act on the verified result.
    let mut r = record.try_borrow_mut_data()?;
    let count = u64::from_le_bytes(r[65..73].try_into().map_err(|_| ProgramError::InvalidAccountData)?)
        .checked_add(1)
        .ok_or(ProgramError::ArithmeticOverflow)?;
    r[0] = 1;
    r[1..33].copy_from_slice(&air_id);
    r[33..65].copy_from_slice(&public_hash);
    r[65..73].copy_from_slice(&count.to_le_bytes());
    if !is_owner {
        r[73..105].fill(0);
    }
    mark();
    Ok(())
}
