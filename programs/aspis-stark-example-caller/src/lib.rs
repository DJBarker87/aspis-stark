//! Template for a program that accepts an aspis-stark proof, written with the
//! `aspis-stark-cpi` crate.
//!
//! One instruction, `CHECK = 0x01`:
//!
//! * accounts `[verifier program, AIR account, proof account, record (writable,
//!   owned by this program, RECORD_BYTES long)]` and, for `SOURCE_ACCOUNT`, a fifth
//!   read-only account whose whole data is the public input;
//! * data `[0x01] ‖ air_id (32) ‖ source (1) ‖ rest`, where `source` is
//!   - `SOURCE_FIB`: the rest is `a0, b0, b_last` as three `u32`, from which this
//!     program builds the 12-byte public input of the Fibonacci AIR;
//!   - `SOURCE_ACCOUNT`: the rest is empty and the public input is the whole data of
//!     the fifth account;
//!   - `SOURCE_INLINE`: the rest is the public input.
//!
//! The program builds the public input and calls
//! [`aspis_stark_cpi::invoke_verify_with_id`], which clears the return data, calls
//! `VERIFY` by CPI with the AIR and proof accounts, and requires the return data to
//! come from the verifier and to equal `ASTKRES1 ‖ air_id ‖ SHA-256(public input) ‖
//! 0x01` exactly. A rejected proof fails the CPI and with it this instruction. On
//! acceptance it acts on the result by writing `[1] ‖ air_id ‖ SHA-256(public input)
//! ‖ count (u64)` to the record account, incrementing the count.
//!
//! A production caller fixes the AIR id it accepts (a constant, or a field of its own
//! configuration account) instead of reading it from instruction data, and derives
//! the public input from its own state; the verifier binds the AIR id and the public
//! input into the proof's transcript, and the return data tells the caller which
//! AIR and which public input were verified.

#![allow(unexpected_cfgs)]

use aspis_stark_cpi::invoke_verify_with_id;
use solana_program::{account_info::AccountInfo, entrypoint::ProgramResult, program_error::ProgramError, pubkey::Pubkey};

/// The verifier this program accepts results from: the devnet deployment
/// ([`aspis_stark_cpi::ID`]), or `[0x53; 32]` in the test-harness build.
#[cfg(not(feature = "harness-ids"))]
pub const STARK_VERIFIER: Pubkey = aspis_stark_cpi::ID;
#[cfg(feature = "harness-ids")]
pub const STARK_VERIFIER: Pubkey = Pubkey::new_from_array([0x53; 32]);

pub const TAG_CHECK: u8 = 0x01;
pub const SOURCE_FIB: u8 = 0;
pub const SOURCE_ACCOUNT: u8 = 1;
pub const SOURCE_INLINE: u8 = 2;
pub const RECORD_BYTES: usize = 1 + 32 + 32 + 8;

#[cfg(not(feature = "no-entrypoint"))]
solana_program::entrypoint!(process_instruction);

#[inline(always)]
fn mark() {
    #[cfg(feature = "cu-marks")]
    solana_program::log::sol_log_compute_units();
}

pub fn process_instruction(program_id: &Pubkey, accounts: &[AccountInfo], data: &[u8]) -> ProgramResult {
    if data.len() < 34 || data[0] != TAG_CHECK {
        return Err(ProgramError::InvalidInstructionData);
    }
    let air_id: [u8; 32] = data[1..33].try_into().map_err(|_| ProgramError::InvalidInstructionData)?;
    let source = data[33];
    let rest = &data[34..];
    let (verifier, air, proof, record, extra) = match accounts {
        [v, a, p, r] => (v, a, p, r, None),
        [v, a, p, r, x] => (v, a, p, r, Some(x)),
        _ => return Err(ProgramError::NotEnoughAccountKeys),
    };
    if record.owner != program_id || !record.is_writable || record.data_len() != RECORD_BYTES {
        return Err(ProgramError::InvalidAccountData);
    }

    mark();
    let account_data;
    let public: &[u8] = match (source, extra) {
        (SOURCE_FIB, None) if rest.len() == 12 => rest,
        (SOURCE_INLINE, None) => rest,
        (SOURCE_ACCOUNT, Some(x)) if rest.is_empty() => {
            account_data = x.try_borrow_data()?;
            &account_data
        }
        _ => return Err(ProgramError::InvalidInstructionData),
    };
    mark();

    let public_hash = invoke_verify_with_id(&STARK_VERIFIER, verifier, air, proof, &air_id, public)?;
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
    mark();
    Ok(())
}
