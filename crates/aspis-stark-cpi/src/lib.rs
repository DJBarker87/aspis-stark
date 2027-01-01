//! Calling the aspis-stark verifier from a Solana program.
//!
//! The verifier's `VERIFY` instruction takes two read-only accounts, the registered
//! AIR account and the proof account, and the public input as instruction data after
//! the tag byte `0x02`. It either fails (and with it the calling instruction) or
//! accepts and sets the return data to 73 bytes:
//!
//! ```text
//! "ASTKRES1" (8) ‖ AIR id (32) ‖ SHA-256(public input) (32) ‖ 0x01
//! ```
//!
//! A caller clears the return data, invokes `VERIFY`, and then requires that the
//! return data comes from the verifier program and equals those 73 bytes for the AIR
//! id and public input it expects ([`check_return_data`]). [`invoke_verify`] does all
//! three steps.
//!
//! Without the default `program` feature the crate has no dependencies and offers the
//! byte-level part: program ids as byte arrays, [`expected_result`] and
//! [`check_result`].

#![no_std]

#[cfg(feature = "program")]
extern crate alloc;

/// `VERIFY` instruction tag (first byte of the instruction data).
pub const TAG_VERIFY: u8 = 0x02;
/// `REGISTER_AIR` instruction tag.
pub const TAG_REGISTER_AIR: u8 = 0x01;
/// First seed of an AIR account address; the second is the AIR id.
pub const AIR_SEED: &[u8] = b"aspis-stark-air";
/// First eight bytes of the return data of an accepted `VERIFY`.
pub const RESULT_MAGIC: &[u8; 8] = b"ASTKRES1";
/// Length of the return data of an accepted `VERIFY`.
pub const RESULT_BYTES: usize = 73;
/// Last byte of the return data of an accepted `VERIFY`.
pub const VERDICT_ACCEPTED: u8 = 1;
/// Heap frame the verifier needs: the transaction must request 256 KiB.
pub const HEAP_BYTES: u32 = 256 * 1024;
/// Compute units the verifier leaves to the calling program within the 1,400,000 CU
/// transaction limit (registration refuses an AIR whose verify ceiling is above
/// `1,400,000 - CALLER_ALLOWANCE`).
pub const CALLER_ALLOWANCE: u32 = 10_000;

/// Program ids of the Solana devnet deployment, as byte arrays.
pub mod devnet {
    /// The aspis-stark verifier, `JYaNbM9tdQzw4bqKbfzGwu943L3FWRNGmGjhduCLn1x`.
    pub const VERIFIER: [u8; 32] = [
        4, 126, 147, 126, 227, 170, 129, 2, 162, 111, 81, 173, 243, 243, 250, 166, 158, 156, 252, 163, 142, 125, 131, 199, 85, 8, 233, 76,
        27, 93, 225, 179,
    ];
    /// The example caller, `5K3Gd8LNFLbBA2jEDhUB79utZPdwXkimE2Sa8375jEK`.
    pub const EXAMPLE_CALLER: [u8; 32] = [
        1, 26, 184, 91, 59, 165, 176, 14, 27, 255, 97, 158, 73, 76, 147, 47, 43, 169, 32, 217, 212, 252, 91, 7, 243, 30, 250, 215, 132, 3,
        234, 108,
    ];
    /// The staging (upload) program, `6PYiup2nQ8CoYtRSYwzev4YX2t1n9ZY3wXEC7VYZx7Kk`.
    pub const UPLOAD: [u8; 32] = [
        80, 17, 20, 207, 13, 94, 186, 27, 93, 178, 60, 136, 121, 121, 22, 24, 52, 221, 91, 188, 187, 219, 228, 200, 84, 100, 249, 74, 125,
        61, 165, 15,
    ];
}

/// Why the return data after a `VERIFY` call is not the expected acceptance.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[repr(u32)]
pub enum Error {
    /// No return data was set: the verifier was not called, or something cleared it.
    NoReturnData = 1,
    /// The return data was set by a program other than the verifier.
    WrongProgram = 2,
    /// The return data does not have the 73-byte result layout.
    Malformed = 3,
    /// The verifier accepted a proof for a different AIR.
    WrongAir = 4,
    /// The verifier accepted a proof for a different public input.
    WrongPublicInput = 5,
}

impl Error {
    /// `ProgramError::Custom` code used by [`invoke_verify`]: `0x5354_4b00 + self as u32`.
    pub const fn code(self) -> u32 {
        ERROR_BASE + self as u32
    }
}

/// Base of the custom error codes of [`Error::code`] (`"STK\0"`).
pub const ERROR_BASE: u32 = 0x5354_4b00;

impl core::fmt::Display for Error {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.write_str(match self {
            Error::NoReturnData => "the verifier set no return data",
            Error::WrongProgram => "the return data was not set by the aspis-stark verifier",
            Error::Malformed => "the return data is not a 73-byte aspis-stark result",
            Error::WrongAir => "the verifier accepted a proof for a different AIR",
            Error::WrongPublicInput => "the verifier accepted a proof for a different public input",
        })
    }
}

/// The return data of an accepted `VERIFY` for `air_id` and the public input whose
/// SHA-256 is `public_hash`.
pub fn expected_result(air_id: &[u8; 32], public_hash: &[u8; 32]) -> [u8; RESULT_BYTES] {
    let mut r = [0u8; RESULT_BYTES];
    r[..8].copy_from_slice(RESULT_MAGIC);
    r[8..40].copy_from_slice(air_id);
    r[40..72].copy_from_slice(public_hash);
    r[72] = VERDICT_ACCEPTED;
    r
}

/// Checks return data `data`, set by program `returning_program`, against an accepted
/// `VERIFY` of verifier `verifier` for `air_id` and the public input whose SHA-256 is
/// `public_hash`.
pub fn check_result(returning_program: &[u8; 32], data: &[u8], verifier: &[u8; 32], air_id: &[u8; 32], public_hash: &[u8; 32]) -> Result<(), Error> {
    if returning_program != verifier {
        return Err(Error::WrongProgram);
    }
    if data.len() != RESULT_BYTES || &data[..8] != RESULT_MAGIC || data[72] != VERDICT_ACCEPTED {
        return Err(Error::Malformed);
    }
    if &data[8..40] != air_id {
        return Err(Error::WrongAir);
    }
    if &data[40..72] != public_hash {
        return Err(Error::WrongPublicInput);
    }
    Ok(())
}

#[cfg(feature = "program")]
pub use program::*;

#[cfg(feature = "program")]
mod program {
    use super::*;
    use alloc::vec::Vec;
    use solana_program::{
        account_info::AccountInfo,
        hash::hashv,
        instruction::{AccountMeta, Instruction},
        program::{get_return_data, invoke, set_return_data},
        program_error::ProgramError,
        pubkey::Pubkey,
    };

    /// The verifier on Solana devnet.
    pub const ID: Pubkey = Pubkey::new_from_array(devnet::VERIFIER);
    /// The example caller on Solana devnet.
    pub const EXAMPLE_CALLER_ID: Pubkey = Pubkey::new_from_array(devnet::EXAMPLE_CALLER);
    /// The staging (upload) program on Solana devnet.
    pub const UPLOAD_ID: Pubkey = Pubkey::new_from_array(devnet::UPLOAD);

    impl From<Error> for ProgramError {
        fn from(e: Error) -> ProgramError {
            ProgramError::Custom(e.code())
        }
    }

    /// The `VERIFY` instruction of verifier [`ID`].
    pub fn verify_instruction(air: &Pubkey, proof: &Pubkey, public_inputs: &[u8]) -> Instruction {
        verify_instruction_with_id(&ID, air, proof, public_inputs)
    }

    /// The `VERIFY` instruction of the verifier deployed at `verifier`.
    pub fn verify_instruction_with_id(verifier: &Pubkey, air: &Pubkey, proof: &Pubkey, public_inputs: &[u8]) -> Instruction {
        let mut data = Vec::with_capacity(1 + public_inputs.len());
        data.push(TAG_VERIFY);
        data.extend_from_slice(public_inputs);
        Instruction {
            program_id: *verifier,
            accounts: alloc::vec![AccountMeta::new_readonly(*air, false), AccountMeta::new_readonly(*proof, false)],
            data,
        }
    }

    /// The AIR account address of `air_id` under verifier `verifier` and its bump.
    /// Costs a program-address search; a program that knows its AIR account stores the
    /// address instead (the verifier checks it).
    pub fn air_address_with_id(verifier: &Pubkey, air_id: &[u8; 32]) -> (Pubkey, u8) {
        Pubkey::find_program_address(&[AIR_SEED, air_id], verifier)
    }

    /// The AIR account address of `air_id` under verifier [`ID`] and its bump.
    pub fn air_address(air_id: &[u8; 32]) -> (Pubkey, u8) {
        air_address_with_id(&ID, air_id)
    }

    /// After a `VERIFY` call to [`ID`]: requires the current return data to be the
    /// acceptance of `public_inputs` under `expected_air_id`. Returns SHA-256 of the
    /// public input.
    pub fn check_return_data(expected_air_id: &[u8; 32], public_inputs: &[u8]) -> Result<[u8; 32], Error> {
        check_return_data_with_id(&ID, expected_air_id, public_inputs)
    }

    /// [`check_return_data`] for the verifier deployed at `verifier`.
    pub fn check_return_data_with_id(verifier: &Pubkey, expected_air_id: &[u8; 32], public_inputs: &[u8]) -> Result<[u8; 32], Error> {
        let (who, data) = get_return_data().ok_or(Error::NoReturnData)?;
        let public_hash = hashv(&[public_inputs]).to_bytes();
        check_result(&who.to_bytes(), &data, &verifier.to_bytes(), expected_air_id, &public_hash)?;
        Ok(public_hash)
    }

    /// Clears the return data, calls `VERIFY` on `verifier_program` (which must be the
    /// executable account at `verifier_id`) with the AIR and proof accounts, and
    /// checks the return data. On `Ok` the proof was accepted for `expected_air_id` and
    /// `public_inputs`; the value is SHA-256 of the public input.
    pub fn invoke_verify_with_id<'a>(
        verifier_id: &Pubkey,
        verifier_program: &AccountInfo<'a>,
        air: &AccountInfo<'a>,
        proof: &AccountInfo<'a>,
        expected_air_id: &[u8; 32],
        public_inputs: &[u8],
    ) -> Result<[u8; 32], ProgramError> {
        if verifier_program.key != verifier_id || !verifier_program.executable {
            return Err(ProgramError::IncorrectProgramId);
        }
        let ix = verify_instruction_with_id(verifier_id, air.key, proof.key, public_inputs);
        // No stale return data can pass for the verifier's.
        set_return_data(&[]);
        invoke(&ix, &[air.clone(), proof.clone(), verifier_program.clone()])?;
        Ok(check_return_data_with_id(verifier_id, expected_air_id, public_inputs)?)
    }

    /// [`invoke_verify_with_id`] for verifier [`ID`].
    pub fn invoke_verify<'a>(
        verifier_program: &AccountInfo<'a>,
        air: &AccountInfo<'a>,
        proof: &AccountInfo<'a>,
        expected_air_id: &[u8; 32],
        public_inputs: &[u8],
    ) -> Result<[u8; 32], ProgramError> {
        invoke_verify_with_id(&ID, verifier_program, air, proof, expected_air_id, public_inputs)
    }
}

#[cfg(all(test, feature = "program"))]
mod tests {
    use super::*;
    use solana_program::{pubkey, pubkey::Pubkey};

    #[test]
    fn ids_match_base58() {
        assert_eq!(ID, pubkey!("JYaNbM9tdQzw4bqKbfzGwu943L3FWRNGmGjhduCLn1x"));
        assert_eq!(EXAMPLE_CALLER_ID, pubkey!("5K3Gd8LNFLbBA2jEDhUB79utZPdwXkimE2Sa8375jEK"));
        assert_eq!(UPLOAD_ID, pubkey!("6PYiup2nQ8CoYtRSYwzev4YX2t1n9ZY3wXEC7VYZx7Kk"));
    }

    #[test]
    fn result_check() {
        let air = [7u8; 32];
        let ph = [9u8; 32];
        let v = devnet::VERIFIER;
        let r = expected_result(&air, &ph);
        assert_eq!(check_result(&v, &r, &v, &air, &ph), Ok(()));
        assert_eq!(check_result(&[1; 32], &r, &v, &air, &ph), Err(Error::WrongProgram));
        assert_eq!(check_result(&v, &r[..72], &v, &air, &ph), Err(Error::Malformed));
        let mut bad = r;
        bad[72] = 0;
        assert_eq!(check_result(&v, &bad, &v, &air, &ph), Err(Error::Malformed));
        bad = r;
        bad[0] ^= 1;
        assert_eq!(check_result(&v, &bad, &v, &air, &ph), Err(Error::Malformed));
        assert_eq!(check_result(&v, &r, &v, &[8; 32], &ph), Err(Error::WrongAir));
        assert_eq!(check_result(&v, &r, &v, &air, &[8; 32]), Err(Error::WrongPublicInput));
    }

    #[test]
    fn instruction_layout() {
        let a = Pubkey::new_from_array([1; 32]);
        let p = Pubkey::new_from_array([2; 32]);
        let ix = verify_instruction(&a, &p, &[5, 6]);
        assert_eq!(ix.program_id, ID);
        assert_eq!(ix.data, [TAG_VERIFY, 5, 6]);
        assert!(ix.accounts.iter().all(|m| !m.is_signer && !m.is_writable));
        assert_eq!(ix.accounts[0].pubkey, a);
        assert_eq!(ix.accounts[1].pubkey, p);
    }
}
