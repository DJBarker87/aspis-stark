//! solmath-stark verifier program.
//!
//! Two instructions (first data byte):
//!
//! * `REGISTER_AIR = 0x01`, accounts `[payer (signer, writable), air (writable),
//!   description (read-only, any owner), system program]`, data `[0x01]`. The
//!   description account holds the AIR description bytes (AIR-FORMAT.md) and
//!   nothing else. The AIR account is the program-derived address
//!   `[AIR_SEED, SHA-256(description)]` with the canonical bump. See
//!   [`process_register`] for the steps and for why a partly built account can
//!   never be used.
//! * `VERIFY = 0x02`, accounts `[air (read-only), proof (read-only, any owner)]`,
//!   data `[0x02] ‖ public input`. Verifies the proof (the whole data of the proof
//!   account) against the registered AIR and, on acceptance, sets the return data
//!   to [`layout::result_bytes`]`(air_id, SHA-256(public input))`. Any rejection is
//!   an instruction error, so a caller that continues after the CPI knows the proof
//!   was accepted, and it authenticates the return data exactly as the Aspis Pool
//!   authenticates the V2 verifier's.
//!
//! A registered AIR account is immutable: the program is its owner, so only this
//! program can change its data or debit its lamports, and no instruction of this
//! program writes to an account whose state byte is `REGISTERED` or closes any
//! account. A deployment is immutable (no upgrade authority), so the code that
//! enforces this cannot change.

#![allow(unexpected_cfgs)]

pub mod ceiling;
pub mod layout;

use solmath_stark::field::F;
use solmath_stark::{AirBinding, Config, ConstraintEvaluator, EvalError, FlatEvaluator};
use solmath_stark_air::interface::{evaluate_flat, evaluate_pieces};
use solmath_stark_air::Air;
use layout::*;
use solana_program::{
    account_info::AccountInfo,
    entrypoint::ProgramResult,
    hash::hashv,
    program::{invoke, invoke_signed, set_return_data},
    program_error::ProgramError,
    pubkey::Pubkey,
    rent::Rent,
    system_instruction, system_program,
    sysvar::Sysvar,
};

#[cfg(all(target_os = "solana", not(feature = "no-entrypoint")))]
#[global_allocator]
static ALLOCATOR: solana_program::entrypoint::BumpAllocator = solana_program::entrypoint::BumpAllocator {
    start: solana_program::entrypoint::HEAP_START_ADDRESS as usize,
    len: HEAP_BYTES,
};

#[cfg(not(feature = "no-entrypoint"))]
solana_program::entrypoint!(process_instruction);

/// SHA-256 through the Solana syscall (the digest backend of the V2 verifier program).
#[derive(Clone, Copy)]
pub struct SolanaDigest;

impl solmath_stark::Digest32 for SolanaDigest {
    #[inline(always)]
    fn digest(&self, parts: &[&[u8]]) -> [u8; 32] {
        hashv(parts).to_bytes()
    }
    #[inline(always)]
    fn digest_into(&self, parts: &[&[u8]], out: &mut [u8; 32]) {
        #[cfg(target_os = "solana")]
        #[allow(deprecated)]
        unsafe {
            solana_program::syscalls::sol_sha256(parts as *const _ as *const u8, parts.len() as u64, out.as_mut_ptr());
        }
        #[cfg(not(target_os = "solana"))]
        {
            *out = hashv(parts).to_bytes();
        }
    }
}

/// The AIR interpreter as the core's constraint evaluator.
pub struct AirEvaluator<'a> {
    pub air: Air<'a>,
}

impl ConstraintEvaluator for AirEvaluator<'_> {
    #[inline(never)]
    fn evaluate(&self, _cfg: &Config, public: &[&[u8]], claims: &[F], point: &[F], challenges: &[F]) -> Result<F, EvalError> {
        evaluate_pieces(&self.air, public, claims, point, challenges).map_err(|_| EvalError)
    }
}

impl FlatEvaluator for AirEvaluator<'_> {
    #[inline(never)]
    fn evaluate_flat(&self, public: &[u8], claims: &[F], point: &[F], challenges: &[F]) -> Result<F, EvalError> {
        evaluate_flat(&self.air, public, claims, point, challenges).map_err(|_| EvalError)
    }
}

/// The verifier `Config` of a registered description (delegates to
/// [`solmath_stark_air::stark_config`] with `AirBinding::Hash(air_id)`).
#[inline(always)]
pub fn config_of<'a>(air: &Air<'a>, air_id: [u8; 32]) -> Config<'a> {
    solmath_stark_air::stark_config(air, AirBinding::Hash(air_id))
}

/// Program entrypoint.
pub fn process_instruction(program_id: &Pubkey, accounts: &[AccountInfo], data: &[u8]) -> ProgramResult {
    match data.first() {
        Some(&TAG_REGISTER_AIR) if data.len() == 1 => process_register(program_id, accounts),
        Some(&TAG_VERIFY) => process_verify(program_id, accounts, &data[1..]),
        _ => Err(ProgramError::InvalidInstructionData),
    }
}

fn err(e: StarkProgramError) -> ProgramError {
    ProgramError::Custom(e as u32)
}

/// `REGISTER_AIR`.
///
/// 1. The description is the whole data of the description account; its framing
///    length field must equal the account length.
/// 2. If the AIR account does not exist, the program derives the canonical address
///    from `SHA-256(description)` (`find_program_address`), requires the AIR account
///    to be at it, creates it owned by this program with rent for its final size
///    paid by the payer, and writes the header with state `ALLOCATING`, the AIR id
///    and the bump. An instruction can grow an account by at most 10,240 bytes, so
///    a description longer than `MAX_INLINE_DESCRIPTION` needs further
///    `REGISTER_AIR` instructions, each growing the account by up to 10,240 bytes;
///    the client puts them in the same transaction.
/// 3. When the account has its final length, the same instruction copies the
///    description, requires `SHA-256(description)` to equal the AIR id in the
///    header, runs `solmath_stark_air::register` (format rules 1 to 13, scope rules
///    S1 to S7, rule 14 `config_ok128`), computes the verify ceiling
///    ([`ceiling::verify_ceiling`]) and requires it to be at most
///    `MAX_VERIFY_CEILING`, and only then sets the state to `REGISTERED`.
///
/// Validation happens inside one instruction, so there is no half-validated
/// state. A partly grown account (`ALLOCATING`) holds zeros after its header and is
/// refused by `VERIFY`; anyone can complete it with the description whose hash is
/// its address, and nothing else can be written into it. A `REGISTERED` account is
/// never written again: a repeated `REGISTER_AIR` with the same description returns
/// success without writing, and with any other description the address check fails.
pub fn process_register(program_id: &Pubkey, accounts: &[AccountInfo]) -> ProgramResult {
    let [payer, air_acc, desc_acc, system] = accounts else {
        return Err(ProgramError::NotEnoughAccountKeys);
    };
    if !payer.is_signer || !payer.is_writable {
        return Err(ProgramError::MissingRequiredSignature);
    }
    if !air_acc.is_writable || air_acc.key == desc_acc.key || air_acc.key == payer.key {
        return Err(ProgramError::InvalidArgument);
    }
    if system.key != &system_program::ID {
        return Err(ProgramError::IncorrectProgramId);
    }
    let desc = desc_acc.try_borrow_data()?;
    if desc.len() < 16 || desc.len() > MAX_DESCRIPTION || u32::from_le_bytes([desc[12], desc[13], desc[14], desc[15]]) as usize != desc.len() {
        return Err(err(StarkProgramError::DescriptionLength));
    }
    let total = AIR_HEADER + desc.len();

    if air_acc.owner == program_id {
        // An existing account of this program at a caller-chosen key: it must be an AIR
        // account whose address is derived from its own header.
        let (state, air_id) = {
            let d = air_acc.try_borrow_data()?;
            let h = read_header(&d).ok_or(err(StarkProgramError::AirHeader))?;
            let expect = Pubkey::create_program_address(&[AIR_SEED, &h.air_id, &[h.bump]], program_id)
                .map_err(|_| err(StarkProgramError::AirAddress))?;
            if &expect != air_acc.key || h.desc_len as usize != desc.len() {
                return Err(err(StarkProgramError::AirAddress));
            }
            (h.state, h.air_id)
        };
        if state == STATE_REGISTERED {
            // Idempotent: the same description names the same account, which is left as it is.
            if hashv(&[&desc]).to_bytes() != air_id {
                return Err(err(StarkProgramError::AirAddress));
            }
            return Ok(());
        }
        if state != STATE_ALLOCATING {
            return Err(err(StarkProgramError::AirHeader));
        }
        let len = air_acc.data_len();
        if len < total {
            let grow = core::cmp::min(total - len, GROWTH_PER_INSTRUCTION);
            air_acc.resize(len + grow)?;
            if len + grow < total {
                return Ok(());
            }
        }
        drop(desc);
        return finalise(air_acc, desc_acc, &air_id);
    }

    // A new AIR account.
    let air_id = hashv(&[&desc]).to_bytes();
    let (expect, bump) = Pubkey::find_program_address(&[AIR_SEED, &air_id], program_id);
    if &expect != air_acc.key {
        return Err(err(StarkProgramError::AirAddress));
    }
    if air_acc.owner != &system_program::ID || air_acc.data_len() != 0 {
        return Err(err(StarkProgramError::AirAddress));
    }
    let first = core::cmp::min(total, GROWTH_PER_INSTRUCTION);
    let rent = Rent::get()?.minimum_balance(total);
    let seeds: &[&[u8]] = &[AIR_SEED, &air_id, &[bump]];
    let have = air_acc.lamports();
    if have == 0 {
        invoke_signed(
            &system_instruction::create_account(payer.key, air_acc.key, rent, first as u64, program_id),
            &[payer.clone(), air_acc.clone(), system.clone()],
            &[seeds],
        )?;
    } else {
        // Lamports sent to the address beforehand: top up, allocate and assign.
        if let Some(top_up) = rent.checked_sub(have).filter(|&t| t > 0) {
            invoke(
                &system_instruction::transfer(payer.key, air_acc.key, top_up),
                &[payer.clone(), air_acc.clone(), system.clone()],
            )?;
        }
        invoke_signed(&system_instruction::allocate(air_acc.key, first as u64), &[air_acc.clone(), system.clone()], &[seeds])?;
        invoke_signed(&system_instruction::assign(air_acc.key, program_id), &[air_acc.clone(), system.clone()], &[seeds])?;
    }
    {
        let mut d = air_acc.try_borrow_mut_data()?;
        write_header(&mut d, &Header { state: STATE_ALLOCATING, bump, desc_len: desc.len() as u32, ceiling: 0, air_id });
    }
    if first < total {
        return Ok(());
    }
    drop(desc);
    finalise(air_acc, desc_acc, &air_id)
}

/// Copy, validate, compute the ceiling, then mark `REGISTERED`.
#[inline(never)]
fn finalise(air_acc: &AccountInfo, desc_acc: &AccountInfo, air_id: &[u8; 32]) -> ProgramResult {
    let desc = desc_acc.try_borrow_data()?;
    if hashv(&[&desc]).to_bytes() != *air_id {
        return Err(err(StarkProgramError::AirAddress));
    }
    let info = solmath_stark_air::register(&desc).map_err(|e| ProgramError::Custom(ERR_REGISTER_BASE + e as u32))?;
    let air = solmath_stark_air::view(&desc).map_err(|e| ProgramError::Custom(ERR_REGISTER_BASE + e as u32))?;
    let meta = solmath_stark_air::interface::stark_config_meta(&air, AirBinding::Hash(*air_id));
    meta.validate().map_err(|_| err(StarkProgramError::Config))?;
    let ceil = ceiling::verify_ceiling_meta(&meta, info.cu_ceiling + ceiling::mask_cost(&air), desc.len(), solmath_stark_air::air::public_buffer_len(&air));
    // The `calibrate` build (measurement only, never deployed) records the ceiling but
    // does not enforce the maximum, so that the ceiling coefficients can be fitted.
    if ceil > MAX_VERIFY_CEILING && !cfg!(feature = "calibrate") {
        return Err(err(StarkProgramError::CeilingTooLarge));
    }
    let mut d = air_acc.try_borrow_mut_data()?;
    d[AIR_HEADER..AIR_HEADER + desc.len()].copy_from_slice(&desc);
    d[OFF_CEILING..OFF_CEILING + 8].copy_from_slice(&ceil.to_le_bytes());
    d[OFF_STATE] = STATE_REGISTERED;
    heap_report();
    Ok(())
}

/// `VERIFY`.
pub fn process_verify(program_id: &Pubkey, accounts: &[AccountInfo], public: &[u8]) -> ProgramResult {
    let [air_acc, proof_acc] = accounts else {
        return Err(ProgramError::NotEnoughAccountKeys);
    };
    if air_acc.owner != program_id {
        return Err(err(StarkProgramError::AirOwner));
    }
    let data = air_acc.try_borrow_data()?;
    let h = read_header(&data).ok_or(err(StarkProgramError::AirHeader))?;
    if h.state != STATE_REGISTERED || data.len() != AIR_HEADER + h.desc_len as usize {
        return Err(err(StarkProgramError::NotRegistered));
    }
    let expect = Pubkey::create_program_address(&[AIR_SEED, &h.air_id, &[h.bump]], program_id)
        .map_err(|_| err(StarkProgramError::AirAddress))?;
    if &expect != air_acc.key {
        return Err(err(StarkProgramError::AirAddress));
    }
    let desc = &data[AIR_HEADER..];
    // The description passed `register` when the account was registered.
    let air = solmath_stark_air::view(desc).map_err(|_| err(StarkProgramError::AirHeader))?;
    let meta = solmath_stark_air::interface::stark_config_meta(&air, AirBinding::Hash(h.air_id));
    let (seed_domain, opening_domain) = solmath_stark_air::interface::air_domains(&air);
    let proof = proof_acc.try_borrow_data()?;
    solmath_stark::verify_flat(
        &meta,
        seed_domain,
        opening_domain,
        public,
        &proof,
        &AirEvaluator { air },
        &air.weights(),
        SolanaDigest,
    )
    .map_err(|e| ProgramError::Custom(ERR_VERIFY_BASE + core_error_code(e)))?;
    let pub_hash = hashv(&[public]).to_bytes();
    set_return_data(&result_bytes(&h.air_id, &pub_hash));
    heap_report();
    Ok(())
}

fn core_error_code(e: solmath_stark::Error) -> u32 {
    use solmath_stark::Error::*;
    match e {
        Parse => 0,
        Semantic => 1,
        Transcript => 2,
        Relation => 3,
        Merkle => 4,
        Query => 5,
        Allocation => 6,
        Config => 7,
    }
}

#[inline(always)]
fn heap_report() {
    #[cfg(all(feature = "heap-report", target_os = "solana"))]
    unsafe {
        // The bump allocator stores its cursor in the first word of the heap and
        // allocates downwards from the top.
        let cursor = *(solana_program::entrypoint::HEAP_START_ADDRESS as *const usize);
        let used = solana_program::entrypoint::HEAP_START_ADDRESS as usize + HEAP_BYTES - cursor + core::mem::size_of::<usize>();
        solana_program::msg!("solmath-stark:heap-high-water {}", used);
    }
}
