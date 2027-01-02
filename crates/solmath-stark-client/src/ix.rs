//! Instruction builders for the verifier, the example caller, the staging program and
//! the system program.

use crate::Programs;
use solmath_stark_verifier::layout::{AIR_SEED, TAG_REGISTER_AIR, TAG_VERIFY};
use solana_address::Address;
use solana_instruction::{AccountMeta, Instruction};

/// The system program.
pub const SYSTEM_PROGRAM: Address = Address::new_from_array([0; 32]);

/// Staging program instruction tags (`programs/aspis-upload`).
pub const UPLOAD_WRITE: u8 = 0x01;
pub const UPLOAD_CLOSE: u8 = 0x02;

/// Example caller: `CHECK` and `DELEGATE` tags, public-input sources and record size.
pub const CALLER_CHECK: u8 = 0x01;
pub const CALLER_DELEGATE: u8 = 0x02;
pub const SOURCE_ACCOUNT: u8 = 1;
pub const SOURCE_INLINE: u8 = 2;
pub const RECORD_BYTES: usize = 105;
/// Seed of the payer's record account of the example caller.
pub const RECORD_SEED: &str = "aspis-stark-record";

/// AIR account address of `air_id` under `verifier`, and its bump.
pub fn air_address(verifier: &Address, air_id: &[u8; 32]) -> (Address, u8) {
    Address::find_program_address(&[AIR_SEED, air_id], verifier)
}

/// `create_with_seed(base, seed, owner)`.
pub fn with_seed(base: &Address, seed: &str, owner: &Address) -> Address {
    Address::create_with_seed(base, seed, owner).expect("seed of at most 32 bytes")
}

/// System program `CreateAccountWithSeed` with `base = payer`.
pub fn create_with_seed(payer: &Address, seed: &str, lamports: u64, space: u64, owner: &Address) -> Instruction {
    let key = with_seed(payer, seed, owner);
    let mut d = Vec::with_capacity(4 + 32 + 8 + seed.len() + 24 + 32);
    d.extend_from_slice(&3u32.to_le_bytes());
    d.extend_from_slice(payer.as_ref());
    d.extend_from_slice(&(seed.len() as u64).to_le_bytes());
    d.extend_from_slice(seed.as_bytes());
    d.extend_from_slice(&lamports.to_le_bytes());
    d.extend_from_slice(&space.to_le_bytes());
    d.extend_from_slice(owner.as_ref());
    Instruction {
        program_id: SYSTEM_PROGRAM,
        accounts: vec![AccountMeta::new(*payer, true), AccountMeta::new(key, false), AccountMeta::new_readonly(*payer, true)],
        data: d,
    }
}

/// Staging `WRITE` of `bytes` at `offset` into the account `(payer, seed)`.
pub fn upload_write(programs: &Programs, payer: &Address, seed: &str, offset: u32, bytes: &[u8]) -> Instruction {
    let key = with_seed(payer, seed, &programs.upload);
    let mut w = Vec::with_capacity(6 + seed.len() + bytes.len());
    w.push(UPLOAD_WRITE);
    w.push(seed.len() as u8);
    w.extend_from_slice(seed.as_bytes());
    w.extend_from_slice(&offset.to_le_bytes());
    w.extend_from_slice(bytes);
    Instruction { program_id: programs.upload, accounts: vec![AccountMeta::new(key, false), AccountMeta::new_readonly(*payer, true)], data: w }
}

/// Staging `CLOSE` of the account `(payer, seed)`, refunding its lamports to the payer.
pub fn upload_close(programs: &Programs, payer: &Address, seed: &str) -> Instruction {
    let key = with_seed(payer, seed, &programs.upload);
    let mut w = vec![UPLOAD_CLOSE, seed.len() as u8];
    w.extend_from_slice(seed.as_bytes());
    Instruction { program_id: programs.upload, accounts: vec![AccountMeta::new(key, false), AccountMeta::new(*payer, true)], data: w }
}

/// One `REGISTER_AIR` instruction (a description longer than one instruction's account
/// growth needs several identical ones in one transaction).
pub fn register_air(programs: &Programs, payer: &Address, air: &Address, description_account: &Address) -> Instruction {
    Instruction {
        program_id: programs.verifier,
        accounts: vec![
            AccountMeta::new(*payer, true),
            AccountMeta::new(*air, false),
            AccountMeta::new_readonly(*description_account, false),
            AccountMeta::new_readonly(SYSTEM_PROGRAM, false),
        ],
        data: vec![TAG_REGISTER_AIR],
    }
}

/// The verifier's `VERIFY` instruction: accounts `[AIR account, proof account]`, data
/// `[0x02] ‖ public input`. A third-party program passes the same accounts and data
/// to its CPI (see the `solmath-stark-cpi` crate).
pub fn verify(programs: &Programs, air: &Address, proof: &Address, public_inputs: &[u8]) -> Instruction {
    let mut data = Vec::with_capacity(1 + public_inputs.len());
    data.push(TAG_VERIFY);
    data.extend_from_slice(public_inputs);
    Instruction { program_id: programs.verifier, accounts: vec![AccountMeta::new_readonly(*air, false), AccountMeta::new_readonly(*proof, false)], data }
}

/// Where the example caller reads the public input from.
#[derive(Clone, Copy, Debug)]
pub enum PublicSource<'a> {
    /// In the instruction data.
    Inline(&'a [u8]),
    /// The whole data of a staging account.
    Account(Address),
}

/// The example caller's `CHECK` instruction. `authority` must sign and either own `record`
/// (`create_with_seed(authority, RECORD_SEED, programs.caller) == record`) or equal its
/// single-use delegate stored via [`caller_delegate`].
pub fn caller_check(
    programs: &Programs,
    air_id: &[u8; 32],
    air: &Address,
    proof: &Address,
    record: &Address,
    authority: &Address,
    public: PublicSource<'_>,
) -> Instruction {
    let mut data = Vec::with_capacity(34 + 64);
    data.push(CALLER_CHECK);
    data.extend_from_slice(air_id);
    let mut accounts = vec![
        AccountMeta::new_readonly(programs.verifier, false),
        AccountMeta::new_readonly(*air, false),
        AccountMeta::new_readonly(*proof, false),
        AccountMeta::new(*record, false),
        AccountMeta::new_readonly(*authority, true),
    ];
    match public {
        PublicSource::Inline(p) => {
            data.push(SOURCE_INLINE);
            data.extend_from_slice(p);
        }
        PublicSource::Account(a) => {
            data.push(SOURCE_ACCOUNT);
            accounts.push(AccountMeta::new_readonly(a, false));
        }
    }
    Instruction { program_id: programs.caller, accounts, data }
}

/// The example caller's `DELEGATE` instruction: authorizes `delegate` (or clears delegation
/// when `[0; 32]`) to invoke `CHECK` once against `owner`'s record account.
pub fn caller_delegate(programs: &Programs, record: &Address, owner: &Address, delegate: &Address) -> Instruction {
    let mut data = Vec::with_capacity(33);
    data.push(CALLER_DELEGATE);
    data.extend_from_slice(delegate.as_ref());
    Instruction {
        program_id: programs.caller,
        accounts: vec![AccountMeta::new(*record, false), AccountMeta::new_readonly(*owner, true)],
        data,
    }
}

/// `ComputeBudget` instructions (`SetComputeUnitLimit`, `RequestHeapFrame`) for a
/// legacy or v0 transaction that contains `VERIFY`; v1 transactions carry the same
/// requests in their message header instead.
pub fn compute_budget_instructions(compute_unit_limit: u32, heap_bytes: u32) -> Vec<Instruction> {
    let program = Address::from_str_const("ComputeBudget111111111111111111111111111111");
    let mut limit = vec![2u8];
    limit.extend_from_slice(&compute_unit_limit.to_le_bytes());
    let mut heap = vec![1u8];
    heap.extend_from_slice(&heap_bytes.to_le_bytes());
    vec![Instruction { program_id: program, accounts: vec![], data: limit }, Instruction { program_id: program, accounts: vec![], data: heap }]
}
