//! Instruction tags, the AIR account layout, the result bytes and the error codes.
//! Plain data with no Solana types, so that callers and test harnesses can use it.

pub const TAG_REGISTER_AIR: u8 = 0x01;
pub const TAG_VERIFY: u8 = 0x02;

/// First seed of an AIR account address; the second is the AIR id.
pub const AIR_SEED: &[u8] = b"aspis-stark-air";

/// The bump allocator's heap: the transaction must request a 256 KiB heap frame.
pub const HEAP_BYTES: usize = 256 * 1024;

/// AIR account: a 64-byte header followed by the description.
///
/// | offset | field |
/// |---:|---|
/// | 0 | magic `ASTKAIR1` |
/// | 8 | state: 1 `ALLOCATING`, 2 `REGISTERED` |
/// | 9 | bump of the program-derived address |
/// | 10 | two zero bytes |
/// | 12 | description length, `u32` |
/// | 16 | verify ceiling in compute units, `u64` (0 until registered) |
/// | 24 | eight zero bytes |
/// | 32 | AIR id = SHA-256 of the description |
/// | 64 | the description |
pub const AIR_HEADER: usize = 64;
pub const AIR_MAGIC: &[u8; 8] = b"ASTKAIR1";
pub const OFF_STATE: usize = 8;
pub const OFF_BUMP: usize = 9;
pub const OFF_DESC_LEN: usize = 12;
pub const OFF_CEILING: usize = 16;
pub const OFF_AIR_ID: usize = 32;
pub const STATE_ALLOCATING: u8 = 1;
pub const STATE_REGISTERED: u8 = 2;

/// The largest description (the `total_len` bound of AIR-FORMAT.md).
pub const MAX_DESCRIPTION: usize = 65_536;
/// The runtime's bound on account growth within one instruction.
pub const GROWTH_PER_INSTRUCTION: usize = 10_240;
/// Descriptions up to this length register in one instruction.
pub const MAX_INLINE_DESCRIPTION: usize = GROWTH_PER_INSTRUCTION - AIR_HEADER;
/// `REGISTER_AIR` instructions needed for a description of `len` bytes.
pub const fn register_instructions(len: usize) -> usize {
    (AIR_HEADER + len + GROWTH_PER_INSTRUCTION - 1) / GROWTH_PER_INSTRUCTION
}

/// Registration admits an AIR only if the static ceiling of its `VERIFY`
/// instruction is at most this; the remaining 10,000 CU of the 1,400,000 CU
/// transaction limit are left to the calling program and the CPI (the example caller
/// measured at most 4,139 CU, including the CPI and a 1,216-byte public input).
pub const MAX_VERIFY_CEILING: u64 = 1_390_000;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Header {
    pub state: u8,
    pub bump: u8,
    pub desc_len: u32,
    pub ceiling: u64,
    pub air_id: [u8; 32],
}

pub fn read_header(d: &[u8]) -> Option<Header> {
    if d.len() < AIR_HEADER || &d[..8] != AIR_MAGIC {
        return None;
    }
    Some(Header {
        state: d[OFF_STATE],
        bump: d[OFF_BUMP],
        desc_len: u32::from_le_bytes(d[OFF_DESC_LEN..OFF_DESC_LEN + 4].try_into().ok()?),
        ceiling: u64::from_le_bytes(d[OFF_CEILING..OFF_CEILING + 8].try_into().ok()?),
        air_id: d[OFF_AIR_ID..OFF_AIR_ID + 32].try_into().ok()?,
    })
}

pub fn write_header(d: &mut [u8], h: &Header) {
    d[..8].copy_from_slice(AIR_MAGIC);
    d[OFF_STATE] = h.state;
    d[OFF_BUMP] = h.bump;
    d[10] = 0;
    d[11] = 0;
    d[OFF_DESC_LEN..OFF_DESC_LEN + 4].copy_from_slice(&h.desc_len.to_le_bytes());
    d[OFF_CEILING..OFF_CEILING + 8].copy_from_slice(&h.ceiling.to_le_bytes());
    d[24..32].fill(0);
    d[OFF_AIR_ID..OFF_AIR_ID + 32].copy_from_slice(&h.air_id);
}

/// Return data of an accepted `VERIFY`: `RESULT_MAGIC ‖ air_id ‖ SHA-256(public input) ‖ 0x01`.
pub const RESULT_MAGIC: &[u8; 8] = b"ASTKRES1";
pub const RESULT_BYTES: usize = 8 + 32 + 32 + 1;
pub const VERDICT_ACCEPTED: u8 = 1;

pub fn result_bytes(air_id: &[u8; 32], public_hash: &[u8; 32]) -> [u8; RESULT_BYTES] {
    let mut r = [0u8; RESULT_BYTES];
    r[..8].copy_from_slice(RESULT_MAGIC);
    r[8..40].copy_from_slice(air_id);
    r[40..72].copy_from_slice(public_hash);
    r[72] = VERDICT_ACCEPTED;
    r
}

/// `ProgramError::Custom` codes.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[repr(u32)]
pub enum StarkProgramError {
    DescriptionLength = 0x10,
    AirHeader = 0x11,
    AirAddress = 0x12,
    AirOwner = 0x13,
    NotRegistered = 0x14,
    Config = 0x15,
    CeilingTooLarge = 0x16,
}
/// `ERR_REGISTER_BASE + e` for `solmath_stark_air::Error` discriminant `e`.
pub const ERR_REGISTER_BASE: u32 = 0x100;
/// `ERR_VERIFY_BASE + k` for the core error `k` (Parse 0, Semantic 1, Transcript 2,
/// Relation 3, Merkle 4, Query 5, Allocation 6, Config 7).
pub const ERR_VERIFY_BASE: u32 = 0x200;
