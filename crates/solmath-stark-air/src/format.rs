//! Constants of the byte format (versions 1 and 2) and little-endian readers.
//!
//! Every limit here is the one stated in `AIR-FORMAT.md`.

pub const MAGIC: [u8; 8] = *b"ASPISAIR";
/// Version 1: the original format. `VERSION` stays 1 for existing callers.
pub const VERSION: u16 = 1;
pub const VERSION_1: u16 = 1;
/// Version 2: compiled copy tables (runs) and the `LANES` instruction.
pub const VERSION_2: u16 = 2;
/// Version-2 feature flags (header field at byte 10); version 1 has none.
/// Prefix masking: `N/2` active rows, the terminal expression times `1 - x[0]`.
pub const FLAG_PREFIX: u16 = 1;
/// The `LANES` instruction may occur (and does).
pub const FLAG_LANES: u16 = 2;
/// LogUp tables are run-encoded (section 3.8.1).
pub const FLAG_RUNS: u16 = 4;
/// Explicit end of the active interval, after tau.
pub const FLAG_INTERVAL: u16 = 8;
/// Sorted disjoint active intervals, independent of LogUp compression.
pub const FLAG_ACTIVE_RUNS: u16 = 16;
/// Author-supplied mask and boundary, independent of the prefix gate.
pub const FLAG_DECLARED: u16 = 32;
pub const MAX_ACTIVE_RUNS: usize = 8;
pub const FLAGS_ALL: u16 = FLAG_DECLARED | FLAG_PREFIX | FLAG_LANES | FLAG_RUNS | FLAG_INTERVAL | FLAG_ACTIVE_RUNS;
pub fn valid_v2_flags(flags: u16) -> bool {
    let layout = flags & (FLAG_INTERVAL | FLAG_ACTIVE_RUNS);
    flags != 0 && flags & !FLAGS_ALL == 0
        && (flags & FLAG_DECLARED == 0 || flags & FLAG_PREFIX == 0)
        && (layout == 0 || (flags & FLAG_PREFIX != 0 && layout != (FLAG_INTERVAL | FLAG_ACTIVE_RUNS)))
}

pub const HEADER_BYTES: usize = 16;
pub const DIRECTORY_BYTES: usize = 32;
pub const PREFIX_BYTES: usize = HEADER_BYTES + DIRECTORY_BYTES;
pub const N_SECTIONS: usize = 8;
pub const MAX_TOTAL_LEN: usize = 65536;

pub const SEC_SHAPE: usize = 0;
pub const SEC_PROTOCOL: usize = 1;
pub const SEC_PUBLIC: usize = 2;
pub const SEC_CONST: usize = 3;
pub const SEC_POSEIDON: usize = 4;
pub const SEC_ROWSETS: usize = 5;
pub const SEC_LOGUP: usize = 6;
pub const SEC_PROGRAM: usize = 7;

pub const MIN_LOG_ROWS: u32 = 8;
pub const MAX_LOG_ROWS: u32 = 20;
pub const MAX_COLS: u32 = 255;
pub const MAX_OPEN: usize = 4;
/// Bytes of the Shape section before the openings.
pub const SHAPE_FIXED: usize = 8;
pub const OPEN_IDENTITY: u8 = 0;
pub const OPEN_SUCCESSOR: u8 = 1;
pub const OPEN_XOR: u8 = 2;

/// `log_rows + log_blowup` is at most this.
pub const MAX_DOMAIN_LOG: u32 = 28;
pub const MAX_QUERIES: u8 = 64;
pub const MAX_OOD: u8 = 4;
/// Challenge rows + sumcheck rounds + claims row.
pub const MAX_SEMANTIC_ROWS: u32 = 64;
/// Bytes of the Protocol section before the two domain strings.
pub const PROTOCOL_FIXED: usize = 41;
/// Offset of the soundness counts (lanes, helpers, links, link degree) in Protocol.
pub const PROTOCOL_COUNTS: usize = 34;
pub const MAX_DOMAIN_BYTES: u32 = 255;
/// The seed domain is hashed in one 160-byte header field by the verifier core.
pub const MAX_SEED_DOMAIN_BYTES: u32 = 160;

pub const MAX_PUB: u32 = 4096;
/// Maximum byte length of a circuit's public-input buffer accepted at registration:
/// Solana's 10,240-byte CPI instruction-data limit minus the 1-byte `VERIFY` tag.
pub const MAX_PUBLIC_INPUT_BYTES: usize = 10_240 - 1;
pub const PUB_BASE: u8 = 0;
pub const PUB_BIT: u8 = 1;
pub const PUB_EXT: u8 = 2;

pub const MAX_CONST: u32 = 4096;

pub const POSEIDON_WIDTH: usize = 24;
pub const POSEIDON_RC_EXT: usize = 4 * 24;
pub const POSEIDON_RC_INT: usize = 22;
pub const POSEIDON_SHIFTS: usize = 23;
pub const MAX_SHIFT: u8 = 32;
/// Bytes of a present Poseidon2 section after the `present` byte.
pub const POSEIDON_BODY_BYTES: usize = 4 * (2 * POSEIDON_RC_EXT + POSEIDON_RC_INT) + POSEIDON_SHIFTS;

pub const MAX_ROWSETS: u32 = 16;
pub const MAX_SEL_BITS: u32 = 10;
pub const MAX_GROUPS: u32 = 64;

pub const MAX_TABLES: u32 = 4;
pub const MAX_SIDES_EACH: u32 = 4;
pub const MAX_LANES: u32 = 64;
pub const MAX_WINDOWS: u32 = 64;
pub const MAX_WINDOW_LEN: u32 = 64;
pub const MAX_ENTRIES: u32 = 4096;
pub const MAX_GROUP_ENTRIES: u32 = 256;
pub const TAG_DELTA_LIMIT: u32 = 1 << 24;
pub const WINDOW_DIRECT: u8 = 0;
pub const WINDOW_CONCAT: u8 = 1;
pub const COND_ALWAYS: u8 = 0;
pub const COND_SET: u8 = 1;
pub const COND_CLEAR: u8 = 2;

pub const MAX_REGS: u32 = 1024;
pub const MAX_INSTR: u32 = 8192;
pub const MAX_EMIT: u32 = 1024;
pub const MAX_SUM_TERMS: u32 = 64;
pub const MAX_DOT_K: u32 = 16;
pub const MAX_LOGUP_K: u32 = 4;
pub const CU_LIMIT: u64 = 1_400_000;

pub const PUB_REF: u32 = 0x8000_0000;

pub const OP_ADD: u8 = 0x01;
pub const OP_SUB: u8 = 0x02;
pub const OP_MUL: u8 = 0x03;
pub const OP_SQR: u8 = 0x04;
pub const OP_MULC: u8 = 0x05;
pub const OP_ADDC: u8 = 0x06;
pub const OP_FMA: u8 = 0x07;
pub const OP_SQSUB: u8 = 0x08;
pub const OP_PACK4: u8 = 0x09;
pub const OP_PMA: u8 = 0x0A;
pub const OP_SUM: u8 = 0x0B;
pub const OP_LINC: u8 = 0x0C;
pub const OP_LDCOL: u8 = 0x10;
pub const OP_LDCOLS: u8 = 0x11;
pub const OP_LDPUB: u8 = 0x12;
pub const OP_LDCH: u8 = 0x13;
pub const OP_LDCHS: u8 = 0x14;
pub const OP_LDK: u8 = 0x15;
pub const OP_MULP: u8 = 0x18;
pub const OP_SEL: u8 = 0x19;
pub const OP_EMIT: u8 = 0x1C;
pub const OP_EMITSUM: u8 = 0x1D;
pub const OP_SELPROD: u8 = 0x20;
pub const OP_ROWSEL: u8 = 0x21;
pub const OP_SELSUM: u8 = 0x22;
pub const OP_DOTS: u8 = 0x23;
pub const OP_POS2: u8 = 0x24;
pub const OP_LOGUP: u8 = 0x25;
/// Version 2 only.
pub const OP_LANES: u8 = 0x26;

/// Bytes of one `LINC` term: register u16 and scalar reference u32.
pub const LINC_TERM_BYTES: usize = 6;
/// Bytes of one `DOTS` term: src u16, block reference u32, gate u8, gate_pub u16.
pub const DOTS_TERM_BYTES: usize = 9;
/// Bytes of one LogUp entry (version 1).
pub const ENTRY_BYTES: usize = 12;
/// Bytes of one run header of a version-2 table: side u8, lo u8, window u8,
/// cond u8, cond_pub u16, count u16.
pub const RUN_BYTES: usize = 8;
/// Bytes of one entry inside a version-2 run: block u16, tag_delta u32.
pub const RUN_ENTRY_BYTES: usize = 6;
/// Bytes of one `LANES` term: register u16, scalar reference u32, gate u8, gate_pub u16.
pub const LANES_TERM_BYTES: usize = 9;

#[inline(always)]
pub fn rd_u8(b: &[u8], at: usize) -> u8 {
    b[at]
}

#[inline(always)]
pub fn rd_u16(b: &[u8], at: usize) -> u16 {
    u16::from_le_bytes([b[at], b[at + 1]])
}

#[inline(always)]
pub fn rd_u32(b: &[u8], at: usize) -> u32 {
    u32::from_le_bytes([b[at], b[at + 1], b[at + 2], b[at + 3]])
}

/// Byte size of an encoded public input of the given type.
#[inline(always)]
pub fn pub_size(t: u8) -> usize {
    if t == PUB_EXT {
        20
    } else {
        4
    }
}
