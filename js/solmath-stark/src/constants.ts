import type { Address } from '@solana/kit';
export { DEVNET_PROGRAMS, type ProgramIds } from './generated/devnet-programs.js';

export const SYSTEM_PROGRAM_ID = '11111111111111111111111111111111' as Address;
export const COMPUTE_BUDGET_PROGRAM_ID = 'ComputeBudget111111111111111111111111111111' as Address;

/** Bytes per staging WRITE chunk; keeps transactions <= 1,232 bytes. */
export const CHUNK_BYTES = 960;
/** Solana transaction wire-size limit. */
export const PACKET_BYTES = 1_232;
/** Deterministic staging seed length: kind prefix (1) + 11 hex chars of SHA-256. */
export const SEED_LEN = 12;

/** Verifier instruction tags (`programs/solmath-stark-verifier/src/layout.rs`). */
export const TAG_REGISTER_AIR = 0x01;
export const TAG_VERIFY = 0x02;

/** Staging program instruction tags (`programs/aspis-upload/src/lib.rs`). */
export const TAG_UPLOAD_WRITE = 0x01;
export const TAG_UPLOAD_CLOSE = 0x02;

/** Example caller instruction tags and public-input sources. */
export const TAG_CALLER_CHECK = 0x01;
export const TAG_CALLER_DELEGATE = 0x02;
export const SOURCE_FIB = 0;
export const SOURCE_ACCOUNT = 1;
export const SOURCE_INLINE = 2;
export const RECORD_SEED = 'aspis-stark-record';
export const RECORD_BYTES = 1 + 32 + 32 + 8 + 32; // 105
/** Maximum public-input bytes accepted by VERIFY over CPI (10,240 - 1 tag byte). */
export const MAX_PUBLIC_INPUT_BYTES = 10_239;

/** AIR account layout constants. */
export const AIR_SEED = 'aspis-stark-air';
export const AIR_MAGIC = 'ASTKAIR1';
export const AIR_HEADER_BYTES = 64;
export const OFF_STATE = 8;
export const OFF_BUMP = 9;
export const OFF_DESC_LEN = 12;
export const OFF_CEILING = 16;
export const OFF_AIR_ID = 32;
export const STATE_ALLOCATING = 1;
export const STATE_REGISTERED = 2;
export const MAX_DESCRIPTION_BYTES = 65_536;
export const GROWTH_PER_INSTRUCTION = 10_240;

/** Return data layout: "ASTKRES1" (8) || air_id (32) || sha256(public) (32) || 0x01 (1). */
export const RESULT_MAGIC = 'ASTKRES1';
export const RESULT_BYTES = 73;
export const VERDICT_ACCEPTED = 1;

/** Compute budget & transaction defaults. */
export const HEAP_BYTES = 256 * 1024;
export const LOADED_ACCOUNTS_DATA_SIZE_LIMIT = 8 * 1024 * 1024;
export const MAX_VERIFY_CEILING = 1_390_000;
export const CALLER_ALLOWANCE_CU = 10_000;
export const MAX_COMPUTE_UNITS = 1_400_000;
export const WRITE_COMPUTE_UNITS = 5_000;
export const SMALL_COMPUTE_UNITS = 10_000;
export const LAMPORTS_PER_SIGNATURE = 5_000n;
/**
 * Default retry fee margin funded into an ephemeral session key (0.0001 SOL = 100,000 lamports,
 * covering up to 20 retried base-fee chunk transactions). Any unused portion is swept back
 * to the user wallet at the end of the flow.
 */
export const DEFAULT_SESSION_FEE_MARGIN_LAMPORTS = 100_000n;

/** ProgramError::Custom bases (matches `solmath-stark-verifier::layout` and `solmath_stark_cpi::ERROR_BASE`). */
export const ERR_REGISTER_BASE = 0x100;
export const ERR_VERIFY_BASE = 0x200;
/** `"STK\0"` (`0x5354_4b00`), matching `solmath_stark_cpi::ERROR_BASE`. */
export const ERR_CPI_BASE = 0x5354_4b00;
