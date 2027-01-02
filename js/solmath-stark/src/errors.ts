import { ERR_CPI_BASE, ERR_REGISTER_BASE, ERR_VERIFY_BASE } from './constants.js';
import type { ExplainReport, UploadHandle } from './types.js';

/**
 * Plain-English explanations for all 40 `solmath_stark_air::Error` variants (0..39).
 * Kept in exact order with `crates/solmath-stark-air/src/air.rs`.
 */
export const AIR_ERROR_NAMES: readonly string[] = [
  'Truncated',
  'Length',
  'Magic',
  'Version',
  'Reserved',
  'TotalLen',
  'Shape',
  'Protocol',
  'PublicTypes',
  'Constant',
  'Poseidon',
  'RowSet',
  'LogUp',
  'ProgramHeader',
  'Opcode',
  'Register',
  'Undefined',
  'Alias',
  'Index',
  'Operand',
  'EmitCount',
  'Degree',
  'Ceiling',
  'Counts',
  'Security',
  'ScopeShape',
  'ScopeOutputs',
  'ScopeChallenges',
  'ScopeCopy',
  'ScopeConditions',
  'Input',
  'ScopeLanes',
  'ScopeSums',
  'ScopeSelectors',
  'DegreeSaturated',
  'ConstantRegister',
  'NoPoseidon',
  'Masking',
  'ScopeHelperAlias',
  'ScopeDomains',
];

const AIR_ERROR_MESSAGES: Record<string, string> = {
  Truncated: 'The circuit description is truncated before the end of a section.',
  Length: 'The circuit description has trailing bytes or an invalid section directory length.',
  Magic: 'The circuit description does not start with the expected AIR magic bytes.',
  Version: 'The circuit description uses an unsupported AIR format version.',
  Reserved: 'A reserved header byte in the circuit description is non-zero.',
  TotalLen: 'The circuit description total length header does not match its byte length.',
  Shape: 'The circuit shape (row count, columns, or openings) is out of range.',
  Protocol: 'A protocol parameter (blowup, queries, OOD points, or fold arity) is invalid.',
  PublicTypes: 'The public-input type table is malformed or exceeds the 10,239-byte VERIFY buffer limit.',
  Constant: 'A constant value in the circuit description is not canonical in M31.',
  Poseidon: 'The Poseidon2 parameter table in the circuit description is invalid.',
  RowSet: 'A row-selector set in the circuit description is invalid.',
  LogUp: 'A LogUp lookup or copy table definition in the circuit description is invalid.',
  ProgramHeader: 'The bytecode program header (register or instruction count) is out of range.',
  Opcode: 'The circuit bytecode contains an unknown opcode.',
  Register: 'A bytecode instruction references an out-of-range or read-only register.',
  Undefined: 'A bytecode instruction reads a register before it has been written.',
  Alias: 'A multi-output bytecode instruction overlaps its input and output registers.',
  Index: 'A column, opening, challenge, public-input, or constant index is out of range.',
  Operand: 'A bytecode instruction operand is out of range.',
  EmitCount: 'The circuit emits too few or too many constraint lanes or sum terms.',
  Degree: 'The declared sumcheck degree is lower than the circuit static degree bound.',
  Ceiling: 'The static constraint-evaluation compute ceiling exceeds the transaction limit.',
  Counts: 'The declared soundness counts do not match the circuit bytecode.',
  Security: 'The verifier parameters do not reach the required 128-bit security bound (config_ok128).',
  ScopeShape: 'Registration rule S1 failed: zero-knowledge mask column layout is required.',
  ScopeOutputs: 'Registration rule S2 failed: circuit exceeds 64 helper sums.',
  ScopeChallenges: 'Registration rule S3 failed: challenge role assignments do not match the registration scope.',
  ScopeCopy: 'Registration rule S4 failed: copy-argument table shape does not match the registration scope.',
  ScopeConditions: 'Registration rule S5 failed: paired copy entries have differing conditions.',
  Input: 'Runtime input length or field encoding is invalid.',
  ScopeLanes: 'Registration rule S8 failed: an emitted value depends on a challenge or non-base column, or LOGUP outputs are not last.',
  ScopeSums: 'Registration rule S9 failed: the sum terms do not match the LogUp helper term.',
  ScopeSelectors: 'Registration rule S10 failed: LOGUP row selectors or activity do not cover the table entries.',
  DegreeSaturated: 'Registration rule S11 failed: a constraint or sum-term degree reached 255.',
  ConstantRegister: 'Rule 5 failed: an instruction writes constant register 0 or 1.',
  NoPoseidon: 'Rule 9 failed: POS2 instruction used without a Poseidon2 section.',
  Masking: 'Prefix or declared masking shape, padding, or reserved columns are invalid.',
  ScopeHelperAlias: 'Registration rule S9 failed: LOGUP helper operands were not loaded from two distinct helper columns at identity.',
  ScopeDomains: 'Registration rule S12 failed: transcript seed or opening domain overlaps a framed absorption, short request, Merkle node, or the other domain.',
};

/**
 * Plain-English explanations for the 8 `solmath_stark::Error` variants (0x200..0x207).
 */
export const CORE_VERIFY_ERRORS: readonly { name: string; message: string }[] = [
  { name: 'Parse', message: 'The proof could not be parsed for this circuit (wrong length or wire layout).' },
  { name: 'Semantic', message: 'The proof contains a field value or index outside its valid range.' },
  { name: 'Transcript', message: 'The Fiat-Shamir transcript does not match this circuit and public inputs.' },
  {
    name: 'Relation',
    message: 'The proof does not satisfy the circuit constraints for the supplied public inputs.',
  },
  { name: 'Merkle', message: 'A Merkle authentication path in the proof does not match its committed root.' },
  { name: 'Query', message: 'A query opening in the proof is inconsistent with the folded commitments.' },
  { name: 'Allocation', message: 'The on-chain verifier exhausted its 256 KiB heap frame while verifying.' },
  { name: 'Config', message: 'The circuit verifier configuration was rejected by the verifier core.' },
];

export const ACCOUNT_PROGRAM_ERRORS: Record<number, { name: string; message: string }> = {
  0x10: {
    name: 'DescriptionLength',
    message: 'The description staging account length does not match the AIR description framing length.',
  },
  0x11: { name: 'AirHeader', message: 'The AIR account does not contain a valid ASTKAIR1 header.' },
  0x12: { name: 'AirAddress', message: 'The AIR account address does not match the PDA derived from SHA-256(description).' },
  0x13: { name: 'AirOwner', message: 'The AIR account is not owned by the verifier program (circuit is not registered).' },
  0x14: { name: 'NotRegistered', message: 'The AIR account is still allocating and has not completed registration.' },
  0x15: { name: 'Config', message: 'The circuit description produced an invalid verifier configuration.' },
  0x16: {
    name: 'CeilingTooLarge',
    message: 'The circuit verify compute-unit ceiling exceeds the verifier maximum (1,390,000 CU).',
  },
};

export const CPI_PROGRAM_ERRORS: Record<number, { name: string; message: string }> = {
  [ERR_CPI_BASE + 1]: { name: 'NoReturnData', message: 'The verifier did not produce return data.' },
  [ERR_CPI_BASE + 2]: { name: 'WrongProgram', message: 'Return data came from an unexpected program ID.' },
  [ERR_CPI_BASE + 3]: { name: 'Malformed', message: 'Return data did not match the 73-byte ASTKRES1 format.' },
  [ERR_CPI_BASE + 4]: { name: 'WrongAir', message: 'Return data authenticated a different AIR ID than requested.' },
  [ERR_CPI_BASE + 5]: { name: 'WrongPublicInput', message: 'Return data authenticated a different public input hash.' },
  [ERR_CPI_BASE + 6]: {
    name: 'PublicInputTooLarge',
    message: 'Public input exceeds the 10,239-byte CPI instruction data limit.',
  },
  [ERR_CPI_BASE + 7]: {
    name: 'WrongBound',
    message: 'The bound 32-byte payload in the public input does not match the expected recipient or binding value.',
  },
};

export class SolmathStarkError extends Error {
  readonly code: string;
  readonly stage: string;
  readonly customCode?: number;
  readonly explanation?: ExplainReport;
  readonly details?: Record<string, unknown>;

  constructor(
    code: string,
    message: string,
    options?: {
      stage?: string;
      customCode?: number;
      explanation?: ExplainReport;
      details?: Record<string, unknown>;
      cause?: unknown;
    },
  ) {
    super(message, options?.cause !== undefined ? { cause: options.cause } : undefined);
    this.name = new.target.name;
    this.code = code;
    this.stage = options?.stage ?? 'client';
    this.customCode = options?.customCode;
    this.explanation = options?.explanation;
    this.details = options?.details;
  }
}

export class InvalidCircuitError extends SolmathStarkError {}
export class UnsatisfiedTraceError extends SolmathStarkError {}
export class ProveGuardError extends SolmathStarkError {}
export class NotRegisteredError extends SolmathStarkError {}
export class ProofRejectedError extends SolmathStarkError {}
export class ReturnDataError extends SolmathStarkError {}
export class WalletError extends SolmathStarkError {}
export class RpcError extends SolmathStarkError {}

export class UploadError extends SolmathStarkError {
  readonly handle?: UploadHandle;
  constructor(
    code: string,
    message: string,
    options?: {
      handle?: UploadHandle;
      details?: Record<string, unknown>;
      cause?: unknown;
    },
  ) {
    super(code, message, { stage: 'upload', details: options?.details, cause: options?.cause });
    this.handle = options?.handle;
  }
}

export class UploadIntegrityError extends UploadError {
  readonly differingChunks: number[];
  readonly firstDiffOffset?: number;
  constructor(
    message: string,
    differingChunks: number[],
    options?: {
      firstDiffOffset?: number;
      handle?: UploadHandle;
      details?: Record<string, unknown>;
    },
  ) {
    super('UPLOAD_INTEGRITY_MISMATCH', message, {
      handle: options?.handle,
      details: { ...options?.details, differingChunks, firstDiffOffset: options?.firstDiffOffset },
    });
    this.differingChunks = differingChunks;
    this.firstDiffOffset = options?.firstDiffOffset;
  }
}

/**
 * Formats an optional `ExplainReport` from `solmath-stark-explain` into a concise human-readable suffix.
 */
export function formatExplanation(report?: ExplainReport): string {
  if (!report) return '';
  const parts: string[] = [];
  if (report.cause) parts.push(report.cause);
  else if (report.failed) parts.push(report.failed);
  if (report.where) parts.push(`at ${report.where}`);
  if (report.expected && report.actual) {
    parts.push(`(expected ${report.expected}, got ${report.actual})`);
  }
  return parts.length > 0 ? `: ${parts.join(' ')}` : '';
}

/**
 * Maps a WASM error thrown by `solmath-stark-wasm` (with `.code`) into a typed `SolmathStarkError`.
 */
export function mapWasmError(err: unknown, stage = 'prove'): SolmathStarkError {
  const rawCode =
    typeof err === 'object' && err !== null && 'code' in err && typeof (err as { code: unknown }).code === 'string'
      ? (err as { code: string }).code
      : '';
  const rawMsg = err instanceof Error ? err.message : String(err);

  if (rawCode.startsWith('Description:')) {
    const variant = rawCode.slice('Description:'.length);
    const msg = AIR_ERROR_MESSAGES[variant] ?? rawMsg;
    return new InvalidCircuitError(rawCode, msg, { stage, cause: err });
  }
  if (rawCode === 'Prove:Guard') {
    return new ProveGuardError(rawCode, rawMsg, { stage, cause: err });
  }
  if (rawCode.startsWith('Prove:') || rawCode.startsWith('Trace:')) {
    return new UnsatisfiedTraceError(rawCode, rawMsg, { stage, cause: err });
  }
  if (rawCode.startsWith('Verify:')) {
    const variant = rawCode.slice('Verify:'.length);
    const found = CORE_VERIFY_ERRORS.find((e) => e.name === variant);
    return new ProofRejectedError(rawCode, found?.message ?? rawMsg, { stage: 'verify-local', cause: err });
  }
  return new SolmathStarkError(rawCode || 'WASM_ERROR', rawMsg, { stage, cause: err });
}

function safeStringify(val: unknown): string {
  return JSON.stringify(val, (_k, v) => (typeof v === 'bigint' ? v.toString() : v));
}

/**
 * Extracts a numeric `ProgramError::Custom(code)` from Solana RPC error payloads.
 */
export function extractCustomErrorCode(err: unknown): number | undefined {
  if (err == null) return undefined;
  if (typeof err === 'number') return err;
  if (typeof err === 'bigint') return Number(err);
  if (typeof err === 'string') {
    const m = err.match(/Custom\((\d+)\)/) ?? err.match(/custom program error:\s*0x([0-9a-fA-F]+)/);
    if (m) {
      return m[0].includes('0x') ? parseInt(m[1]!, 16) : parseInt(m[1]!, 10);
    }
    return undefined;
  }
  if (typeof err === 'object') {
    const rec = err as Record<string, unknown>;
    if (typeof rec['Custom'] === 'number') return rec['Custom'];
    if (typeof rec['Custom'] === 'bigint') return Number(rec['Custom']);
    if (Array.isArray(rec['InstructionError'])) {
      return extractCustomErrorCode(rec['InstructionError'][1]);
    }
    for (const v of Object.values(rec)) {
      const found = extractCustomErrorCode(v);
      if (found !== undefined) return found;
    }
  }
  return undefined;
}

/**
 * Translates a Solana transaction error from `REGISTER_AIR` or `VERIFY` into a typed `SolmathStarkError`.
 */
export function mapProgramError(
  err: unknown,
  stage: 'register' | 'verify',
  logs?: string[],
  explanation?: ExplainReport,
): SolmathStarkError {
  const custom = extractCustomErrorCode(err);
  const suffix = formatExplanation(explanation);

  if (custom !== undefined) {
    if (custom === 0x13 || custom === 0x14) {
      const info = ACCOUNT_PROGRAM_ERRORS[custom]!;
      return new NotRegisteredError(`Program:${info.name}`, `${info.message}${suffix}`, {
        stage,
        customCode: custom,
        explanation,
        details: { logs },
      });
    }
    if (ACCOUNT_PROGRAM_ERRORS[custom]) {
      const info = ACCOUNT_PROGRAM_ERRORS[custom]!;
      const Cls = stage === 'register' ? InvalidCircuitError : ProofRejectedError;
      return new Cls(`Program:${info.name}`, `${info.message}${suffix}`, {
        stage,
        customCode: custom,
        explanation,
        details: { logs },
      });
    }
    if (CPI_PROGRAM_ERRORS[custom]) {
      const info = CPI_PROGRAM_ERRORS[custom]!;
      return new ReturnDataError(`Cpi:${info.name}`, `${info.message}${suffix}`, {
        stage,
        customCode: custom,
        explanation,
        details: { logs },
      });
    }
    if (custom >= ERR_VERIFY_BASE && custom < ERR_VERIFY_BASE + CORE_VERIFY_ERRORS.length) {
      const info = CORE_VERIFY_ERRORS[custom - ERR_VERIFY_BASE]!;
      return new ProofRejectedError(`Verify:${info.name}`, `${info.message}${suffix}`, {
        stage,
        customCode: custom,
        explanation,
        details: { logs },
      });
    }
    if (custom >= ERR_REGISTER_BASE && custom < ERR_VERIFY_BASE) {
      const idx = custom - ERR_REGISTER_BASE;
      const name = AIR_ERROR_NAMES[idx] ?? `Rule${idx}`;
      const msg = AIR_ERROR_MESSAGES[name] ?? `The circuit description failed registration rule ${idx}.`;
      return new InvalidCircuitError(`Register:${name}`, `${msg}${suffix}`, {
        stage,
        customCode: custom,
        explanation,
        details: { logs },
      });
    }
  }

  const serialized = typeof err === 'string' ? err : safeStringify(err);
  if (stage === 'verify') {
    return new ProofRejectedError('VERIFY_FAILED', `On-chain verification failed: ${serialized}${suffix}`, {
      stage,
      customCode: custom,
      explanation,
      details: { logs, rawError: err },
    });
  }
  return new RpcError('TX_FAILED', `Transaction failed during ${stage}: ${serialized}${suffix}`, {
    stage,
    customCode: custom,
    explanation,
    details: { logs, rawError: err },
  });
}
