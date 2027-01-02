import { AccountRole, type Address, type Instruction } from '@solana/kit';
import {
  addressToBytes,
  concatBytes,
  encodeU32LE,
  encodeU64LE,
  utf8Bytes,
} from './bytes.js';
import {
  CALLER_ALLOWANCE_CU,
  COMPUTE_BUDGET_PROGRAM_ID,
  HEAP_BYTES,
  LOADED_ACCOUNTS_DATA_SIZE_LIMIT,
  MAX_COMPUTE_UNITS,
  SOURCE_ACCOUNT,
  SOURCE_FIB,
  SOURCE_INLINE,
  SYSTEM_PROGRAM_ID,
  TAG_CALLER_CHECK,
  TAG_CALLER_DELEGATE,
  TAG_REGISTER_AIR,
  TAG_UPLOAD_CLOSE,
  TAG_UPLOAD_WRITE,
  TAG_VERIFY,
  type ProgramIds,
} from './constants.js';

/**
 * ComputeBudget instructions for verify / register / staging transactions.
 */
export function computeBudgetInstructions(options: {
  computeUnitLimit: number;
  heapBytes?: number;
  loadedAccountsDataSizeLimit?: number;
  priorityFeeMicroLamports?: bigint;
}): Instruction[] {
  const ixs: Instruction[] = [];
  // SetComputeUnitLimit (tag 2, u32 LE)
  ixs.push({
    programAddress: COMPUTE_BUDGET_PROGRAM_ID,
    accounts: [],
    data: concatBytes(new Uint8Array([2]), encodeU32LE(options.computeUnitLimit)),
  });
  // RequestHeapFrame (tag 1, u32 LE)
  if (options.heapBytes !== undefined) {
    ixs.push({
      programAddress: COMPUTE_BUDGET_PROGRAM_ID,
      accounts: [],
      data: concatBytes(new Uint8Array([1]), encodeU32LE(options.heapBytes)),
    });
  }
  // SetLoadedAccountsDataSizeLimit (tag 4, u32 LE)
  if (options.loadedAccountsDataSizeLimit !== undefined) {
    ixs.push({
      programAddress: COMPUTE_BUDGET_PROGRAM_ID,
      accounts: [],
      data: concatBytes(new Uint8Array([4]), encodeU32LE(options.loadedAccountsDataSizeLimit)),
    });
  }
  // SetComputeUnitPrice (tag 3, u64 LE)
  if (options.priorityFeeMicroLamports !== undefined && options.priorityFeeMicroLamports > 0n) {
    ixs.push({
      programAddress: COMPUTE_BUDGET_PROGRAM_ID,
      accounts: [],
      data: concatBytes(new Uint8Array([3]), encodeU64LE(options.priorityFeeMicroLamports)),
    });
  }
  return ixs;
}

export function verifyComputeUnitLimit(verifyCeiling: number, extraComputeUnits = CALLER_ALLOWANCE_CU): number {
  return Math.min(verifyCeiling + extraComputeUnits, MAX_COMPUTE_UNITS);
}

export function defaultVerifyBudgetInstructions(
  verifyCeiling: number,
  priorityFeeMicroLamports = 0n,
  extraComputeUnits = CALLER_ALLOWANCE_CU,
): Instruction[] {
  return computeBudgetInstructions({
    computeUnitLimit: verifyComputeUnitLimit(verifyCeiling, extraComputeUnits),
    heapBytes: HEAP_BYTES,
    loadedAccountsDataSizeLimit: LOADED_ACCOUNTS_DATA_SIZE_LIMIT,
    priorityFeeMicroLamports,
  });
}

/**
 * System program `Transfer` (tag 2): transfers `lamports` from `from` to `to`.
 */
export function systemTransferInstruction(params: {
  from: Address;
  to: Address;
  lamports: bigint;
}): Instruction {
  const data = concatBytes(encodeU32LE(2), encodeU64LE(params.lamports));
  return {
    programAddress: SYSTEM_PROGRAM_ID,
    accounts: [
      { address: params.from, role: AccountRole.WRITABLE_SIGNER },
      { address: params.to, role: AccountRole.WRITABLE },
    ],
    data,
  };
}

/**
 * System program `CreateAccountWithSeed` (tag 3) with `base = params.base ?? params.payer`.
 */
export function createAccountWithSeedInstruction(params: {
  payer: Address;
  base?: Address;
  newAccount: Address;
  seed: string;
  lamports: bigint;
  space: number;
  owner: Address;
}): Instruction {
  const base = params.base ?? params.payer;
  const seedBytes = utf8Bytes(params.seed);
  const data = concatBytes(
    encodeU32LE(3),
    addressToBytes(base),
    encodeU64LE(seedBytes.length),
    seedBytes,
    encodeU64LE(params.lamports),
    encodeU64LE(params.space),
    addressToBytes(params.owner),
  );
  return {
    programAddress: SYSTEM_PROGRAM_ID,
    accounts: [
      { address: params.payer, role: AccountRole.WRITABLE_SIGNER },
      { address: params.newAccount, role: AccountRole.WRITABLE },
      { address: base, role: AccountRole.READONLY_SIGNER },
    ],
    data,
  };
}

/**
 * Staging program `WRITE` (`[0x01, seed_len, seed.., offset u32 LE, bytes..]`).
 */
export function uploadWriteInstruction(params: {
  uploadProgram: Address;
  targetAccount: Address;
  payer: Address;
  seed: string;
  offset: number;
  chunk: Uint8Array;
}): Instruction {
  const seedBytes = utf8Bytes(params.seed);
  const data = concatBytes(
    new Uint8Array([TAG_UPLOAD_WRITE, seedBytes.length]),
    seedBytes,
    encodeU32LE(params.offset),
    params.chunk,
  );
  return {
    programAddress: params.uploadProgram,
    accounts: [
      { address: params.targetAccount, role: AccountRole.WRITABLE },
      { address: params.payer, role: AccountRole.READONLY_SIGNER },
    ],
    data,
  };
}

/**
 * Staging program `CLOSE` (`[0x02, seed_len, seed..]`), refunding rent to `payer`.
 */
export function uploadCloseInstruction(params: {
  uploadProgram: Address;
  targetAccount: Address;
  payer: Address;
  seed: string;
}): Instruction {
  const seedBytes = utf8Bytes(params.seed);
  const data = concatBytes(new Uint8Array([TAG_UPLOAD_CLOSE, seedBytes.length]), seedBytes);
  return {
    programAddress: params.uploadProgram,
    accounts: [
      { address: params.targetAccount, role: AccountRole.WRITABLE },
      { address: params.payer, role: AccountRole.WRITABLE_SIGNER },
    ],
    data,
  };
}

/**
 * Verifier `REGISTER_AIR` (`[0x01]`).
 */
export function registerAirInstruction(params: {
  verifierProgram: Address;
  payer: Address;
  airAccount: Address;
  descriptionAccount: Address;
}): Instruction {
  return {
    programAddress: params.verifierProgram,
    accounts: [
      { address: params.payer, role: AccountRole.WRITABLE_SIGNER },
      { address: params.airAccount, role: AccountRole.WRITABLE },
      { address: params.descriptionAccount, role: AccountRole.READONLY },
      { address: SYSTEM_PROGRAM_ID, role: AccountRole.READONLY },
    ],
    data: new Uint8Array([TAG_REGISTER_AIR]),
  };
}

/**
 * Verifier `VERIFY` (`[0x02] || publicInputs`).
 */
export function buildVerifyInstruction(params: {
  verifierProgram: Address;
  airAccount: Address;
  proofAccount: Address;
  publicInputs: Uint8Array;
}): Instruction {
  return {
    programAddress: params.verifierProgram,
    accounts: [
      { address: params.airAccount, role: AccountRole.READONLY },
      { address: params.proofAccount, role: AccountRole.READONLY },
    ],
    data: concatBytes(new Uint8Array([TAG_VERIFY]), params.publicInputs),
  };
}

/**
 * Example caller `CHECK` (`[0x01] || airId (32) || source (1) || rest`).
 * `authority` must sign and either own `recordAccount`
 * (`create_with_seed(authority, RECORD_SEED, programs.caller) == recordAccount`)
 * or equal the single-use delegate stored via `callerDelegateInstruction`.
 */
export function callerCheckInstruction(params: {
  programs: ProgramIds;
  airId: Uint8Array;
  airAccount: Address;
  proofAccount: Address;
  recordAccount: Address;
  authority: Address;
  publicSource:
    | { kind: 'fib'; bytes: Uint8Array }
    | { kind: 'inline'; bytes: Uint8Array }
    | { kind: 'account'; address: Address };
}): Instruction {
  const accounts = [
    { address: params.programs.verifier, role: AccountRole.READONLY },
    { address: params.airAccount, role: AccountRole.READONLY },
    { address: params.proofAccount, role: AccountRole.READONLY },
    { address: params.recordAccount, role: AccountRole.WRITABLE },
    { address: params.authority, role: AccountRole.READONLY_SIGNER },
  ];
  let data: Uint8Array;
  if (params.publicSource.kind === 'fib') {
    data = concatBytes(
      new Uint8Array([TAG_CALLER_CHECK]),
      params.airId,
      new Uint8Array([SOURCE_FIB]),
      params.publicSource.bytes,
    );
  } else if (params.publicSource.kind === 'inline') {
    data = concatBytes(
      new Uint8Array([TAG_CALLER_CHECK]),
      params.airId,
      new Uint8Array([SOURCE_INLINE]),
      params.publicSource.bytes,
    );
  } else {
    accounts.push({ address: params.publicSource.address, role: AccountRole.READONLY });
    data = concatBytes(
      new Uint8Array([TAG_CALLER_CHECK]),
      params.airId,
      new Uint8Array([SOURCE_ACCOUNT]),
    );
  }
  return {
    programAddress: params.programs.caller,
    accounts,
    data,
  };
}

/**
 * Example caller `DELEGATE` (`[0x02] || delegate (32)`): authorizes `delegate`
 * (or revokes when `delegate` is the all-zero address) to execute `CHECK` once
 * against `owner`'s record account.
 */
export function callerDelegateInstruction(params: {
  callerProgram: Address;
  recordAccount: Address;
  owner: Address;
  delegate: Address;
}): Instruction {
  const data = concatBytes(new Uint8Array([TAG_CALLER_DELEGATE]), addressToBytes(params.delegate));
  return {
    programAddress: params.callerProgram,
    accounts: [
      { address: params.recordAccount, role: AccountRole.WRITABLE },
      { address: params.owner, role: AccountRole.READONLY_SIGNER },
    ],
    data,
  };
}
