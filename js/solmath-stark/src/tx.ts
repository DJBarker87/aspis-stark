import {
  appendTransactionMessageInstructions,
  blockhash as toBlockhash,
  compileTransaction,
  createTransactionMessage,
  getBase58Decoder,
  getTransactionEncoder,
  pipe,
  setTransactionMessageFeePayer,
  setTransactionMessageLifetimeUsingBlockhash,
  type Address,
  type Instruction,
} from '@solana/kit';
import { CHUNK_BYTES, PACKET_BYTES, SYSTEM_PROGRAM_ID, WRITE_COMPUTE_UNITS } from './constants.js';
import { SolmathStarkError } from './errors.js';
import { computeBudgetInstructions, uploadWriteInstruction } from './instructions.js';
import type { SolmathSigner } from './types.js';

const txEncoder = getTransactionEncoder();
const base58Decoder = getBase58Decoder();

export interface BlockhashLifetime {
  blockhash: string;
  lastValidBlockHeight: bigint;
}

/**
 * Compiles instructions into an unsigned legacy Solana wire transaction (`Uint8Array`).
 * Enforces the 1,232-byte packet limit unless `checkPacketLimit` is false.
 */
export function buildUnsignedTransaction(params: {
  feePayer: Address;
  lifetime: BlockhashLifetime;
  instructions: readonly Instruction[];
  label?: string;
  checkPacketLimit?: boolean;
}): Uint8Array {
  const message = pipe(
    createTransactionMessage({ version: 'legacy' }),
    (m) => setTransactionMessageFeePayer(params.feePayer, m),
    (m) =>
      setTransactionMessageLifetimeUsingBlockhash(
        {
          blockhash: toBlockhash(params.lifetime.blockhash),
          lastValidBlockHeight: params.lifetime.lastValidBlockHeight,
        },
        m,
      ),
    (m) => appendTransactionMessageInstructions([...params.instructions], m),
  );
  const compiled = compileTransaction(message);
  const wire = new Uint8Array(txEncoder.encode(compiled));
  if (params.checkPacketLimit !== false && wire.length > PACKET_BYTES) {
    throw new SolmathStarkError(
      'TRANSACTION_TOO_LARGE',
      `${params.label ?? 'Transaction'} is ${wire.length} bytes, exceeding Solana's ${PACKET_BYTES}-byte packet limit.`,
      { stage: 'tx', details: { bytes: wire.length, limit: PACKET_BYTES } },
    );
  }
  return wire;
}

/**
 * Computes the maximum staging `WRITE` chunk byte length (capped at `maxChunkBytes`,
 * default `CHUNK_BYTES = 960`) such that the compiled legacy transaction with the
 * actual instruction set (including ComputeBudget priority-fee instructions and
 * distinct fee-payer/payer accounts) stays within `PACKET_BYTES` (1,232 bytes).
 */
export function computeWriteChunkBytes(params: {
  feePayer: Address;
  payer: Address;
  targetAccount: Address;
  uploadProgram: Address;
  seed: string;
  priorityFeeMicroLamports?: bigint;
  maxChunkBytes?: number;
}): number {
  const cap = params.maxChunkBytes ?? CHUNK_BYTES;
  const probeLen = Math.min(128, cap);
  const wireLen = (len: number): number => {
    const ixs: Instruction[] = [];
    if (params.priorityFeeMicroLamports !== undefined && params.priorityFeeMicroLamports > 0n) {
      ixs.push(
        ...computeBudgetInstructions({
          computeUnitLimit: WRITE_COMPUTE_UNITS,
          priorityFeeMicroLamports: params.priorityFeeMicroLamports,
        }),
      );
    }
    ixs.push(
      uploadWriteInstruction({
        uploadProgram: params.uploadProgram,
        targetAccount: params.targetAccount,
        payer: params.payer,
        seed: params.seed,
        offset: 0,
        chunk: new Uint8Array(len),
      }),
    );
    return buildUnsignedTransaction({
      feePayer: params.feePayer,
      lifetime: { blockhash: SYSTEM_PROGRAM_ID, lastValidBlockHeight: 0n },
      instructions: ixs,
      checkPacketLimit: false,
    }).length;
  };
  const base = wireLen(probeLen);
  let size = Math.min(cap, Math.max(1, probeLen + (PACKET_BYTES - base)));
  while (size > 1 && wireLen(size) > PACKET_BYTES) {
    size -= 1;
  }
  return size;
}

/**
 * Extracts the primary fee-payer Ed25519 signature (Base58) from signed wire transaction bytes.
 */
export function extractSignatureFromWireTx(signedWireTx: Uint8Array): string {
  if (signedWireTx.length < 65 || signedWireTx[0] === 0) {
    throw new SolmathStarkError('INVALID_SIGNED_TX', 'Signed wire transaction is missing its fee-payer signature.', {
      stage: 'tx',
    });
  }
  return base58Decoder.decode(signedWireTx.subarray(1, 65));
}

/**
 * Signs a list of unsigned transactions in ONE wallet prompt if the signer supports
 * batch signing (`signAllTransactions`), or sequentially one by one otherwise.
 */
export async function signTransactionBatch(
  signer: SolmathSigner,
  unsignedTxs: readonly Uint8Array[],
): Promise<{ signedTxs: Uint8Array[]; walletPrompts: number }> {
  if (unsignedTxs.length === 0) {
    return { signedTxs: [], walletPrompts: 0 };
  }
  if (signer.supportsBatchSign && typeof signer.signAllTransactions === 'function') {
    const signedTxs = await signer.signAllTransactions(unsignedTxs);
    return { signedTxs, walletPrompts: 1 };
  }
  const signedTxs: Uint8Array[] = [];
  for (const tx of unsignedTxs) {
    signedTxs.push(await signer.signTransaction(tx));
  }
  return { signedTxs, walletPrompts: unsignedTxs.length };
}
