import {
  createKeyPairSignerFromBytes,
  createKeyPairSignerFromPrivateKeyBytes,
  generateKeyPairSigner,
  getTransactionDecoder,
  getTransactionEncoder,
  partiallySignTransaction,
  signBytes,
  type Address,
  type KeyPairSigner,
} from '@solana/kit';
import type { Wallet, WalletAccount } from '@wallet-standard/base';
import { WalletError } from './errors.js';
import type { SolmathSigner, ClusterName } from './types.js';

const txDecoder = getTransactionDecoder();
const txEncoder = getTransactionEncoder();

export interface SolanaSignTransactionInput {
  readonly account: WalletAccount;
  readonly transaction: Uint8Array;
  readonly chain?: `${string}:${string}`;
}

export interface SolanaSignTransactionOutput {
  readonly signedTransaction: Uint8Array;
}

export interface SolanaSignTransactionFeature {
  readonly 'solana:signTransaction': {
    readonly version: string;
    readonly supportedTransactionVersions: readonly ('legacy' | 0)[];
    readonly signTransaction: (
      ...inputs: readonly SolanaSignTransactionInput[]
    ) => Promise<readonly SolanaSignTransactionOutput[]>;
  };
}

export interface SolanaSignMessageInput {
  readonly account: WalletAccount;
  readonly message: Uint8Array;
}

export interface SolanaSignMessageOutput {
  readonly signedMessage: Uint8Array;
  readonly signature: Uint8Array;
}

export interface SolanaSignMessageFeature {
  readonly 'solana:signMessage': {
    readonly version: string;
    readonly signMessage: (
      ...inputs: readonly SolanaSignMessageInput[]
    ) => Promise<readonly SolanaSignMessageOutput[]>;
  };
}

function clusterToWalletStandardChain(cluster?: ClusterName): `${string}:${string}` | undefined {
  if (cluster === 'devnet') return 'solana:devnet';
  if (cluster === 'localnet') return 'solana:localnet';
  return undefined;
}

/**
 * Wraps any Wallet Standard compatible browser wallet (Phantom, Solflare, Backpack, etc.)
 * as a `SolmathSigner`.
 *
 * Uses `solana:signTransaction(...inputs)` with all transactions in one call when
 * `batchSign` is enabled (the default), so wallets that support multi-transaction signing
 * ask the user for a single approval. Pass `batchSign: false` for wallets that only accept
 * one transaction per `signTransaction` call.
 */
export function fromWalletStandard(
  wallet: Pick<Wallet, 'name' | 'features' | 'accounts'>,
  account?: WalletAccount,
  options?: { cluster?: ClusterName; batchSign?: boolean },
): SolmathSigner {
  const chosen = account ?? wallet.accounts[0];
  if (!chosen) {
    throw new WalletError('WALLET_NO_ACCOUNT', `Wallet "${wallet.name}" has no connected account.`);
  }
  const feature = (wallet.features as Partial<SolanaSignTransactionFeature>)['solana:signTransaction'];
  if (!feature || typeof feature.signTransaction !== 'function') {
    throw new WalletError(
      'WALLET_UNSUPPORTED',
      `Wallet "${wallet.name}" does not expose the Wallet Standard solana:signTransaction feature.`,
    );
  }
  const chain = clusterToWalletStandardChain(options?.cluster);
  const supportsBatchSign = options?.batchSign ?? true;

  const signTransaction = async (txBytes: Uint8Array): Promise<Uint8Array> => {
    try {
      const outputs = await feature.signTransaction({
        account: chosen,
        transaction: txBytes,
        ...(chain ? { chain } : {}),
      });
      if (!outputs[0]?.signedTransaction) {
        throw new WalletError('WALLET_EMPTY_RESPONSE', `Wallet "${wallet.name}" returned no signed transaction.`);
      }
      return new Uint8Array(outputs[0].signedTransaction);
    } catch (err) {
      if (err instanceof WalletError) throw err;
      throw new WalletError(
        'WALLET_SIGN_FAILED',
        `Wallet "${wallet.name}" rejected or failed to sign the transaction: ${err instanceof Error ? err.message : String(err)}`,
        { cause: err },
      );
    }
  };

  const signMessageFeature = (wallet.features as Partial<SolanaSignMessageFeature>)['solana:signMessage'];
  const signer: SolmathSigner = {
    address: chosen.address as Address,
    supportsBatchSign,
    signTransaction,
    ...(signMessageFeature && typeof signMessageFeature.signMessage === 'function'
      ? {
          async signMessage(message: Uint8Array): Promise<Uint8Array> {
            try {
              const outputs = await signMessageFeature.signMessage({ account: chosen, message });
              if (!outputs[0]?.signature) {
                throw new WalletError('WALLET_EMPTY_RESPONSE', `Wallet "${wallet.name}" returned no message signature.`);
              }
              return new Uint8Array(outputs[0].signature);
            } catch (err) {
              if (err instanceof WalletError) throw err;
              throw new WalletError(
                'WALLET_SIGN_MESSAGE_FAILED',
                `Wallet "${wallet.name}" rejected or failed to sign message: ${err instanceof Error ? err.message : String(err)}`,
                { cause: err },
              );
            }
          },
        }
      : {}),
    ...(supportsBatchSign
      ? {
          async signAllTransactions(txBytesList: readonly Uint8Array[]): Promise<Uint8Array[]> {
            if (txBytesList.length === 0) return [];
            try {
              const inputs: SolanaSignTransactionInput[] = txBytesList.map((tx) => ({
                account: chosen,
                transaction: tx,
                ...(chain ? { chain } : {}),
              }));
              const outputs = await feature.signTransaction(...inputs);
              if (outputs.length !== txBytesList.length) {
                throw new WalletError(
                  'WALLET_BATCH_LENGTH_MISMATCH',
                  `Wallet "${wallet.name}" returned ${outputs.length} signed transactions for ${txBytesList.length} inputs.`,
                );
              }
              return outputs.map((o) => new Uint8Array(o.signedTransaction));
            } catch (err) {
              if (err instanceof WalletError) throw err;
              throw new WalletError(
                'WALLET_BATCH_SIGN_FAILED',
                `Wallet "${wallet.name}" failed to batch-sign ${txBytesList.length} transactions: ${err instanceof Error ? err.message : String(err)}`,
                { cause: err },
              );
            }
          },
        }
      : {}),
  };
  return signer;
}

/**
 * Wraps an `@solana/kit` `KeyPairSigner` as a `SolmathSigner` (used in Node scripts and tests).
 */
export function fromKeyPairSigner(
  keyPairSigner: KeyPairSigner,
  options?: { supportsBatchSign?: boolean },
): SolmathSigner {
  const supportsBatchSign = options?.supportsBatchSign ?? true;
  const signOne = async (txBytes: Uint8Array): Promise<Uint8Array> => {
    const decoded = txDecoder.decode(txBytes);
    const signed = await partiallySignTransaction([keyPairSigner.keyPair], decoded);
    return new Uint8Array(txEncoder.encode(signed));
  };
  const signer: SolmathSigner = {
    address: keyPairSigner.address,
    supportsBatchSign,
    signTransaction: signOne,
    async signMessage(message: Uint8Array): Promise<Uint8Array> {
      const sig = await signBytes(keyPairSigner.keyPair.privateKey, message);
      return new Uint8Array(sig);
    },
    ...(supportsBatchSign
      ? {
          async signAllTransactions(txBytesList: readonly Uint8Array[]): Promise<Uint8Array[]> {
            return Promise.all(txBytesList.map((tx) => signOne(tx)));
          },
        }
      : {}),
  };
  return signer;
}

/**
 * Creates a `SolmathSigner` from a 64-byte Solana secret keypair (standard JSON keypair format)
 * or a 32-byte Ed25519 private key seed.
 */
export async function createKeypairSigner(
  secretKeyOrSeed: Uint8Array,
  options?: { supportsBatchSign?: boolean },
): Promise<SolmathSigner> {
  const kp =
    secretKeyOrSeed.length === 64
      ? await createKeyPairSignerFromBytes(secretKeyOrSeed)
      : secretKeyOrSeed.length === 32
        ? await createKeyPairSignerFromPrivateKeyBytes(secretKeyOrSeed)
        : (() => {
            throw new WalletError(
              'INVALID_KEYPAIR',
              `Expected a 64-byte keypair or 32-byte private key seed, got ${secretKeyOrSeed.length} bytes.`,
            );
          })();
  return fromKeyPairSigner(kp, options);
}

/**
 * Generates a fresh random Ed25519 `SolmathSigner` (useful for tests and throwaway devnet runs).
 */
export async function generateTestSigner(options?: { supportsBatchSign?: boolean }): Promise<SolmathSigner> {
  const kp = await generateKeyPairSigner();
  return fromKeyPairSigner(kp, options);
}
