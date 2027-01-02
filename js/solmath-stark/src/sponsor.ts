import type { Address } from '@solana/kit';
import type { SolmathSigner, FeeSponsor, FeeSponsorContext } from './types.js';

export interface FeeSponsorCallRecord {
  kind: FeeSponsorContext['kind'];
  airIdHex: string;
  userAddress: Address;
  sessionAddress?: Address;
  transactionCount: number;
  timestamp: number;
}

export interface KeypairFeeSponsorOptions {
  /** Optional policy hook invoked before co-signing; throw to reject sponsorship. */
  beforeSponsor?: (context: FeeSponsorContext, txCount: number) => Promise<void> | void;
}

export interface KeypairFeeSponsor extends FeeSponsor {
  /** Audit log of every sponsorship call handled by this test double. */
  readonly calls: FeeSponsorCallRecord[];
  /** Total number of wire transactions co-signed by this test double. */
  readonly sponsoredTransactionCount: number;
}

/**
 * In-memory `FeeSponsor` test double backed by a local `SolmathSigner` (e.g. a keypair
 * signer in unit/LiteSVM tests). Not a remote relayer service.
 */
export function createKeypairFeeSponsor(
  signer: SolmathSigner,
  options: KeypairFeeSponsorOptions = {},
): KeypairFeeSponsor {
  const calls: FeeSponsorCallRecord[] = [];
  let txCount = 0;

  return {
    address: signer.address,
    get calls() {
      return calls;
    },
    get sponsoredTransactionCount() {
      return txCount;
    },
    async sponsorTransaction(txBytes: Uint8Array, context: FeeSponsorContext): Promise<Uint8Array> {
      await options.beforeSponsor?.(context, 1);
      const signed = await signer.signTransaction(txBytes);
      txCount += 1;
      calls.push({
        kind: context.kind,
        airIdHex: context.airIdHex,
        userAddress: context.userAddress,
        sessionAddress: context.sessionAddress,
        transactionCount: 1,
        timestamp: Date.now(),
      });
      return signed;
    },
    async sponsorAllTransactions(
      txBytesList: readonly Uint8Array[],
      context: FeeSponsorContext,
    ): Promise<Uint8Array[]> {
      if (txBytesList.length === 0) return [];
      await options.beforeSponsor?.(context, txBytesList.length);
      const signed =
        typeof signer.signAllTransactions === 'function'
          ? await signer.signAllTransactions(txBytesList)
          : await Promise.all(txBytesList.map((tx) => signer.signTransaction(tx)));
      txCount += signed.length;
      calls.push({
        kind: context.kind,
        airIdHex: context.airIdHex,
        userAddress: context.userAddress,
        sessionAddress: context.sessionAddress,
        transactionCount: signed.length,
        timestamp: Date.now(),
      });
      return signed;
    },
  };
}
