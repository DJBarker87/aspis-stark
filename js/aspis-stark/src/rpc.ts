import { createSolanaRpcFromTransport, type Address, type RpcTransport } from '@solana/kit';
import { fromBase64 } from './bytes.js';
import { RpcError } from './errors.js';
import type { Commitment, RpcLike } from './types.js';

const TRANSIENT_RPC_CODES = new Set([-32005, -32004, -32014, -32019, 429]);

function sleep(ms: number): Promise<void> {
  return new Promise((resolve) => setTimeout(resolve, ms));
}

/**
 * Minimal browser- and Node-compatible JSON-RPC transport that sends only
 * `Content-Type: application/json` (avoids CORS preflight rejections caused by
 * extra custom headers on strict RPC proxies and local validators), with
 * polite exponential backoff on HTTP 429 / 5xx and transient JSON-RPC codes.
 * The endpoint URL is never included in error messages.
 */
function createCleanJsonRpcTransport(endpointUrl: string, maxRetries = 4): RpcTransport {
  return async <TResponse>({ payload, signal }: { payload: unknown; signal?: AbortSignal }): Promise<TResponse> => {
    const body = JSON.stringify(payload, (_k, v) => (typeof v === 'bigint' ? Number(v) : v));
    let lastErr: unknown;
    for (let attempt = 0; attempt <= maxRetries; attempt++) {
      if (attempt > 0) {
        const delayMs = Math.min(2_000, 150 * (1 << (attempt - 1)));
        await sleep(delayMs);
      }
      let res: Response;
      try {
        res = await fetch(endpointUrl, {
          method: 'POST',
          headers: { 'Content-Type': 'application/json' },
          body,
          signal,
        });
      } catch (err) {
        lastErr = err;
        if (signal?.aborted || attempt === maxRetries) {
          throw new Error(`RPC transport error: ${err instanceof Error ? err.message : 'connection failed'}`);
        }
        continue;
      }
      if (res.status === 429 || res.status >= 500) {
        lastErr = new Error(`HTTP ${res.status} ${res.statusText}`);
        if (attempt < maxRetries) continue;
        throw lastErr;
      }
      if (!res.ok) {
        throw new Error(`HTTP ${res.status} ${res.statusText}`);
      }
      const json = (await res.json()) as Record<string, unknown>;
      const rpcErr = json['error'] as { code?: number; message?: string } | null | undefined;
      if (rpcErr && typeof rpcErr === 'object' && typeof rpcErr.code === 'number' && TRANSIENT_RPC_CODES.has(rpcErr.code)) {
        lastErr = new Error(`RPC ${rpcErr.code}: ${rpcErr.message ?? 'transient error'}`);
        if (attempt < maxRetries) continue;
      }
      return json as TResponse;
    }
    throw lastErr instanceof Error ? lastErr : new Error('RPC request failed');
  };
}

/**
 * Adapts a Solana JSON-RPC endpoint URL via `@solana/kit`'s `createSolanaRpcFromTransport`
 * into `RpcLike`, caching fixed-size rent-exemption minima per cluster connection.
 */
export function createKitRpc(endpointUrl: string, defaultCommitment: Commitment = 'confirmed'): RpcLike {
  const rpc = createSolanaRpcFromTransport(createCleanJsonRpcTransport(endpointUrl));
  const rentCache = new Map<number, bigint>();

  const parseReturnDataField = (
    rd: { programId?: string; data?: readonly [string, string] | [string, string] } | null | undefined,
  ): { programId: string; data: Uint8Array } | null => {
    if (!rd || !rd.programId || !rd.data) return null;
    const b64 = rd.data[0];
    if (typeof b64 !== 'string') return null;
    return { programId: rd.programId, data: fromBase64(b64) };
  };

  return {
    async getLatestBlockhash() {
      try {
        const res = await rpc.getLatestBlockhash({ commitment: defaultCommitment }).send();
        return {
          blockhash: res.value.blockhash,
          lastValidBlockHeight: BigInt(res.value.lastValidBlockHeight),
        };
      } catch (err) {
        throw new RpcError('RPC_BLOCKHASH_FAILED', `Failed to fetch latest blockhash: ${err instanceof Error ? err.message : String(err)}`, {
          stage: 'rpc',
          cause: err,
        });
      }
    },

    async getAccountInfo(address: Address, commitment: Commitment = defaultCommitment) {
      try {
        const res = await rpc.getAccountInfo(address, { encoding: 'base64', commitment }).send();
        const v = res.value;
        if (!v) return null;
        const raw = Array.isArray(v.data) ? fromBase64(String(v.data[0])) : new Uint8Array();
        return {
          data: raw,
          owner: v.owner as Address,
          lamports: BigInt(v.lamports),
          executable: Boolean(v.executable),
        };
      } catch (err) {
        throw new RpcError('RPC_ACCOUNT_FAILED', `Failed to read account ${address}: ${err instanceof Error ? err.message : String(err)}`, {
          stage: 'rpc',
          cause: err,
        });
      }
    },

    async getMinimumBalanceForRentExemption(dataLength: number) {
      const cached = rentCache.get(dataLength);
      if (cached !== undefined) return cached;
      try {
        const lamports = await rpc.getMinimumBalanceForRentExemption(BigInt(dataLength), { commitment: defaultCommitment }).send();
        const val = BigInt(lamports);
        rentCache.set(dataLength, val);
        return val;
      } catch (err) {
        throw new RpcError('RPC_RENT_FAILED', `Failed to query rent exemption for ${dataLength} bytes: ${err instanceof Error ? err.message : String(err)}`, {
          stage: 'rpc',
          cause: err,
        });
      }
    },

    async simulateTransaction(txBase64: string) {
      try {
        // eslint-disable-next-line @typescript-eslint/no-explicit-any
        const res = await (rpc.simulateTransaction as any)(txBase64, {
          encoding: 'base64',
          commitment: defaultCommitment,
          replaceRecentBlockhash: true,
          sigVerify: false,
        }).send();
        const v = res.value;
        return {
          err: v.err ?? null,
          logs: Array.isArray(v.logs) ? (v.logs as string[]) : [],
          unitsConsumed: v.unitsConsumed != null ? BigInt(v.unitsConsumed) : undefined,
          returnData: parseReturnDataField(v.returnData),
        };
      } catch (err) {
        throw new RpcError('RPC_SIMULATE_FAILED', `Transaction simulation RPC failed: ${err instanceof Error ? err.message : String(err)}`, {
          stage: 'rpc',
          cause: err,
        });
      }
    },

    async sendTransaction(txBase64: string, options?: { skipPreflight?: boolean; maxRetries?: number }) {
      try {
        // eslint-disable-next-line @typescript-eslint/no-explicit-any
        const sig = await (rpc.sendTransaction as any)(txBase64, {
          encoding: 'base64',
          skipPreflight: options?.skipPreflight ?? true,
          preflightCommitment: defaultCommitment,
          maxRetries: options?.maxRetries !== undefined ? BigInt(options.maxRetries) : 0n,
        }).send();
        return String(sig);
      } catch (err) {
        throw new RpcError('RPC_SEND_FAILED', `Failed to send transaction: ${err instanceof Error ? err.message : String(err)}`, {
          stage: 'rpc',
          cause: err,
        });
      }
    },

    async getSignatureStatuses(signatures: string[], options?: { searchTransactionHistory?: boolean }) {
      if (signatures.length === 0) return [];
      try {
        // Default `searchTransactionHistory: false` queries the validator's hot in-memory status
        // cache instead of archival history, cutting devnet poll RTT by 200-500 ms.
        // eslint-disable-next-line @typescript-eslint/no-explicit-any
        const res = await (rpc.getSignatureStatuses as any)(signatures, {
          searchTransactionHistory: options?.searchTransactionHistory ?? false,
        }).send();
        return (res.value as Array<Record<string, unknown> | null>).map((item) => {
          if (!item) return null;
          return {
            slot: BigInt(item['slot'] as number | bigint),
            confirmations: item['confirmations'] == null ? null : Number(item['confirmations']),
            err: item['err'] ?? null,
            confirmationStatus: (item['confirmationStatus'] as 'processed' | 'confirmed' | 'finalized' | null) ?? null,
          };
        });
      } catch (err) {
        throw new RpcError('RPC_STATUS_FAILED', `Failed to poll signature statuses: ${err instanceof Error ? err.message : String(err)}`, {
          stage: 'rpc',
          cause: err,
        });
      }
    },

    async getTransaction(signature: string, commitment: Commitment = defaultCommitment) {
      try {
        // eslint-disable-next-line @typescript-eslint/no-explicit-any
        const res = await (rpc.getTransaction as any)(signature, {
          encoding: 'json',
          commitment: commitment === 'processed' ? 'confirmed' : commitment,
          maxSupportedTransactionVersion: 0,
        }).send();
        if (!res) return null;
        const meta = res.meta ?? {};
        return {
          slot: BigInt(res.slot),
          err: meta.err ?? null,
          fee: BigInt(meta.fee ?? 0),
          computeUnitsConsumed: meta.computeUnitsConsumed != null ? BigInt(meta.computeUnitsConsumed) : undefined,
          logs: Array.isArray(meta.logMessages) ? (meta.logMessages as string[]) : [],
          returnData: parseReturnDataField(meta.returnData),
        };
      } catch (err) {
        throw new RpcError('RPC_GET_TX_FAILED', `Failed to fetch transaction ${signature}: ${err instanceof Error ? err.message : String(err)}`, {
          stage: 'rpc',
          cause: err,
        });
      }
    },

    async getBlockHeight(commitment: Commitment = defaultCommitment) {
      const h = await rpc.getBlockHeight({ commitment }).send();
      return BigInt(h);
    },

    async getBalance(address: Address, commitment: Commitment = defaultCommitment) {
      try {
        const res = await rpc.getBalance(address, { commitment }).send();
        return BigInt(res.value);
      } catch (err) {
        throw new RpcError('RPC_BALANCE_FAILED', `Failed to read balance for ${address}: ${err instanceof Error ? err.message : String(err)}`, {
          stage: 'rpc',
          cause: err,
        });
      }
    },
  };
}
