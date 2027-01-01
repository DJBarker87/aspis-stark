import type { Commitment } from './types.js';

export interface SignatureNotification {
  slot: bigint;
  err: unknown;
}

export interface SignatureWatcher {
  readonly connected: boolean;
  /** Opens the WebSocket with a bounded timeout; returns false if unavailable. */
  connect(timeoutMs?: number): Promise<boolean>;
  /**
   * Registers a callback for `signature` at `commitment`.
   * Sends `signatureSubscribe` immediately if connected; safe no-op otherwise.
   */
  watch(signature: string, callback: (notif: SignatureNotification) => void): void;
  /** Stops tracking a signature (e.g. once confirmed via HTTP polling). */
  unwatch(signature: string): void;
  /** Closes the WebSocket cleanly. */
  close(): void;
}

/**
 * Derives a Solana WebSocket endpoint URL from an HTTP(S) JSON-RPC URL.
 * Returns `undefined` for non-HTTP URLs. Never throws or logs the URL.
 */
export function deriveWsUrl(httpUrl: string): string | undefined {
  try {
    const u = new URL(httpUrl);
    if (u.protocol === 'https:') {
      u.protocol = 'wss:';
      return u.toString();
    }
    if (u.protocol === 'http:') {
      u.protocol = 'ws:';
      // Local solana-test-validator exposes WS on rpcPort + 1, whereas standard
      // proxies/hosted endpoints use the same port. Only leave port unchanged here;
      // callers with custom WS ports can pass `wsUrl` explicitly.
      return u.toString();
    }
    return undefined;
  } catch {
    return undefined;
  }
}

/**
 * Lightweight zero-dependency Solana JSON-RPC WebSocket `signatureSubscribe` multiplexer.
 *
 * Uses standard `globalThis.WebSocket` (built into all modern browsers and Node.js >= 22).
 * Degrades silently to a no-op if WebSocket is unavailable or fails to connect, so the
 * caller's batched `getSignatureStatuses` poller always guarantees completion.
 */
export function createSignatureWatcher(wsUrl: string, commitment: Commitment): SignatureWatcher {
  let ws: WebSocket | null = null;
  let isConnected = false;
  let isClosed = false;
  let nextReqId = 1;

  // Map request id -> signature
  const pendingReqIdToSig = new Map<number, string>();
  // Map subscription id -> signature
  const subIdToSig = new Map<number, string>();
  // Map signature -> callback
  const callbacks = new Map<string, (notif: SignatureNotification) => void>();
  // Map signature -> subscription id (for unsubscribe)
  const sigToSubId = new Map<string, number>();

  function sendSubscribe(signature: string): void {
    if (!ws || !isConnected || isClosed) return;
    const reqId = nextReqId++;
    pendingReqIdToSig.set(reqId, signature);
    try {
      ws.send(
        JSON.stringify({
          jsonrpc: '2.0',
          id: reqId,
          method: 'signatureSubscribe',
          params: [signature, { commitment, enableReceivedNotification: false }],
        }),
      );
    } catch {
      pendingReqIdToSig.delete(reqId);
    }
  }

  function sendUnsubscribe(subId: number): void {
    if (!ws || !isConnected || isClosed) return;
    try {
      ws.send(
        JSON.stringify({
          jsonrpc: '2.0',
          id: nextReqId++,
          method: 'signatureUnsubscribe',
          params: [subId],
        }),
      );
    } catch {
      // Ignore cleanup errors.
    }
  }

  return {
    get connected(): boolean {
      return isConnected && !isClosed;
    },

    async connect(timeoutMs = 1_500): Promise<boolean> {
      if (isClosed) return false;
      if (isConnected) return true;
      if (typeof globalThis.WebSocket !== 'function') return false;

      return new Promise<boolean>((resolve) => {
        let settled = false;
        const finish = (ok: boolean): void => {
          if (settled) return;
          settled = true;
          clearTimeout(timer);
          resolve(ok);
        };

        let socket: WebSocket;
        try {
          socket = new globalThis.WebSocket(wsUrl);
        } catch {
          finish(false);
          return;
        }
        ws = socket;

        const timer = setTimeout(() => {
          if (!isConnected) {
            try {
              socket.close();
            } catch {
              // Ignore.
            }
            finish(false);
          }
        }, timeoutMs);

        socket.addEventListener('open', () => {
          if (isClosed) {
            try {
              socket.close();
            } catch {
              // Ignore.
            }
            finish(false);
            return;
          }
          isConnected = true;
          // Flush any signatures watched before open completed.
          for (const sig of callbacks.keys()) {
            sendSubscribe(sig);
          }
          finish(true);
        });

        socket.addEventListener('error', () => {
          isConnected = false;
          finish(false);
        });

        socket.addEventListener('close', () => {
          isConnected = false;
          finish(false);
        });

        socket.addEventListener('message', (event) => {
          if (isClosed) return;
          let msg: Record<string, unknown>;
          try {
            msg = JSON.parse(typeof event.data === 'string' ? event.data : String(event.data)) as Record<
              string,
              unknown
            >;
          } catch {
            return;
          }
          // Subscription confirmation reply: { id, result: subId }
          if (typeof msg['id'] === 'number' && typeof msg['result'] === 'number') {
            const sig = pendingReqIdToSig.get(msg['id']);
            pendingReqIdToSig.delete(msg['id']);
            if (sig) {
              if (callbacks.has(sig)) {
                subIdToSig.set(msg['result'], sig);
                sigToSubId.set(sig, msg['result']);
              } else {
                sendUnsubscribe(msg['result']);
              }
            }
            return;
          }
          // signatureNotification push
          if (msg['method'] === 'signatureNotification' && msg['params'] && typeof msg['params'] === 'object') {
            const p = msg['params'] as Record<string, unknown>;
            const subId = typeof p['subscription'] === 'number' ? p['subscription'] : undefined;
            if (subId === undefined) return;
            const sig = subIdToSig.get(subId);
            if (!sig) return;
            subIdToSig.delete(subId);
            sigToSubId.delete(sig);
            const cb = callbacks.get(sig);
            callbacks.delete(sig);
            if (cb && p['result'] && typeof p['result'] === 'object') {
              const res = p['result'] as Record<string, unknown>;
              const ctx = (res['context'] as Record<string, unknown> | undefined) ?? {};
              const val = (res['value'] as Record<string, unknown> | undefined) ?? {};
              const slot = BigInt((ctx['slot'] as number | bigint | undefined) ?? 0);
              cb({ slot, err: val['err'] ?? null });
            }
          }
        });
      });
    },

    watch(signature: string, callback: (notif: SignatureNotification) => void): void {
      if (isClosed) return;
      callbacks.set(signature, callback);
      if (isConnected) {
        sendSubscribe(signature);
      }
    },

    unwatch(signature: string): void {
      callbacks.delete(signature);
      const subId = sigToSubId.get(signature);
      if (subId !== undefined) {
        sigToSubId.delete(signature);
        subIdToSig.delete(subId);
        sendUnsubscribe(subId);
      }
    },

    close(): void {
      if (isClosed) return;
      isClosed = true;
      isConnected = false;
      callbacks.clear();
      pendingReqIdToSig.clear();
      subIdToSig.clear();
      sigToSubId.clear();
      if (ws) {
        try {
          ws.close();
        } catch {
          // Ignore.
        }
        ws = null;
      }
    },
  };
}
