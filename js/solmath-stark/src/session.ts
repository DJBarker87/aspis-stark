import { createKeyPairSignerFromPrivateKeyBytes, type Address } from '@solana/kit';
import { fromBase64, sha256, toBase64, utf8Bytes } from './bytes.js';
import {
  DEFAULT_SESSION_FEE_MARGIN_LAMPORTS,
  LAMPORTS_PER_SIGNATURE,
  SMALL_COMPUTE_UNITS,
  WRITE_COMPUTE_UNITS,
} from './constants.js';
import { WalletError } from './errors.js';
import { fromKeyPairSigner } from './signer.js';
import type {
  SolmathSigner,
  EncryptedSessionEnvelope,
  PersistedSessionRecord,
  SessionKeyProtector,
  SessionRecoveryMode,
  SessionStore,
} from './types.js';

const AAD_PREFIX = 'aspis-stark-session-v1:';
const WALLET_SIG_DOMAIN = 'aspis-stark:session-recovery-v1:';
const DEFAULT_STORAGE_PREFIX = 'aspis-stark:session:v1:';
const DEFAULT_IDB_NAME = 'aspis-stark-session-keys-v1';
const DEFAULT_IDB_STORE = 'wrapping-keys';

function sessionAad(ownerAddress: Address, sessionAddress: Address): Uint8Array<ArrayBuffer> {
  const bytes = utf8Bytes(`${AAD_PREFIX}${ownerAddress}:${sessionAddress}`);
  const out = new Uint8Array(new ArrayBuffer(bytes.byteLength));
  out.set(bytes);
  return out;
}

function toArrayBufferView(bytes: Uint8Array): Uint8Array<ArrayBuffer> {
  const copy = new Uint8Array(new ArrayBuffer(bytes.byteLength));
  copy.set(bytes);
  return copy;
}

/**
 * In-memory ephemeral Ed25519 session key.
 *
 * Security invariants:
 * - Secret seed bytes are held in a private field and never exposed through
 *   `toJSON()`, `toString()`, or Node `util.inspect`.
 * - Secret bytes never leave the page and are never logged.
 * - Call `zeroize()` once the session is swept or discarded.
 */
export class EphemeralSessionKey {
  readonly address: Address;
  readonly signer: SolmathSigner;
  #seed: Uint8Array;
  #innerSigner: SolmathSigner | null;
  #zeroized = false;

  private constructor(address: Address, innerSigner: SolmathSigner, seed: Uint8Array) {
    this.address = address;
    this.#innerSigner = innerSigner;
    this.#seed = seed;
    const assertLive = (): SolmathSigner => {
      if (this.#zeroized || !this.#innerSigner) {
        throw new WalletError('SESSION_KEY_ZEROIZED', 'Cannot sign with a zeroized session key.');
      }
      return this.#innerSigner;
    };
    this.signer = {
      address,
      supportsBatchSign: innerSigner.supportsBatchSign,
      async signTransaction(unsignedTx) {
        return assertLive().signTransaction(unsignedTx);
      },
      async signAllTransactions(unsignedTxs) {
        const s = assertLive();
        if (typeof s.signAllTransactions === 'function') {
          return s.signAllTransactions(unsignedTxs);
        }
        const out: Uint8Array[] = [];
        for (const tx of unsignedTxs) {
          out.push(await assertLive().signTransaction(tx));
        }
        return out;
      },
      async signMessage(message) {
        const s = assertLive();
        if (typeof s.signMessage !== 'function') {
          throw new WalletError('SIGN_MESSAGE_UNSUPPORTED', 'Underlying session signer does not support signMessage.');
        }
        return s.signMessage(message);
      },
    };
  }

  static async generate(): Promise<EphemeralSessionKey> {
    const seed = new Uint8Array(32);
    globalThis.crypto.getRandomValues(seed);
    try {
      return await EphemeralSessionKey.fromSeed(seed);
    } finally {
      seed.fill(0);
    }
  }

  static async fromSeed(seed: Uint8Array): Promise<EphemeralSessionKey> {
    if (seed.length !== 32) {
      throw new WalletError('INVALID_SESSION_SEED', `Expected 32-byte session seed, got ${seed.length}.`);
    }
    const ownSeed = new Uint8Array(32);
    ownSeed.set(seed);
    const kp = await createKeyPairSignerFromPrivateKeyBytes(ownSeed);
    const signer = fromKeyPairSigner(kp, { supportsBatchSign: true });
    return new EphemeralSessionKey(kp.address, signer, ownSeed);
  }

  /**
   * Encrypts the session seed using `protector` so it can be persisted safely across reloads.
   */
  async wrap(protector: SessionKeyProtector, ownerAddress: Address): Promise<EncryptedSessionEnvelope> {
    if (this.#zeroized) {
      throw new WalletError('SESSION_KEY_ZEROIZED', 'Cannot wrap a zeroized session key.');
    }
    return protector.wrap(this.#seed, { ownerAddress, sessionAddress: this.address });
  }

  /** Overwrites the in-memory secret seed bytes with zeros and disables signing. */
  zeroize(): void {
    this.#seed.fill(0);
    this.#innerSigner = null;
    this.#zeroized = true;
  }

  get isZeroized(): boolean {
    return this.#zeroized;
  }

  toJSON(): Record<string, string> {
    return { sessionAddress: this.address, secret: '[REDACTED]' };
  }

  toString(): string {
    return `EphemeralSessionKey(${this.address}, secret=[REDACTED])`;
  }

  [Symbol.for('nodejs.util.inspect.custom')](): string {
    return this.toString();
  }
}

async function aesGcmEncrypt(
  key: CryptoKey,
  seed: Uint8Array,
  ownerAddress: Address,
  sessionAddress: Address,
): Promise<{ ivBase64: string; ciphertextBase64: string }> {
  const iv = new Uint8Array(new ArrayBuffer(12));
  globalThis.crypto.getRandomValues(iv);
  const ct = await globalThis.crypto.subtle.encrypt(
    { name: 'AES-GCM', iv, additionalData: sessionAad(ownerAddress, sessionAddress) },
    key,
    toArrayBufferView(seed),
  );
  return {
    ivBase64: toBase64(iv),
    ciphertextBase64: toBase64(new Uint8Array(ct)),
  };
}

async function aesGcmDecrypt(
  key: CryptoKey,
  envelope: EncryptedSessionEnvelope,
  ownerAddress: Address,
  sessionAddress: Address,
): Promise<Uint8Array> {
  try {
    const iv = toArrayBufferView(fromBase64(envelope.ivBase64));
    const ct = toArrayBufferView(fromBase64(envelope.ciphertextBase64));
    const plain = await globalThis.crypto.subtle.decrypt(
      { name: 'AES-GCM', iv, additionalData: sessionAad(ownerAddress, sessionAddress) },
      key,
      ct,
    );
    const seed = new Uint8Array(plain);
    if (seed.length !== 32) {
      seed.fill(0);
      throw new Error(`Unexpected decrypted seed length ${seed.length}`);
    }
    return seed;
  } catch (err) {
    throw new WalletError(
      'SESSION_DECRYPT_FAILED',
      `Failed to decrypt persisted session key for ${sessionAddress}: ${err instanceof Error ? err.message : String(err)}`,
      { cause: err },
    );
  }
}

/**
 * In-memory `SessionStore` (suitable for Node.js, server scripts, and reload simulation tests).
 */
export function createMemorySessionStore(): SessionStore {
  const map = new Map<Address, PersistedSessionRecord>();
  return {
    save(record) {
      map.set(record.sessionAddress, structuredClone(record));
    },
    load(sessionAddress) {
      const rec = map.get(sessionAddress);
      return rec ? structuredClone(rec) : null;
    },
    list(ownerAddress) {
      const out: PersistedSessionRecord[] = [];
      for (const rec of map.values()) {
        if (!ownerAddress || rec.ownerAddress === ownerAddress) {
          out.push(structuredClone(rec));
        }
      }
      return out.sort((a, b) => a.createdAt - b.createdAt);
    },
    delete(sessionAddress) {
      map.delete(sessionAddress);
    },
  };
}

/**
 * Browser `localStorage`-backed `SessionStore`. Stores ONLY AES-256-GCM ciphertext envelopes
 * and public metadata — never plaintext private keys.
 */
export function createBrowserLocalStorageSessionStore(prefix = DEFAULT_STORAGE_PREFIX): SessionStore {
  const getStorage = (): Storage | null => {
    try {
      return typeof globalThis.localStorage !== 'undefined' ? globalThis.localStorage : null;
    } catch {
      return null;
    }
  };
  return {
    save(record) {
      const ls = getStorage();
      if (!ls) return;
      ls.setItem(`${prefix}${record.sessionAddress}`, JSON.stringify(record));
    },
    load(sessionAddress) {
      const ls = getStorage();
      if (!ls) return null;
      const raw = ls.getItem(`${prefix}${sessionAddress}`);
      if (!raw) return null;
      try {
        return JSON.parse(raw) as PersistedSessionRecord;
      } catch {
        return null;
      }
    },
    list(ownerAddress) {
      const ls = getStorage();
      if (!ls) return [];
      const out: PersistedSessionRecord[] = [];
      for (let i = 0; i < ls.length; i++) {
        const k = ls.key(i);
        if (!k || !k.startsWith(prefix)) continue;
        const raw = ls.getItem(k);
        if (!raw) continue;
        try {
          const rec = JSON.parse(raw) as PersistedSessionRecord;
          if (!ownerAddress || rec.ownerAddress === ownerAddress) {
            out.push(rec);
          }
        } catch {
          // Ignore malformed entries.
        }
      }
      return out.sort((a, b) => a.createdAt - b.createdAt);
    },
    delete(sessionAddress) {
      const ls = getStorage();
      if (!ls) return;
      ls.removeItem(`${prefix}${sessionAddress}`);
    },
  };
}

function hasIndexedDb(): boolean {
  try {
    return typeof globalThis.indexedDB !== 'undefined' && globalThis.indexedDB !== null;
  } catch {
    return false;
  }
}

function openKeyDb(dbName: string): Promise<IDBDatabase> {
  return new Promise((resolve, reject) => {
    const req = globalThis.indexedDB.open(dbName, 1);
    req.onupgradeneeded = () => {
      const db = req.result;
      if (!db.objectStoreNames.contains(DEFAULT_IDB_STORE)) {
        db.createObjectStore(DEFAULT_IDB_STORE);
      }
    };
    req.onsuccess = () => resolve(req.result);
    req.onerror = () => reject(req.error ?? new Error('Failed to open IndexedDB'));
  });
}

async function idbPutKey(dbName: string, keyId: string, key: CryptoKey): Promise<void> {
  const db = await openKeyDb(dbName);
  try {
    await new Promise<void>((resolve, reject) => {
      const tx = db.transaction(DEFAULT_IDB_STORE, 'readwrite');
      tx.objectStore(DEFAULT_IDB_STORE).put(key, keyId);
      tx.oncomplete = () => resolve();
      tx.onerror = () => reject(tx.error ?? new Error('IndexedDB put failed'));
    });
  } finally {
    db.close();
  }
}

async function idbGetKey(dbName: string, keyId: string): Promise<CryptoKey | null> {
  const db = await openKeyDb(dbName);
  try {
    return await new Promise<CryptoKey | null>((resolve, reject) => {
      const tx = db.transaction(DEFAULT_IDB_STORE, 'readonly');
      const req = tx.objectStore(DEFAULT_IDB_STORE).get(keyId);
      req.onsuccess = () => resolve((req.result as CryptoKey | undefined) ?? null);
      req.onerror = () => reject(req.error ?? new Error('IndexedDB get failed'));
    });
  } finally {
    db.close();
  }
}

async function idbDeleteKey(dbName: string, keyId: string): Promise<void> {
  const db = await openKeyDb(dbName);
  try {
    await new Promise<void>((resolve, reject) => {
      const tx = db.transaction(DEFAULT_IDB_STORE, 'readwrite');
      tx.objectStore(DEFAULT_IDB_STORE).delete(keyId);
      tx.oncomplete = () => resolve();
      tx.onerror = () => reject(tx.error ?? new Error('IndexedDB delete failed'));
    });
  } finally {
    db.close();
  }
}

/**
 * Browser default protector: generates a per-session **non-extractable** AES-256-GCM
 * `CryptoKey` stored in IndexedDB.
 *
 * Advantages:
 * - Requires ZERO additional wallet prompts on the happy path (strictly 1 wallet approval).
 * - Survives page reload or tab crash on the same origin, allowing 0-prompt resume or sweep.
 * - Never exposes raw wrapping key bytes to JavaScript (`extractable: false`) and never
 *   stores plaintext session seeds in `localStorage`.
 */
export function createIndexedDbKeyProtector(dbName = DEFAULT_IDB_NAME): SessionKeyProtector {
  return {
    kdf: 'indexeddb-aes-gcm',
    async wrap(seed, ctx) {
      if (!hasIndexedDb()) {
        throw new WalletError('INDEXEDDB_UNAVAILABLE', 'IndexedDB is not available in this environment.');
      }
      const key = await globalThis.crypto.subtle.generateKey({ name: 'AES-GCM', length: 256 }, false, [
        'encrypt',
        'decrypt',
      ]);
      const keyId = `idb:${ctx.sessionAddress}`;
      await idbPutKey(dbName, keyId, key);
      const { ivBase64, ciphertextBase64 } = await aesGcmEncrypt(key, seed, ctx.ownerAddress, ctx.sessionAddress);
      return {
        version: 1,
        kdf: 'indexeddb-aes-gcm',
        ivBase64,
        ciphertextBase64,
        keyId,
      };
    },
    async unwrap(envelope, ctx) {
      if (!hasIndexedDb()) {
        throw new WalletError('INDEXEDDB_UNAVAILABLE', 'IndexedDB is not available in this environment.');
      }
      const key = await idbGetKey(dbName, envelope.keyId);
      if (!key) {
        throw new WalletError(
          'SESSION_KEY_MISSING',
          `IndexedDB wrapping key "${envelope.keyId}" was not found for session ${ctx.sessionAddress}.`,
        );
      }
      return aesGcmDecrypt(key, envelope, ctx.ownerAddress, ctx.sessionAddress);
    },
    async cleanup(keyId) {
      if (!hasIndexedDb()) return;
      try {
        await idbDeleteKey(dbName, keyId);
      } catch {
        // Best-effort cleanup.
      }
    },
  };
}

/**
 * Wallet-signature protector: derives a deterministic AES-256-GCM wrapping key via
 * `SHA-256(signer.signMessage("aspis-stark:session-recovery-v1:" + ownerAddress))`.
 *
 * Works in both browsers (Wallet Standard `solana:signMessage`) and Node.js keypair signers.
 * Survives IndexedDB deletion as long as the encrypted envelope is preserved.
 */
export function createWalletSignatureKeyProtector(signer: SolmathSigner): SessionKeyProtector {
  let cachedKey: CryptoKey | null = null;
  let cachedOwner: Address | null = null;

  async function deriveKey(ownerAddress: Address): Promise<CryptoKey> {
    if (cachedKey && cachedOwner === ownerAddress) return cachedKey;
    if (typeof signer.signMessage !== 'function') {
      throw new WalletError(
        'WALLET_SIGN_MESSAGE_UNSUPPORTED',
        'Wallet does not support solana:signMessage required for wallet-signature session recovery.',
      );
    }
    const msg = utf8Bytes(`${WALLET_SIG_DOMAIN}${ownerAddress}`);
    const sig = await signer.signMessage(msg);
    const keyMaterial = await sha256(sig);
    const key = await globalThis.crypto.subtle.importKey(
      'raw',
      toArrayBufferView(keyMaterial),
      { name: 'AES-GCM', length: 256 },
      false,
      ['encrypt', 'decrypt'],
    );
    keyMaterial.fill(0);
    cachedKey = key;
    cachedOwner = ownerAddress;
    return key;
  }

  return {
    kdf: 'wallet-signature-aes-gcm',
    async wrap(seed, ctx) {
      const key = await deriveKey(ctx.ownerAddress);
      const { ivBase64, ciphertextBase64 } = await aesGcmEncrypt(key, seed, ctx.ownerAddress, ctx.sessionAddress);
      return {
        version: 1,
        kdf: 'wallet-signature-aes-gcm',
        ivBase64,
        ciphertextBase64,
        keyId: `wallet-sig:${ctx.ownerAddress}`,
      };
    },
    async unwrap(envelope, ctx) {
      const key = await deriveKey(ctx.ownerAddress);
      return aesGcmDecrypt(key, envelope, ctx.ownerAddress, ctx.sessionAddress);
    },
  };
}

/**
 * In-memory non-extractable AES-256-GCM key protector.
 * Used as the fallback in non-browser environments (Node.js) when IndexedDB is absent and
 * `wallet-signature` mode was not explicitly requested, or shared across simulated-reload tests.
 */
export function createEphemeralKeyProtector(): SessionKeyProtector {
  const keys = new Map<string, CryptoKey>();
  return {
    kdf: 'ephemeral-aes-gcm',
    async wrap(seed, ctx) {
      const key = await globalThis.crypto.subtle.generateKey({ name: 'AES-GCM', length: 256 }, false, [
        'encrypt',
        'decrypt',
      ]);
      const keyId = `mem:${ctx.sessionAddress}`;
      keys.set(keyId, key);
      const { ivBase64, ciphertextBase64 } = await aesGcmEncrypt(key, seed, ctx.ownerAddress, ctx.sessionAddress);
      return {
        version: 1,
        kdf: 'ephemeral-aes-gcm',
        ivBase64,
        ciphertextBase64,
        keyId,
      };
    },
    async unwrap(envelope, ctx) {
      const key = keys.get(envelope.keyId);
      if (!key) {
        throw new WalletError(
          'SESSION_KEY_MISSING',
          `Ephemeral wrapping key "${envelope.keyId}" is no longer in memory.`,
        );
      }
      return aesGcmDecrypt(key, envelope, ctx.ownerAddress, ctx.sessionAddress);
    },
    async cleanup(keyId) {
      keys.delete(keyId);
    },
  };
}

const defaultMemoryStore = createMemorySessionStore();
const defaultEphemeralProtector = createEphemeralKeyProtector();

export function resolveDefaultSessionStore(): SessionStore {
  try {
    if (typeof globalThis.localStorage !== 'undefined') {
      return createBrowserLocalStorageSessionStore();
    }
  } catch {
    // Fall back to in-memory store.
  }
  return defaultMemoryStore;
}

export function resolveSessionKeyProtector(
  mode: SessionRecoveryMode,
  signer?: SolmathSigner,
  explicit?: SessionKeyProtector,
  envelopeKdf?: EncryptedSessionEnvelope['kdf'],
): SessionKeyProtector | null {
  if (explicit) return explicit;
  if (envelopeKdf === 'indexeddb-aes-gcm') return createIndexedDbKeyProtector();
  if (envelopeKdf === 'wallet-signature-aes-gcm') {
    if (!signer) {
      throw new WalletError(
        'SIGNER_REQUIRED',
        'A wallet signer supporting signMessage is required to decrypt a wallet-signature session record.',
      );
    }
    return createWalletSignatureKeyProtector(signer);
  }
  if (envelopeKdf === 'ephemeral-aes-gcm') return defaultEphemeralProtector;

  if (mode === 'none') return null;
  if (mode === 'indexeddb') return createIndexedDbKeyProtector();
  if (mode === 'wallet-signature') {
    if (!signer) {
      throw new WalletError('SIGNER_REQUIRED', 'Signer is required for wallet-signature session recovery.');
    }
    return createWalletSignatureKeyProtector(signer);
  }
  // mode === 'auto'
  if (hasIndexedDb()) {
    return createIndexedDbKeyProtector();
  }
  return defaultEphemeralProtector;
}

export interface SessionFundingPlan {
  /** Total lamports transferred from the user's wallet into the ephemeral session key. */
  fundingLamports: bigint;
  /** Proof + optional public-input staging rent (refunded to session key on close, then swept back). */
  stagingRentLamports: bigint;
  /** Minimum 0-byte system account rent floor keeping the session account rent-exempt during writes (swept back). */
  rentFloorLamports: bigint;
  /** Estimated transaction fees paid by the session key (create + writes + verify + close + sweep). */
  estimatedSessionFeesLamports: bigint;
  /** Small retry margin covering dropped-chunk re-sends (unused portion swept back). */
  feeMarginLamports: bigint;
  /** Exact fee of the final sweep transaction. */
  sweepTxFeeLamports: bigint;
  /** Total session-signed transactions expected on the happy path. */
  sessionTxCount: number;
}

export function priorityFeeLamports(computeUnits: number, microLamportsPerCu: bigint): bigint {
  if (microLamportsPerCu <= 0n) return 0n;
  return (BigInt(computeUnits) * microLamportsPerCu + 999_999n) / 1_000_000n;
}

/**
 * Computes the exact lamports needed to fund an ephemeral session key for one `proveAndVerify` run:
 *   stagingRent + estimatedSessionFees + feeMargin + rentFloor.
 *
 * `rentFloor` (rent-exempt minimum of a 0-byte system account) ensures the session account stays
 * rent-exempt after paying `CreateAccountWithSeed` rent, and is returned in full by the final
 * sweep transaction that drains the session account down to exactly 0 lamports.
 */
export function computeSessionFunding(params: {
  proofRentLamports: bigint;
  pubRentLamports: bigint;
  rentFloorLamports: bigint;
  needCreate: boolean;
  writeCount: number;
  closeAfterVerify: boolean;
  verifyComputeLimit: number;
  priorityFeeMicroLamports: bigint;
  feeMarginLamports?: bigint;
}): SessionFundingPlan {
  const smallFee = LAMPORTS_PER_SIGNATURE + priorityFeeLamports(SMALL_COMPUTE_UNITS, params.priorityFeeMicroLamports);
  const writeFee = LAMPORTS_PER_SIGNATURE + priorityFeeLamports(WRITE_COMPUTE_UNITS, params.priorityFeeMicroLamports);
  const verifyFee =
    LAMPORTS_PER_SIGNATURE + priorityFeeLamports(params.verifyComputeLimit, params.priorityFeeMicroLamports);
  const sweepTxFeeLamports = smallFee;

  let sessionTxCount = 0;
  let estimatedSessionFeesLamports = 0n;
  if (params.needCreate) {
    sessionTxCount += 1;
    estimatedSessionFeesLamports += smallFee;
  }
  sessionTxCount += params.writeCount;
  estimatedSessionFeesLamports += BigInt(params.writeCount) * writeFee;
  // verify
  sessionTxCount += 1;
  estimatedSessionFeesLamports += verifyFee;
  // close
  if (params.closeAfterVerify) {
    sessionTxCount += 1;
    estimatedSessionFeesLamports += smallFee;
  }
  // final sweep back to user wallet
  sessionTxCount += 1;
  estimatedSessionFeesLamports += sweepTxFeeLamports;

  const stagingRentLamports = params.proofRentLamports + params.pubRentLamports;
  const feeMarginLamports = params.feeMarginLamports ?? DEFAULT_SESSION_FEE_MARGIN_LAMPORTS;
  const fundingLamports =
    stagingRentLamports + estimatedSessionFeesLamports + feeMarginLamports + params.rentFloorLamports;

  return {
    fundingLamports,
    stagingRentLamports,
    rentFloorLamports: params.rentFloorLamports,
    estimatedSessionFeesLamports,
    feeMarginLamports,
    sweepTxFeeLamports,
    sessionTxCount,
  };
}
