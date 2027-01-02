import type { Address, Instruction } from '@solana/kit';
import {
  addressToBytes,
  bytesEqual,
  deriveAirPda,
  deriveCreateWithSeedAddress,
  expectedReturnData,
  fromHex,
  parseAirHeader,
  parseReturnData,
  sha256,
  stagingSeed,
  toBase64,
  toHex,
} from './bytes.js';
import {
  AIR_HEADER_BYTES,
  CHUNK_BYTES,
  DEFAULT_SESSION_FEE_MARGIN_LAMPORTS,
  DEVNET_PROGRAMS,
  GROWTH_PER_INSTRUCTION,
  HEAP_BYTES,
  LAMPORTS_PER_SIGNATURE,
  LOADED_ACCOUNTS_DATA_SIZE_LIMIT,
  MAX_COMPUTE_UNITS,
  MAX_VERIFY_CEILING,
  PACKET_BYTES,
  RECORD_BYTES,
  RECORD_SEED,
  SMALL_COMPUTE_UNITS,
  STATE_ALLOCATING,
  STATE_REGISTERED,
  SYSTEM_PROGRAM_ID,
  WRITE_COMPUTE_UNITS,
  type ProgramIds,
} from './constants.js';
import {
  SolmathStarkError,
  InvalidCircuitError,
  NotRegisteredError,
  ProofRejectedError,
  ReturnDataError,
  RpcError,
  UnsatisfiedTraceError,
  UploadError,
  UploadIntegrityError,
  WalletError,
  formatExplanation,
  mapProgramError,
} from './errors.js';
import {
  buildVerifyInstruction,
  callerCheckInstruction,
  callerDelegateInstruction,
  computeBudgetInstructions,
  createAccountWithSeedInstruction,
  defaultVerifyBudgetInstructions,
  registerAirInstruction,
  systemTransferInstruction,
  uploadCloseInstruction,
  uploadWriteInstruction,
  verifyComputeUnitLimit,
} from './instructions.js';
import { createKitRpc } from './rpc.js';
import {
  EphemeralSessionKey,
  computeSessionFunding,
  priorityFeeLamports,
  resolveDefaultSessionStore,
  resolveSessionKeyProtector,
} from './session.js';
import { createTemplatesApi } from './templates.js';
import {
  buildUnsignedTransaction,
  computeWriteChunkBytes,
  extractSignatureFromWireTx,
  signTransactionBatch,
} from './tx.js';
import type {
  SolmathSigner,
  SolmathStarkConfig,
  BuiltVerifyInstructions,
  CallerMode,
  CircuitInfo,
  CircuitInput,
  Commitment,
  CostEstimate,
  CustomCallerContext,
  CustomCallerMode,
  ExplainReport,
  FeeSponsor,
  FeeSponsorContext,
  PersistedSessionRecord,
  ProgressEvent,
  ProveAndVerifyOptions,
  ProveAndVerifyResult,
  ProveOptions,
  ProveStats,
  RecoverSessionOptions,
  RecoverSessionResult,
  RegisterResult,
  RpcLike,
  SessionKeyProtector,
  SessionStore,
  SigningMode,
  TemplatesApi,
  TraceCheckResult,
  UploadHandle,
  VerifiedReturnData,
  UploadProfile,
  VerifyInstructionParams,
  WitnessInput,
} from './types.js';
import { createWasmBridge, type WasmBridge } from './wasm-bridge.js';
import { createSignatureWatcher, deriveWsUrl, type SignatureWatcher } from './ws.js';

const DEFAULT_RENT_BASE = 890_880n;
const DEFAULT_RENT_PER_BYTE = 6_960n;

function sleep(ms: number): Promise<void> {
  return new Promise((resolve) => setTimeout(resolve, ms));
}

function unwrapCircuit(circuit: CircuitInput): Uint8Array {
  return circuit instanceof Uint8Array ? circuit : circuit.description;
}

function registerInstructionCount(descLen: number): number {
  return Math.ceil((AIR_HEADER_BYTES + descLen) / GROWTH_PER_INSTRUCTION);
}

function chunkSlice(bytes: Uint8Array, index: number, chunkBytes = CHUNK_BYTES): Uint8Array {
  const start = index * chunkBytes;
  const end = Math.min(start + chunkBytes, bytes.length);
  return bytes.subarray(start, end);
}

function isAllZero(bytes: Uint8Array): boolean {
  for (let i = 0; i < bytes.length; i++) {
    if (bytes[i] !== 0) return false;
  }
  return true;
}

function findDifferingChunks(
  expected: Uint8Array,
  actual: Uint8Array,
  chunkBytes = CHUNK_BYTES,
): { chunks: number[]; firstOffset?: number } {
  const totalChunks = Math.ceil(expected.length / chunkBytes);
  const chunks: number[] = [];
  let firstOffset: number | undefined;
  for (let i = 0; i < totalChunks; i++) {
    const start = i * chunkBytes;
    const end = Math.min(start + chunkBytes, expected.length);
    for (let pos = start; pos < end; pos++) {
      if (actual[pos] !== expected[pos]) {
        chunks.push(i);
        if (firstOffset === undefined) firstOffset = pos;
        break;
      }
    }
  }
  return { chunks, firstOffset };
}

function isConfirmedStatus(
  status: 'processed' | 'confirmed' | 'finalized' | null,
  target: Commitment,
): boolean {
  if (!status) return false;
  if (target === 'processed') return true;
  if (target === 'confirmed') return status === 'confirmed' || status === 'finalized';
  return status === 'finalized';
}

function resolvePrograms(config: SolmathStarkConfig): ProgramIds {
  if (config.cluster === 'devnet') {
    return {
      verifier: config.programs?.verifier ?? DEVNET_PROGRAMS.verifier,
      caller: config.programs?.caller ?? DEVNET_PROGRAMS.caller,
      upload: config.programs?.upload ?? DEVNET_PROGRAMS.upload,
    };
  }
  const p = config.programs;
  if (!p?.verifier || !p?.caller || !p?.upload) {
    throw new SolmathStarkError(
      'MISSING_PROGRAMS',
      `Cluster "${config.cluster}" requires explicit programs.{verifier, caller, upload} addresses.`,
      { stage: 'config' },
    );
  }
  return { verifier: p.verifier, caller: p.caller, upload: p.upload };
}

export interface SolmathStarkClient {
  readonly cluster: SolmathStarkConfig['cluster'];
  readonly programs: Readonly<ProgramIds>;
  readonly rpc: RpcLike;

  /** Computes the 32-byte AIR ID (`SHA-256(description)`). */
  airId(circuit: CircuitInput): Promise<Uint8Array>;
  /** Returns circuit shape, proof byte length, registration validity, and static verify CU ceiling. */
  inspectCircuit(circuit: CircuitInput, publicInputLength?: number): Promise<CircuitInfo>;
  /** Checks whether a trace satisfies the circuit constraints (fast, before proving). */
  checkTrace(circuit: CircuitInput, witnessOrTrace: WitnessInput, publicInputs: Uint8Array): Promise<TraceCheckResult>;
  /** Encodes raw M31 base/C1 column arrays into `ASTRACE1` trace bytes. */
  encodeTrace(witness: Exclude<WitnessInput, Uint8Array>): Promise<Uint8Array>;
  /** Verifies a proof locally using the same verifier core and AIR interpreter as the on-chain program. */
  verifyLocally(circuit: CircuitInput, publicInputs: Uint8Array, proof: Uint8Array): Promise<boolean>;
  /** Runs `solmath-stark-explain` diagnostics on a proof, returning the first failed check and likely cause. */
  explainProof(circuit: CircuitInput, publicInputs: Uint8Array, proof: Uint8Array): Promise<ExplainReport>;
  /** Runs `solmath-stark-explain` diagnostics on an AIR description (validity or full registration rules). */
  explainDescription(circuit: CircuitInput, registration?: boolean): Promise<ExplainReport>;

  /** Checks the on-chain registration state of a circuit. */
  airStatus(airId: Uint8Array | string): Promise<
    | { status: 'not-registered'; airAddress: Address }
    | { status: 'allocating'; airAddress: Address }
    | { status: 'registered'; airAddress: Address; verifyCeiling: number; descriptionLength: number }
  >;

  /** Registers an AIR circuit on chain (idempotent). */
  registerCircuit(
    circuit: CircuitInput,
    signer: SolmathSigner,
    options?: { onProgress?: (event: ProgressEvent) => void; concurrency?: number; simulate?: boolean },
  ): Promise<RegisterResult>;

  /** Proves in WebAssembly (Web Worker in browsers) and returns proof bytes. */
  prove(
    circuit: CircuitInput,
    witnessOrTrace: WitnessInput,
    publicInputs: Uint8Array,
    options?: ProveOptions,
  ): Promise<Uint8Array>;

  /** Like `prove`, returning timing, peak WASM linear memory, and hashes alongside the proof bytes. */
  proveWithStats(
    circuit: CircuitInput,
    witnessOrTrace: WitnessInput,
    publicInputs: Uint8Array,
    options?: ProveOptions,
  ): Promise<ProveStats>;

  /**
   * End-to-end flow: prove -> stage proof in parallel chunks -> verify on-chain bytes ->
   * verify on Solana (example caller by default) -> check return data -> close staging account
   * and refund rent. Uses ONE wallet approval when the signer supports batch signing.
   */
  proveAndVerify(options: ProveAndVerifyOptions): Promise<ProveAndVerifyResult>;

  /**
   * Inspects on-chain upload progress for a proof (or resume handle) so a reloaded page
   * can resume without re-uploading confirmed chunks.
   */
  inspectUpload(
    params: { circuit: CircuitInput; proof: Uint8Array; payer: Address },
  ): Promise<UploadHandle & { accountExists: boolean; missingChunks: number[] }>;

  /** Closes an open staging account and refunds its rent to the signer. */
  closeStagingAccount(seed: string, signer: SolmathSigner): Promise<{ signature: string; refundedLamports: bigint }>;

  /** Lists encrypted session records persisted in the configured `SessionStore`. */
  listPendingSessions(
    ownerAddress?: Address,
    options?: { sessionStore?: SessionStore },
  ): Promise<PersistedSessionRecord[]>;

  /**
   * Recovers funds from an interrupted ephemeral session: decrypts the persisted session key,
   * closes any open staging accounts owned by the session key, sweeps all remaining lamports
   * back to the owner wallet (leaving 0 lamports), and deletes the persisted session record.
   */
  recoverSession(sessionAddress: Address, options?: RecoverSessionOptions): Promise<RecoverSessionResult>;

  /** Recovers funds from all pending persisted sessions (optionally filtered to `options.signer.address`). */
  recoverAllSessions(options?: RecoverSessionOptions): Promise<RecoverSessionResult[]>;

  /** Builds the verifier `VERIFY` instruction (and ComputeBudget instructions) for custom caller programs. */
  verifyInstruction(params: VerifyInstructionParams & { verifyCeiling?: number }): Promise<BuiltVerifyInstructions>;

  /** Estimates transaction counts, compute units, rent (refundable vs non-refundable), fees, wallet prompts, and seconds. */
  estimate(
    circuit: CircuitInput,
    proofLength?: number,
    options?: { publicInputLength?: number; fetchRentFromRpc?: boolean },
  ): Promise<CostEstimate>;

  /** Ready-made template compilers, witness builders, and public-input/Merkle/nullifier/commitment helpers. */
  templates: TemplatesApi;

  /** Built-in demo circuit and witness generators (Fibonacci and Poseidon2-24 chain). */
  demo: {
    circuit(
      kind: 'fib' | 'chain' | 'masked-fib' | 'masked-chain',
      logRows?: number,
      logBlowup?: number,
      queries?: number,
    ): Promise<Uint8Array>;
    fibWitness(logRows: number, a0: number, b0: number): Promise<{ trace: Uint8Array; publicInputs: Uint8Array }>;
    chainWitness(logRows: number, init: Uint32Array | readonly number[]): Promise<{ trace: Uint8Array; publicInputs: Uint8Array }>;
  };

  /** Terminates any background Web Worker held by this client. */
  dispose(): void;
}

export function createSolmathStark(config: SolmathStarkConfig): SolmathStarkClient {
  const programs = Object.freeze(resolvePrograms(config));
  const commitment: Commitment = config.commitment ?? 'confirmed';
  const defaultSigningMode: SigningMode = config.signingMode ?? 'session';
  const defaultRecoveryMode = config.sessionRecoveryMode ?? 'auto';
  const defaultSessionStore: SessionStore = config.sessionStore ?? resolveDefaultSessionStore();
  const defaultConcurrency = Math.max(1, config.concurrency ?? 16);
  const priorityFee = config.priorityFeeMicroLamports ?? 0n;
  const rpc: RpcLike = typeof config.rpc === 'string' ? createKitRpc(config.rpc, commitment) : config.rpc;
  const resolvedWsUrl =
    config.useWebSocket === false
      ? undefined
      : config.wsUrl ?? (typeof config.rpc === 'string' ? deriveWsUrl(config.rpc) : undefined);
  const wasm: WasmBridge = createWasmBridge(config.wasm);

  let cachedBlockhash: { lifetime: { blockhash: string; lastValidBlockHeight: bigint }; fetchedAt: number } | null =
    null;

  async function getCachedBlockhash(
    forceFresh = false,
    counter?: { count: number },
  ): Promise<{ blockhash: string; lastValidBlockHeight: bigint }> {
    if (!forceFresh && cachedBlockhash && Date.now() - cachedBlockhash.fetchedAt < 20_000) {
      return cachedBlockhash.lifetime;
    }
    const lifetime = await rpc.getLatestBlockhash();
    cachedBlockhash = { lifetime, fetchedAt: Date.now() };
    if (counter) counter.count += 1;
    return lifetime;
  }

  async function getBalance(address: Address): Promise<bigint> {
    if (typeof rpc.getBalance === 'function') {
      return rpc.getBalance(address, commitment);
    }
    const acc = await rpc.getAccountInfo(address, commitment);
    return acc ? acc.lamports : 0n;
  }

  async function sweepSessionKey(params: {
    sessionKey: EphemeralSessionKey;
    destination: Address;
    expectedMinBalance?: bigint;
    pollIntervalMs?: number;
    lifetime?: { blockhash: string; lastValidBlockHeight: bigint };
    watcher?: SignatureWatcher;
  }): Promise<{ signature?: string; sweptLamports: bigint; remainingLamports: bigint }> {
    const pollMs = params.pollIntervalMs ?? 150;
    const sweepFee = LAMPORTS_PER_SIGNATURE + priorityFeeLamports(SMALL_COMPUTE_UNITS, priorityFee);
    let balance = await getBalance(params.sessionKey.address);
    const minWait = params.expectedMinBalance ?? 0n;
    if (minWait > 0n && balance < minWait) {
      for (let i = 0; i < 12; i++) {
        await sleep(Math.min(150, pollMs));
        balance = await getBalance(params.sessionKey.address);
        if (balance >= minWait) break;
      }
    }
    if (balance <= sweepFee) {
      return { sweptLamports: 0n, remainingLamports: balance };
    }
    const sweepAmount = balance - sweepFee;
    const life = params.lifetime ?? (await getCachedBlockhash(true));
    const unsigned = buildUnsignedTransaction({
      feePayer: params.sessionKey.address,
      lifetime: life,
      instructions: [
        ...makeSmallBudget(),
        systemTransferInstruction({
          from: params.sessionKey.address,
          to: params.destination,
          lamports: sweepAmount,
        }),
      ],
      label: 'sweep session account',
    });
    const signed = await params.sessionKey.signer.signTransaction(unsigned);
    const conf = await confirmSingle(signed, 'sweep session account', 'close', 30_000, pollMs, params.watcher);
    const remainingLamports = await getBalance(params.sessionKey.address);
    return { signature: conf.signature, sweptLamports: sweepAmount, remainingLamports };
  }

  async function encodeWitnessIfNeeded(witness: WitnessInput): Promise<Uint8Array> {
    if (witness instanceof Uint8Array) return witness;
    const rows = 1 << witness.logRows;
    const nBase = witness.baseColumns.length;
    const flatBase = new Uint32Array(nBase * rows);
    for (let c = 0; c < nBase; c++) {
      const col = witness.baseColumns[c]!;
      if (col.length !== rows) {
        throw new UnsatisfiedTraceError(
          'Trace:Shape',
          `Base column ${c} has ${col.length} rows, expected ${rows} (2^${witness.logRows}).`,
          { stage: 'trace' },
        );
      }
      flatBase.set(col, c * rows);
    }
    const c1Cols = witness.c1ExtColumns ?? [];
    const flatC1 = new Uint32Array(c1Cols.length * rows * 5);
    for (let c = 0; c < c1Cols.length; c++) {
      const col = c1Cols[c]!;
      if (col.length !== rows * 5) {
        throw new UnsatisfiedTraceError(
          'Trace:Shape',
          `C1 extension column ${c} has ${col.length} limbs, expected ${rows * 5}.`,
          { stage: 'trace' },
        );
      }
      flatC1.set(col, c * rows * 5);
    }
    return wasm.encodeTrace(witness.logRows, nBase, flatBase, flatC1);
  }

  async function confirmSingle(
    signedTx: Uint8Array,
    label: string,
    stage: 'register' | 'verify' | 'upload' | 'close',
    timeoutMs = 30_000,
    pollMs = 150,
    watcher?: SignatureWatcher,
    rebroadcastMs = 1_000,
  ): Promise<{ signature: string; slot: bigint }> {
    const sig = extractSignatureFromWireTx(signedTx);
    const b64 = toBase64(signedTx);

    const wsBox: { value: { slot: bigint; err: unknown } | null } = { value: null };
    let wakeWait: (() => void) | null = null;
    const waitPollOrWake = (ms: number): Promise<void> =>
      new Promise((resolve) => {
        if (wsBox.value) {
          resolve();
          return;
        }
        const timer = setTimeout(() => {
          wakeWait = null;
          resolve();
        }, ms);
        wakeWait = () => {
          clearTimeout(timer);
          wakeWait = null;
          resolve();
        };
      });

    if (watcher?.connected) {
      watcher.watch(sig, (notif) => {
        wsBox.value = notif;
        wakeWait?.();
      });
    }

    try {
      const returnedSig = await rpc.sendTransaction(b64, { skipPreflight: true, maxRetries: 0 });
      const signature = returnedSig || sig;
      const start = Date.now();
      let lastRebroadcast = start;

      const checkErr = (err: unknown): never => {
        if (stage === 'register' || stage === 'verify') {
          throw mapProgramError(err, stage);
        }
        throw new RpcError(
          'TX_FAILED',
          `${label} failed on chain: ${JSON.stringify(err, (_k, v) => (typeof v === 'bigint' ? v.toString() : v))}`,
          {
            stage,
            details: { signature, err },
          },
        );
      };

      while (Date.now() - start < timeoutMs) {
        if (wsBox.value) {
          if (wsBox.value.err) checkErr(wsBox.value.err);
          return { signature, slot: wsBox.value.slot };
        }
        const statuses = await rpc.getSignatureStatuses([signature], { searchTransactionHistory: false });
        const st = statuses[0];
        if (st) {
          if (st.err) checkErr(st.err);
          if (isConfirmedStatus(st.confirmationStatus, commitment)) {
            return { signature, slot: st.slot };
          }
        }
        if (Date.now() - lastRebroadcast >= rebroadcastMs) {
          lastRebroadcast = Date.now();
          try {
            await rpc.sendTransaction(b64, { skipPreflight: true, maxRetries: 0 });
          } catch {
            // Best-effort rebroadcast while awaiting confirmation.
          }
        }
        await waitPollOrWake(pollMs);
      }
      throw new RpcError('TX_CONFIRM_TIMEOUT', `${label} (${signature}) did not confirm within ${timeoutMs} ms.`, {
        stage,
        details: { signature },
      });
    } finally {
      watcher?.unwatch(sig);
    }
  }

  async function sendParallelChunkBatch(params: {
    signedTxs: ReadonlyArray<{ chunkIndex: number; wire: Uint8Array }>;
    concurrency: number;
    roundTimeoutMs: number;
    pollIntervalMs: number;
    rebroadcastIntervalMs?: number;
    watcher?: SignatureWatcher;
    onChunkConfirmed?: (chunkIndex: number, signature: string) => void;
  }): Promise<{
    confirmed: Map<number, string>;
    failed: number[];
    stats: {
      dispatchMs: number;
      confirmWaitMs: number;
      pollCalls: number;
      wsConfirmed: number;
      rebroadcasts: number;
    };
  }> {
    const confirmed = new Map<number, string>();
    const inFlight = new Map<number, { sig: string; b64: string; lastSentAt: number }>();
    const failedSet = new Set<number>();
    const prepared = params.signedTxs.map((item) => ({
      chunkIndex: item.chunkIndex,
      sig: extractSignatureFromWireTx(item.wire),
      b64: toBase64(item.wire),
    }));

    const rebroadcastMs = params.rebroadcastIntervalMs ?? 1_000;
    let pollCalls = 0;
    let wsConfirmed = 0;
    let rebroadcasts = 0;
    let dispatchDone = false;
    let wakePoll: (() => void) | null = null;

    const triggerWake = (): void => {
      const fn = wakePoll;
      if (fn) {
        wakePoll = null;
        fn();
      }
    };

    const waitMsOrWake = (ms: number): Promise<void> =>
      new Promise((resolve) => {
        if (dispatchDone && inFlight.size === 0) {
          resolve();
          return;
        }
        const timer = setTimeout(() => {
          wakePoll = null;
          resolve();
        }, ms);
        wakePoll = () => {
          clearTimeout(timer);
          wakePoll = null;
          resolve();
        };
      });

    // Subscribe to every chunk signature on the WebSocket BEFORE sending so fast confirmations
    // cannot race ahead of subscription registration.
    const useWs = Boolean(params.watcher?.connected);
    if (useWs && params.watcher) {
      for (const item of prepared) {
        params.watcher.watch(item.sig, (notif) => {
          if (confirmed.has(item.chunkIndex) || failedSet.has(item.chunkIndex)) return;
          inFlight.delete(item.chunkIndex);
          if (notif.err) {
            failedSet.add(item.chunkIndex);
          } else {
            wsConfirmed += 1;
            confirmed.set(item.chunkIndex, item.sig);
            params.onChunkConfirmed?.(item.chunkIndex, item.sig);
          }
          if (dispatchDone && inFlight.size === 0) {
            triggerWake();
          }
        });
      }
    }

    const dispatchStart = performance.now();
    let dispatchEnd = dispatchStart;

    // 1. Dispatch ALL chunks concurrently across a small keep-alive HTTP connection pool.
    const dispatchTask = (async () => {
      let cursor = 0;
      const poolSize = Math.min(params.concurrency, prepared.length);
      const workers = Array.from({ length: poolSize }, async () => {
        while (true) {
          const idx = cursor++;
          if (idx >= prepared.length) break;
          const item = prepared[idx]!;
          try {
            const sentSig = await rpc.sendTransaction(item.b64, { skipPreflight: true, maxRetries: 0 });
            const effectiveSig = sentSig || item.sig;
            if (!confirmed.has(item.chunkIndex) && !failedSet.has(item.chunkIndex)) {
              inFlight.set(item.chunkIndex, { sig: effectiveSig, b64: item.b64, lastSentAt: Date.now() });
            }
          } catch {
            if (!confirmed.has(item.chunkIndex)) {
              inFlight.delete(item.chunkIndex);
              failedSet.add(item.chunkIndex);
            }
          }
        }
      });
      await Promise.all(workers);
      dispatchEnd = performance.now();
      dispatchDone = true;
      triggerWake();
    })();

    // 2. Pipelined batched `getSignatureStatuses` confirmation loop (runs concurrently with dispatch
    //    and alongside WebSocket notifications; whichever confirms first wins immediately).
    const start = Date.now();
    try {
      while ((!dispatchDone || inFlight.size > 0) && Date.now() - start < params.roundTimeoutMs) {
        if (inFlight.size > 0) {
          const entries = [...inFlight.entries()];
          // Solana getSignatureStatuses accepts up to 256 signatures per RPC call.
          for (let off = 0; off < entries.length; off += 256) {
            const slice = entries.slice(off, off + 256);
            pollCalls += 1;
            const statuses = await rpc.getSignatureStatuses(
              slice.map(([, v]) => v.sig),
              { searchTransactionHistory: false },
            );
            for (let i = 0; i < slice.length; i++) {
              const [chunkIndex, info] = slice[i]!;
              if (confirmed.has(chunkIndex) || failedSet.has(chunkIndex)) continue;
              const st = statuses[i];
              if (!st) continue;
              if (st.err) {
                inFlight.delete(chunkIndex);
                failedSet.add(chunkIndex);
                params.watcher?.unwatch(info.sig);
              } else if (isConfirmedStatus(st.confirmationStatus, commitment)) {
                inFlight.delete(chunkIndex);
                confirmed.set(chunkIndex, info.sig);
                params.watcher?.unwatch(info.sig);
                params.onChunkConfirmed?.(chunkIndex, info.sig);
              }
            }
          }
        }
        if (dispatchDone && inFlight.size === 0) break;

        if (dispatchDone && inFlight.size > 0) {
          const now = Date.now();
          const retryList = [...inFlight.values()].filter((info) => now - info.lastSentAt >= rebroadcastMs);
          if (retryList.length > 0) {
            let rCursor = 0;
            const rPool = Math.min(params.concurrency, retryList.length);
            await Promise.all(
              Array.from({ length: rPool }, async () => {
                while (true) {
                  const i = rCursor++;
                  if (i >= retryList.length) break;
                  const entry = retryList[i]!;
                  entry.lastSentAt = Date.now();
                  rebroadcasts += 1;
                  try {
                    await rpc.sendTransaction(entry.b64, { skipPreflight: true, maxRetries: 0 });
                  } catch {
                    // Rebroadcast is best effort.
                  }
                }
              }),
            );
          }
        }
        await waitMsOrWake(params.pollIntervalMs);
      }
      await dispatchTask;
    } finally {
      if (useWs && params.watcher) {
        for (const item of prepared) {
          params.watcher.unwatch(item.sig);
        }
      }
    }

    const doneTime = performance.now();
    for (const chunkIndex of inFlight.keys()) {
      failedSet.add(chunkIndex);
    }
    return {
      confirmed,
      failed: [...failedSet].sort((a, b) => a - b),
      stats: {
        dispatchMs: Number((dispatchEnd - dispatchStart).toFixed(1)),
        confirmWaitMs: Number(Math.max(0, doneTime - dispatchEnd).toFixed(1)),
        pollCalls,
        wsConfirmed,
        rebroadcasts,
      },
    };
  }

  function makeWriteInstructions(
    targetAccount: Address,
    payer: Address,
    seed: string,
    offset: number,
    chunk: Uint8Array,
  ): Instruction[] {
    const ixs: Instruction[] = [];
    if (priorityFee > 0n) {
      ixs.push(
        ...computeBudgetInstructions({
          computeUnitLimit: WRITE_COMPUTE_UNITS,
          priorityFeeMicroLamports: priorityFee,
        }),
      );
    }
    ixs.push(
      uploadWriteInstruction({
        uploadProgram: programs.upload,
        targetAccount,
        payer,
        seed,
        offset,
        chunk,
      }),
    );
    return ixs;
  }

  function makeSmallBudget(): Instruction[] {
    return priorityFee > 0n
      ? computeBudgetInstructions({ computeUnitLimit: SMALL_COMPUTE_UNITS, priorityFeeMicroLamports: priorityFee })
      : [];
  }

  async function maybeExplainProof(
    description: Uint8Array,
    publicInputs: Uint8Array,
    proof: Uint8Array,
  ): Promise<ExplainReport | undefined> {
    try {
      if (config.diagnostics?.explainProof) {
        return await config.diagnostics.explainProof(description, publicInputs, proof);
      }
      return await wasm.explainProof(description, publicInputs, proof);
    } catch {
      return undefined;
    }
  }

  async function maybeExplainDescription(description: Uint8Array, registration = true): Promise<ExplainReport | undefined> {
    try {
      if (config.diagnostics?.explainDescription) {
        return await config.diagnostics.explainDescription(description, registration);
      }
      return await wasm.explainDescription(description, registration);
    } catch {
      return undefined;
    }
  }

  async function sponsorBatch(
    sponsor: FeeSponsor,
    txs: readonly Uint8Array[],
    ctx: FeeSponsorContext,
  ): Promise<Uint8Array[]> {
    if (txs.length === 0) return [];
    if (typeof sponsor.sponsorAllTransactions === 'function') {
      return sponsor.sponsorAllTransactions(txs, ctx);
    }
    const out: Uint8Array[] = [];
    for (const tx of txs) {
      out.push(await sponsor.sponsorTransaction(tx, ctx));
    }
    return out;
  }

  const templatesApi = createTemplatesApi(wasm);

  const client: SolmathStarkClient = {
    cluster: config.cluster,
    programs,
    rpc,

    async airId(circuit: CircuitInput): Promise<Uint8Array> {
      return wasm.airId(unwrapCircuit(circuit));
    },

    async inspectCircuit(circuit: CircuitInput, publicInputLength = 0): Promise<CircuitInfo> {
      return wasm.info(unwrapCircuit(circuit), publicInputLength);
    },

    async checkTrace(
      circuit: CircuitInput,
      witnessOrTrace: WitnessInput,
      publicInputs: Uint8Array,
    ): Promise<TraceCheckResult> {
      const desc = unwrapCircuit(circuit);
      const trace = await encodeWitnessIfNeeded(witnessOrTrace);
      return wasm.check(desc, trace, publicInputs);
    },

    async encodeTrace(witness: Exclude<WitnessInput, Uint8Array>): Promise<Uint8Array> {
      return encodeWitnessIfNeeded(witness);
    },

    async verifyLocally(circuit: CircuitInput, publicInputs: Uint8Array, proof: Uint8Array): Promise<boolean> {
      return wasm.verify(unwrapCircuit(circuit), publicInputs, proof);
    },

    async explainProof(circuit: CircuitInput, publicInputs: Uint8Array, proof: Uint8Array): Promise<ExplainReport> {
      const desc = unwrapCircuit(circuit);
      if (config.diagnostics?.explainProof) {
        return config.diagnostics.explainProof(desc, publicInputs, proof);
      }
      return wasm.explainProof(desc, publicInputs, proof);
    },

    async explainDescription(circuit: CircuitInput, registration = true): Promise<ExplainReport> {
      const desc = unwrapCircuit(circuit);
      if (config.diagnostics?.explainDescription) {
        return config.diagnostics.explainDescription(desc, registration);
      }
      return wasm.explainDescription(desc, registration);
    },

    async airStatus(airIdInput: Uint8Array | string) {
      const airIdBytes = typeof airIdInput === 'string' ? fromHex(airIdInput) : airIdInput;
      const { address: airAddress } = await deriveAirPda(programs.verifier, airIdBytes);
      const acc = await rpc.getAccountInfo(airAddress, commitment);
      if (!acc || acc.owner !== programs.verifier) {
        return { status: 'not-registered', airAddress };
      }
      const header = parseAirHeader(acc.data);
      if (!header) {
        throw new InvalidCircuitError('Program:AirHeader', `Account ${airAddress} is owned by verifier without ASTKAIR1 header.`);
      }
      if (!bytesEqual(header.airId, airIdBytes)) {
        throw new InvalidCircuitError('Program:AirAddress', `Account ${airAddress} holds a different AIR ID.`);
      }
      if (header.state === STATE_REGISTERED && acc.data.length === AIR_HEADER_BYTES + header.descLen) {
        return {
          status: 'registered',
          airAddress,
          verifyCeiling: header.verifyCeiling,
          descriptionLength: header.descLen,
        };
      }
      if (header.state === STATE_ALLOCATING) {
        return { status: 'allocating', airAddress };
      }
      return { status: 'allocating', airAddress };
    },

    async registerCircuit(circuit, signer, options = {}): Promise<RegisterResult> {
      const desc = unwrapCircuit(circuit);
      const info = await wasm.info(desc, 0);
      if (info.register !== 'ok') {
        const explanation = await maybeExplainDescription(desc, true);
        throw new InvalidCircuitError(
          `Register:${info.register}`,
          `Circuit description cannot be registered (${info.register})${formatExplanation(explanation)}`,
          { stage: 'register', explanation },
        );
      }
      if (info.verifyCeiling > MAX_VERIFY_CEILING) {
        throw new InvalidCircuitError(
          'Program:CeilingTooLarge',
          `Circuit verify ceiling (${info.verifyCeiling} CU) exceeds the verifier maximum (${MAX_VERIFY_CEILING} CU).`,
          { stage: 'register' },
        );
      }
      const airIdBytes = fromHex(info.airId);
      const existingStatus = await client.airStatus(airIdBytes);
      if (existingStatus.status === 'registered') {
        return {
          airId: airIdBytes,
          airIdHex: info.airId,
          airAddress: existingStatus.airAddress,
          verifyCeiling: existingStatus.verifyCeiling,
          alreadyRegistered: true,
          signatures: [],
          walletPrompts: 0,
        };
      }

      const payer = signer.address;
      const { seed } = await stagingSeed('d', desc);
      const descAccount = await deriveCreateWithSeedAddress(payer, seed, programs.upload);
      const descChunkBytes = computeWriteChunkBytes({
        feePayer: payer,
        payer,
        targetAccount: descAccount,
        uploadProgram: programs.upload,
        seed,
        priorityFeeMicroLamports: priorityFee,
      });
      const totalChunks = Math.ceil(desc.length / descChunkBytes);
      const existingStaging = await rpc.getAccountInfo(descAccount, commitment);
      const needCreate = !existingStaging;
      if (existingStaging && (existingStaging.owner !== programs.upload || existingStaging.data.length !== desc.length)) {
        throw new UploadError(
          'STAGING_ACCOUNT_IN_USE',
          `Description staging account ${descAccount} exists with unexpected owner or size.`,
        );
      }
      const missingChunks = existingStaging
        ? findDifferingChunks(desc, existingStaging.data, descChunkBytes).chunks
        : Array.from({ length: totalChunks }, (_, i) => i);

      const lifetime = await rpc.getLatestBlockhash();
      const unsignedBatch: Uint8Array[] = [];
      let createIdx = -1;
      const writeIndices: Array<{ chunkIndex: number; batchIdx: number }> = [];

      if (needCreate) {
        const rent = await rpc.getMinimumBalanceForRentExemption(desc.length);
        createIdx = unsignedBatch.length;
        unsignedBatch.push(
          buildUnsignedTransaction({
            feePayer: payer,
            lifetime,
            instructions: [
              ...makeSmallBudget(),
              createAccountWithSeedInstruction({
                payer,
                newAccount: descAccount,
                seed,
                lamports: rent,
                space: desc.length,
                owner: programs.upload,
              }),
            ],
            label: 'create description staging account',
          }),
        );
      }

      for (const ci of missingChunks) {
        writeIndices.push({ chunkIndex: ci, batchIdx: unsignedBatch.length });
        unsignedBatch.push(
          buildUnsignedTransaction({
            feePayer: payer,
            lifetime,
            instructions: makeWriteInstructions(
              descAccount,
              payer,
              seed,
              ci * descChunkBytes,
              chunkSlice(desc, ci, descChunkBytes),
            ),
            label: `description write chunk ${ci}`,
          }),
        );
      }

      const regCount = registerInstructionCount(desc.length);
      const regIxs: Instruction[] = [
        ...computeBudgetInstructions({
          computeUnitLimit: MAX_COMPUTE_UNITS,
          heapBytes: HEAP_BYTES,
          loadedAccountsDataSizeLimit: LOADED_ACCOUNTS_DATA_SIZE_LIMIT,
          priorityFeeMicroLamports: priorityFee,
        }),
        ...Array.from({ length: regCount }, () =>
          registerAirInstruction({
            verifierProgram: programs.verifier,
            payer,
            airAccount: existingStatus.airAddress,
            descriptionAccount: descAccount,
          }),
        ),
      ];
      const regIdx = unsignedBatch.length;
      unsignedBatch.push(
        buildUnsignedTransaction({
          feePayer: payer,
          lifetime,
          instructions: regIxs,
          label: 'REGISTER_AIR',
        }),
      );

      const closeIdx = unsignedBatch.length;
      unsignedBatch.push(
        buildUnsignedTransaction({
          feePayer: payer,
          lifetime,
          instructions: [
            ...makeSmallBudget(),
            uploadCloseInstruction({
              uploadProgram: programs.upload,
              targetAccount: descAccount,
              payer,
              seed,
            }),
          ],
          label: 'close description staging account',
        }),
      );

      options.onProgress?.({
        phase: 'signing',
        message: `Signing ${unsignedBatch.length} registration transaction(s)...`,
      });
      const { signedTxs, walletPrompts } = await signTransactionBatch(signer, unsignedBatch);
      const signatures: string[] = [];

      if (createIdx >= 0) {
        options.onProgress?.({ phase: 'creating-account', message: 'Creating description staging account...' });
        const c = await confirmSingle(signedTxs[createIdx]!, 'create description account', 'upload');
        signatures.push(c.signature);
      }

      if (writeIndices.length > 0) {
        options.onProgress?.({
          phase: 'uploading',
          message: `Uploading circuit description (${writeIndices.length} chunk(s))...`,
          completed: 0,
          total: writeIndices.length,
        });
        const res = await sendParallelChunkBatch({
          signedTxs: writeIndices.map((w) => ({ chunkIndex: w.chunkIndex, wire: signedTxs[w.batchIdx]! })),
          concurrency: options.concurrency ?? defaultConcurrency,
          roundTimeoutMs: 20_000,
          pollIntervalMs: 250,
        });
        if (res.failed.length > 0) {
          throw new UploadError(
            'REGISTER_UPLOAD_FAILED',
            `Failed to upload ${res.failed.length} description chunk(s); call registerCircuit again to resume.`,
          );
        }
        signatures.push(...res.confirmed.values());
      }

      if (options.simulate !== false) {
        const sim = await rpc.simulateTransaction(toBase64(signedTxs[regIdx]!));
        if (sim.err) {
          try {
            await confirmSingle(signedTxs[closeIdx]!, 'close description account', 'close');
          } catch {
            // Best-effort refund on registration refusal.
          }
          const explanation = await maybeExplainDescription(desc, true);
          throw mapProgramError(sim.err, 'register', sim.logs, explanation);
        }
      }

      const regConf = await confirmSingle(signedTxs[regIdx]!, 'REGISTER_AIR', 'register');
      signatures.push(regConf.signature);

      const closeConf = await confirmSingle(signedTxs[closeIdx]!, 'close description account', 'close');
      signatures.push(closeConf.signature);

      const finalStatus = await client.airStatus(airIdBytes);
      if (finalStatus.status !== 'registered') {
        throw new InvalidCircuitError('REGISTER_NOT_FINALISED', 'REGISTER_AIR confirmed but AIR account is not marked REGISTERED.');
      }

      return {
        airId: airIdBytes,
        airIdHex: info.airId,
        airAddress: finalStatus.airAddress,
        verifyCeiling: finalStatus.verifyCeiling,
        alreadyRegistered: false,
        signatures,
        walletPrompts,
      };
    },

    async proveWithStats(circuit, witnessOrTrace, publicInputs, options = {}): Promise<ProveStats> {
      const desc = unwrapCircuit(circuit);
      const trace = await encodeWitnessIfNeeded(witnessOrTrace);

      if (options.checkFirst !== false) {
        options.onProgress?.({ phase: 'checking', message: 'Checking trace constraints...' });
        const chk = await wasm.check(desc, trace, publicInputs);
        if (!chk.ok) {
          throw new UnsatisfiedTraceError(
            chk.code ?? 'Prove:Unsatisfied',
            chk.message ?? 'The trace does not satisfy the circuit constraints for these public inputs.',
            { stage: 'check', details: { row: chk.row, constraint: chk.constraint, sumMismatch: chk.sumMismatch } },
          );
        }
      }

      options.onProgress?.({ phase: 'proving', message: 'Generating Circle STARK proof in WebAssembly...' });
      const { proof, attempts, proveMs, memoryBytes } = await wasm.prove(desc, trace, publicInputs, {
        seed: options.seed,
        seedSource: options.seedSource,
      });

      options.onProgress?.({ phase: 'verifying-local', message: 'Verifying proof locally...', elapsedMs: proveMs });
      const tv0 = performance.now();
      const det = await wasm.verifyDetailed(desc, publicInputs, proof);
      const verifyLocalMs = performance.now() - tv0;
      if (!det.ok) {
        const explanation = await maybeExplainProof(desc, publicInputs, proof);
        throw new ProofRejectedError(
          det.error ?? 'Verify:Failed',
          `Generated proof failed local verification (${det.error ?? 'unknown'})${formatExplanation(explanation)}`,
          { stage: 'verify-local', explanation },
        );
      }

      const [airIdBytes, proofSha256] = await Promise.all([wasm.airId(desc), sha256(proof)]);
      return {
        proof,
        attempts,
        airId: airIdBytes,
        airIdHex: toHex(airIdBytes),
        proofSha256,
        proofSha256Hex: toHex(proofSha256),
        proveMs,
        verifyLocalMs,
        memoryBytes,
      };
    },

    async prove(circuit, witnessOrTrace, publicInputs, options = {}): Promise<Uint8Array> {
      const stats = await client.proveWithStats(circuit, witnessOrTrace, publicInputs, options);
      return stats.proof;
    },

    async inspectUpload({ circuit, proof, payer }) {
      const desc = unwrapCircuit(circuit);
      const airIdBytes = await wasm.airId(desc);
      const { address: airAddress } = await deriveAirPda(programs.verifier, airIdBytes);
      const { seed, digest } = await stagingSeed('p', proof);
      const proofAccount = await deriveCreateWithSeedAddress(payer, seed, programs.upload);
      const writeChunkBytes = computeWriteChunkBytes({
        feePayer: payer,
        payer,
        targetAccount: proofAccount,
        uploadProgram: programs.upload,
        seed,
        priorityFeeMicroLamports: priorityFee,
      });
      const totalChunks = Math.ceil(proof.length / writeChunkBytes);
      const acc = await rpc.getAccountInfo(proofAccount, commitment);
      if (!acc) {
        return {
          version: 1,
          airIdHex: toHex(airIdBytes),
          airAddress,
          payer,
          seed,
          proofAccount,
          proofLength: proof.length,
          proofSha256Hex: toHex(digest),
          totalChunks,
          confirmedChunks: [],
          missingChunks: Array.from({ length: totalChunks }, (_, i) => i),
          accountExists: false,
          stage: 'created',
        };
      }
      if (acc.owner !== programs.upload || acc.data.length !== proof.length) {
        throw new UploadError(
          'STAGING_ACCOUNT_IN_USE',
          `Account ${proofAccount} exists with owner ${acc.owner} and length ${acc.data.length} (expected ${programs.upload}, ${proof.length} bytes).`,
        );
      }
      const { chunks: missingChunks } = findDifferingChunks(proof, acc.data, writeChunkBytes);
      const missingSet = new Set(missingChunks);
      const confirmedChunks: number[] = [];
      for (let i = 0; i < totalChunks; i++) {
        if (!missingSet.has(i)) confirmedChunks.push(i);
      }
      return {
        version: 1,
        airIdHex: toHex(airIdBytes),
        airAddress,
        payer,
        seed,
        proofAccount,
        proofLength: proof.length,
        proofSha256Hex: toHex(digest),
        totalChunks,
        confirmedChunks,
        missingChunks,
        accountExists: true,
        stage: missingChunks.length === 0 ? 'uploaded' : 'uploading',
      };
    },

    async closeStagingAccount(seed, signer) {
      const payer = signer.address;
      const targetAccount = await deriveCreateWithSeedAddress(payer, seed, programs.upload);
      const acc = await rpc.getAccountInfo(targetAccount, commitment);
      if (!acc || acc.owner !== programs.upload) {
        throw new UploadError('NO_STAGING_ACCOUNT', `No open upload staging account exists at ${targetAccount}.`);
      }
      const lifetime = await rpc.getLatestBlockhash();
      const unsigned = buildUnsignedTransaction({
        feePayer: payer,
        lifetime,
        instructions: [
          ...makeSmallBudget(),
          uploadCloseInstruction({
            uploadProgram: programs.upload,
            targetAccount,
            payer,
            seed,
          }),
        ],
        label: 'close staging account',
      });
      const { signedTxs } = await signTransactionBatch(signer, [unsigned]);
      const conf = await confirmSingle(signedTxs[0]!, 'close staging account', 'close');
      return { signature: conf.signature, refundedLamports: acc.lamports };
    },

    async listPendingSessions(ownerAddress, opts) {
      const store = opts?.sessionStore ?? defaultSessionStore;
      return store.list(ownerAddress);
    },

    async recoverSession(sessionAddress, opts = {}): Promise<RecoverSessionResult> {
      const store = opts.sessionStore ?? defaultSessionStore;
      const pollMs = opts.pollIntervalMs ?? 250;
      const record = await store.load(sessionAddress);
      if (!record) {
        throw new WalletError(
          'SESSION_RECORD_NOT_FOUND',
          `No persisted session record found for ${sessionAddress}.`,
        );
      }
      const destination = opts.destination ?? opts.signer?.address ?? record.ownerAddress;
      const protector = resolveSessionKeyProtector(
        defaultRecoveryMode,
        opts.signer,
        opts.sessionKeyProtector ?? config.sessionKeyProtector,
        record.envelope.kdf,
      );
      if (!protector) {
        throw new WalletError(
          'SESSION_PROTECTOR_UNAVAILABLE',
          `Cannot decrypt session ${sessionAddress}: no key protector available.`,
        );
      }
      const rawSeed = await protector.unwrap(record.envelope, {
        ownerAddress: record.ownerAddress,
        sessionAddress: record.sessionAddress,
      });
      const sessionKey = await EphemeralSessionKey.fromSeed(rawSeed);
      rawSeed.fill(0);

      try {
        if (sessionKey.address !== record.sessionAddress) {
          throw new WalletError(
            'SESSION_ADDRESS_MISMATCH',
            `Decrypted session key address ${sessionKey.address} does not match record ${record.sessionAddress}.`,
          );
        }

        const closedAccounts: Address[] = [];
        const closeSignatures: string[] = [];
        let closedRent = 0n;

        const candidates: Array<{ account: Address; seed: string }> = [
          { account: record.proofAccount, seed: record.proofSeed },
          ...(record.pubStageAccount && record.pubStageSeed
            ? [{ account: record.pubStageAccount, seed: record.pubStageSeed }]
            : []),
        ];
        const openToClose: Array<{ account: Address; seed: string; lamports: bigint }> = [];
        for (const c of candidates) {
          const acc = await rpc.getAccountInfo(c.account, commitment);
          if (acc && acc.owner === programs.upload) {
            openToClose.push({ ...c, lamports: acc.lamports });
          }
        }

        const lifetime = await rpc.getLatestBlockhash();
        if (openToClose.length > 0) {
          const closeIxs: Instruction[] = [
            ...makeSmallBudget(),
            ...openToClose.map((item) =>
              uploadCloseInstruction({
                uploadProgram: programs.upload,
                targetAccount: item.account,
                payer: sessionKey.address,
                seed: item.seed,
              }),
            ),
          ];
          const closeUnsigned = buildUnsignedTransaction({
            feePayer: sessionKey.address,
            lifetime,
            instructions: closeIxs,
            label: 'recover close staging account(s)',
          });
          const closeSigned = await sessionKey.signer.signTransaction(closeUnsigned);
          const conf = await confirmSingle(closeSigned, 'recover close staging account(s)', 'close', 30_000, pollMs);
          closeSignatures.push(conf.signature);
          for (const item of openToClose) {
            closedAccounts.push(item.account);
            closedRent += item.lamports;
          }
        }

        const sweep = await sweepSessionKey({
          sessionKey,
          destination,
          expectedMinBalance: closedRent,
          pollIntervalMs: pollMs,
          lifetime,
        });

        await store.delete(sessionAddress);
        await protector.cleanup?.(record.envelope.keyId);

        return {
          sessionAddress,
          ownerAddress: record.ownerAddress,
          closedAccounts,
          closeSignatures,
          sweepSignature: sweep.signature,
          recoveredLamports: sweep.sweptLamports,
          remainingSessionLamports: sweep.remainingLamports,
        };
      } finally {
        sessionKey.zeroize();
      }
    },

    async recoverAllSessions(opts = {}): Promise<RecoverSessionResult[]> {
      const store = opts.sessionStore ?? defaultSessionStore;
      const records = await store.list(opts.signer?.address);
      const results: RecoverSessionResult[] = [];
      for (const rec of records) {
        results.push(await client.recoverSession(rec.sessionAddress, opts));
      }
      return results;
    },

    async verifyInstruction(params) {
      const verifier = params.programs?.verifier ?? programs.verifier;
      const airIdBytes = typeof params.airId === 'string' ? fromHex(params.airId) : params.airId;
      const { address: airAddress } = await deriveAirPda(verifier, airIdBytes);
      const verifyIx = buildVerifyInstruction({
        verifierProgram: verifier,
        airAccount: airAddress,
        proofAccount: params.proofAccount,
        publicInputs: params.publicInputs,
      });
      const ceiling = params.verifyCeiling ?? MAX_VERIFY_CEILING;
      return {
        airAddress,
        verifyInstruction: verifyIx,
        computeBudgetInstructions: defaultVerifyBudgetInstructions(ceiling, priorityFee),
      };
    },

    async proveAndVerify(options: ProveAndVerifyOptions): Promise<ProveAndVerifyResult> {
      const totalStart = performance.now();
      const desc = unwrapCircuit(options.circuit);
      const userAddress = options.signer.address;
      const signingMode: SigningMode =
        options.signingMode ??
        options.resume?.signingMode ??
        (options.resume && !options.resume.sessionAddress && options.resume.payer === userAddress
          ? 'wallet-batch'
          : defaultSigningMode);
      const isSessionMode = signingMode === 'session';
      const concurrency = Math.max(1, options.concurrency ?? defaultConcurrency);
      const maxRounds = Math.max(1, options.maxRounds ?? 4);
      const roundTimeoutMs = options.roundTimeoutMs ?? 20_000;
      const pollIntervalMs = options.pollIntervalMs ?? 150;
      const rebroadcastIntervalMs = options.rebroadcastIntervalMs ?? 1_000;
      const closeAfterVerify = options.closeAfterVerify ?? true;
      const verifyReadback = options.verifyReadback ?? true;
      const callerMode: CallerMode = options.caller ?? 'example';
      const customCaller: CustomCallerMode | undefined =
        typeof callerMode === 'object' && callerMode.mode === 'custom' ? callerMode : undefined;
      const feeSponsor: FeeSponsor | undefined = options.feeSponsor ?? config.feeSponsor;
      const bhCounter = { count: 0 };

      // Open WebSocket signature subscription concurrently with proving/prep (0 ms on critical path).
      const watcher = resolvedWsUrl ? createSignatureWatcher(resolvedWsUrl, commitment) : undefined;
      const wsConnectPromise = watcher ? watcher.connect(1_200) : Promise.resolve(false);

      // 1. Check AIR registration on chain.
      const airIdBytes = await wasm.airId(desc);
      const airIdHex = toHex(airIdBytes);
      let status = await client.airStatus(airIdBytes);
      let walletPrompts = 0;
      if (status.status !== 'registered') {
        if (options.autoRegister) {
          const reg = await client.registerCircuit(desc, options.signer, { onProgress: options.onProgress, concurrency });
          walletPrompts += reg.walletPrompts;
          status = await client.airStatus(airIdBytes);
        }
        if (status.status !== 'registered') {
          watcher?.close();
          throw new NotRegisteredError(
            status.status === 'allocating' ? 'Program:NotRegistered' : 'Program:AirOwner',
            status.status === 'allocating'
              ? `Circuit ${airIdHex} (${status.airAddress}) is only partially registered (ALLOCATING).`
              : `Circuit ${airIdHex} (${status.airAddress}) is not registered on chain. Call registerCircuit() first.`,
            { stage: 'prepare' },
          );
        }
      }
      const airAddress = status.airAddress;
      const verifyCeiling = status.verifyCeiling;

      // 2. Prove (or reuse provided proof when resuming).
      let proof: Uint8Array;
      let attempts = 0;
      let proveMs = 0;
      let localVerified = false;
      if (options.proof) {
        proof = options.proof;
        // Verify locally unless caller explicitly wants on-chain rejection test via resume.
        if (options.verifyReadback !== false && !options.resume) {
          const det = await wasm.verifyDetailed(desc, options.publicInputs, proof);
          if (!det.ok) {
            watcher?.close();
            const explanation = await maybeExplainProof(desc, options.publicInputs, proof);
            throw new ProofRejectedError(
              det.error ?? 'Verify:Failed',
              `Proof rejected locally (${det.error ?? 'unknown'})${formatExplanation(explanation)}`,
              { stage: 'verify-local', explanation },
            );
          }
          localVerified = true;
        }
      } else {
        if (!options.inputs) {
          watcher?.close();
          throw new SolmathStarkError('MISSING_INPUTS', 'Either `inputs` (trace/witness) or `proof` must be provided.', {
            stage: 'prove',
          });
        }
        const stats = await client.proveWithStats(desc, options.inputs, options.publicInputs, {
          seed: options.seed,
          seedSource: options.seedSource,
          onProgress: options.onProgress,
        });
        proof = stats.proof;
        attempts = stats.attempts;
        proveMs = stats.proveMs;
        localVerified = true;
      }
      // Skip redundant ~250-450ms server-side simulation when local WASM verification already succeeded
      // (unless caller explicitly requested `simulate: true`).
      const simulate = options.simulate ?? !localVerified;

      const [publicHash, seedInfo] = await Promise.all([sha256(options.publicInputs), stagingSeed('p', proof)]);
      const publicHashHex = toHex(publicHash);
      const proofSeed = options.resume?.seed ?? seedInfo.seed;
      const proofSha256Hex = toHex(seedInfo.digest);

      // 2b. Set up ephemeral session key (in session mode) or use user wallet directly (wallet-batch mode).
      const sessionStore: SessionStore = options.sessionStore ?? defaultSessionStore;
      const recoveryMode = options.sessionRecovery ?? defaultRecoveryMode;
      let sessionKey: EphemeralSessionKey | undefined;
      let sessionProtector: SessionKeyProtector | null = null;
      let persistedKeyId: string | undefined;
      let resumedSession = false;

      if (isSessionMode) {
        const resumeSessionAddr = options.resume?.sessionAddress;
        if (resumeSessionAddr) {
          const rec = await sessionStore.load(resumeSessionAddr);
          if (!rec) {
            throw new WalletError(
              'SESSION_RECORD_NOT_FOUND',
              `Cannot resume session ${resumeSessionAddr}: no persisted session record found.`,
            );
          }
          if (rec.ownerAddress !== userAddress) {
            throw new WalletError(
              'SESSION_OWNER_MISMATCH',
              `Persisted session ${resumeSessionAddr} belongs to ${rec.ownerAddress}, not ${userAddress}.`,
            );
          }
          sessionProtector = resolveSessionKeyProtector(
            recoveryMode,
            options.signer,
            options.sessionKeyProtector ?? config.sessionKeyProtector,
            rec.envelope.kdf,
          );
          if (!sessionProtector) {
            throw new WalletError(
              'SESSION_PROTECTOR_UNAVAILABLE',
              `Cannot decrypt session ${resumeSessionAddr}: no key protector available.`,
            );
          }
          const rawSeed = await sessionProtector.unwrap(rec.envelope, {
            ownerAddress: rec.ownerAddress,
            sessionAddress: rec.sessionAddress,
          });
          sessionKey = await EphemeralSessionKey.fromSeed(rawSeed);
          rawSeed.fill(0);
          if (sessionKey.address !== rec.sessionAddress) {
            sessionKey.zeroize();
            throw new WalletError(
              'SESSION_ADDRESS_MISMATCH',
              `Decrypted session key address ${sessionKey.address} does not match ${rec.sessionAddress}.`,
            );
          }
          persistedKeyId = rec.envelope.keyId;
          resumedSession = true;
        } else {
          sessionKey = await EphemeralSessionKey.generate();
          sessionProtector = resolveSessionKeyProtector(
            recoveryMode,
            options.signer,
            options.sessionKeyProtector ?? config.sessionKeyProtector,
          );
        }
      }

      const payer = sessionKey ? sessionKey.address : userAddress;
      const execSigner: SolmathSigner = sessionKey ? sessionKey.signer : options.signer;
      const txFeePayer: Address = !sessionKey && feeSponsor ? feeSponsor.address : payer;

      try {
        const proofAccount = await deriveCreateWithSeedAddress(payer, proofSeed, programs.upload);
        const writeChunkBytes = computeWriteChunkBytes({
          feePayer: txFeePayer,
          payer,
          targetAccount: proofAccount,
          uploadProgram: programs.upload,
          seed: proofSeed,
          priorityFeeMicroLamports: priorityFee,
        });
        const totalChunks = Math.ceil(proof.length / writeChunkBytes);

        // 3. Re-derive current on-chain upload state (supports seamless reload-and-resume).
        options.onProgress?.({ phase: 'preparing', message: 'Checking on-chain staging state...' });
        const existingProofAcc = await rpc.getAccountInfo(proofAccount, commitment);
        let needCreateProof = !existingProofAcc;
        let missingChunks: number[];
        let confirmedSet = new Set<number>();

        if (existingProofAcc) {
          if (existingProofAcc.owner !== programs.upload || existingProofAcc.data.length !== proof.length) {
            throw new UploadError(
              'STAGING_ACCOUNT_IN_USE',
              `Staging account ${proofAccount} is already in use with unexpected owner or size.`,
            );
          }
          missingChunks = findDifferingChunks(proof, existingProofAcc.data, writeChunkBytes).chunks;
          const missingLookup = new Set(missingChunks);
          for (let i = 0; i < totalChunks; i++) {
            if (!missingLookup.has(i)) confirmedSet.add(i);
          }
        } else {
          // Fresh Solana accounts are zero-initialized, so all-zero padding chunks need no WRITE tx.
          missingChunks = [];
          for (let i = 0; i < totalChunks; i++) {
            if (isAllZero(chunkSlice(proof, i, writeChunkBytes))) {
              confirmedSet.add(i);
            } else {
              missingChunks.push(i);
            }
          }
        }

        const handle: UploadHandle = {
          version: 1,
          airIdHex,
          airAddress,
          payer,
          signingMode,
          ...(sessionKey ? { ownerAddress: userAddress, sessionAddress: sessionKey.address } : {}),
          seed: proofSeed,
          proofAccount,
          proofLength: proof.length,
          proofSha256Hex,
          totalChunks,
          confirmedChunks: [...confirmedSet].sort((a, b) => a - b),
          stage: missingChunks.length === 0 ? 'uploaded' : existingProofAcc ? 'uploading' : 'created',
        };
        options.onHandle?.({ ...handle, confirmedChunks: [...handle.confirmedChunks] });

        // 4. Determine caller mode, record account (always anchored to userAddress!), and public-input staging.
        const useExampleCaller = callerMode !== 'direct' && !customCaller;
        const funderAddress: Address = feeSponsor ? feeSponsor.address : userAddress;
        let recordAccount: Address | undefined;
        let needCreateRecord = false;
        let needDelegateRecord = false;
        let pubStageSeed: string | undefined;
        let pubStageAccount: Address | undefined;
        let needCreatePub = false;
        let missingPubChunks: number[] = [];

        const preparePubStaging = async () => {
          const pubSeedInfo = await stagingSeed('u', options.publicInputs);
          pubStageSeed = pubSeedInfo.seed;
          pubStageAccount = await deriveCreateWithSeedAddress(payer, pubStageSeed, programs.upload);
          const existingPub = await rpc.getAccountInfo(pubStageAccount, commitment);
          if (!existingPub) {
            needCreatePub = true;
            missingPubChunks = Array.from(
              { length: Math.ceil(options.publicInputs.length / writeChunkBytes) },
              (_, i) => i,
            );
          } else if (existingPub.owner === programs.upload && existingPub.data.length === options.publicInputs.length) {
            missingPubChunks = findDifferingChunks(options.publicInputs, existingPub.data, writeChunkBytes).chunks;
          } else {
            throw new UploadError(
              'STAGING_ACCOUNT_IN_USE',
              `Public-input staging account ${pubStageAccount} exists with unexpected owner or size.`,
            );
          }
        };

        if (useExampleCaller) {
          recordAccount = await deriveCreateWithSeedAddress(userAddress, RECORD_SEED, programs.caller);
          const existingRec = await rpc.getAccountInfo(recordAccount, commitment);
          if (!existingRec) {
            needCreateRecord = true;
          } else if (existingRec.owner !== programs.caller || existingRec.data.length !== RECORD_BYTES) {
            throw new UploadError(
              'RECORD_ACCOUNT_INVALID',
              `Record account ${recordAccount} exists with unexpected owner or length.`,
            );
          }
          if (sessionKey) {
            const wantDelegate = addressToBytes(sessionKey.address);
            if (!existingRec || !bytesEqual(existingRec.data.subarray(73, 105), wantDelegate)) {
              needDelegateRecord = true;
            }
          }

          const allowInline =
            typeof callerMode === 'object' && callerMode.mode === 'example'
              ? (callerMode.allowInlineSource ?? true)
              : true;
          const forceStagePub =
            typeof callerMode === 'object' && callerMode.mode === 'example'
              ? Boolean(callerMode.stagePublicInputs)
              : false;
          let inlineFits = false;
          if (!forceStagePub && (allowInline || options.publicInputs.length === 12)) {
            const probeSource = allowInline
              ? ({ kind: 'inline', bytes: options.publicInputs } as const)
              : ({ kind: 'fib', bytes: options.publicInputs } as const);
            const probeWire = buildUnsignedTransaction({
              feePayer: txFeePayer,
              lifetime: { blockhash: SYSTEM_PROGRAM_ID, lastValidBlockHeight: 0n },
              instructions: [
                ...defaultVerifyBudgetInstructions(verifyCeiling, priorityFee),
                callerCheckInstruction({
                  programs,
                  airId: airIdBytes,
                  airAccount: airAddress,
                  proofAccount,
                  recordAccount: recordAccount!,
                  authority: payer,
                  publicSource: probeSource,
                }),
              ],
              checkPacketLimit: false,
            });
            inlineFits = probeWire.length <= PACKET_BYTES;
          }

          if (!inlineFits) {
            await preparePubStaging();
          }
        } else if (customCaller?.stagePublicInputs) {
          await preparePubStaging();
        }

        // 4b. In session mode: persist encrypted session key BEFORE funding, then execute ONE wallet approval.
        let fundSig: string | undefined;
        let fundMs: number | undefined;
        let sessionFundedLamports: bigint | undefined;
        let sessionSweptLamports: bigint | undefined;
        let sweepSig: string | undefined;
        let sweepMs: number | undefined;

        let proofRentLamports = existingProofAcc?.lamports ?? 0n;
        let pubRentLamports = 0n;
        let recordRentLamports = 0n;

        const rentQueries: Array<Promise<void>> = [];
        if (needCreateProof) {
          rentQueries.push(
            rpc.getMinimumBalanceForRentExemption(proof.length).then((r) => {
              proofRentLamports = r;
            }),
          );
        }
        if (needCreateRecord) {
          rentQueries.push(
            rpc.getMinimumBalanceForRentExemption(RECORD_BYTES).then((r) => {
              recordRentLamports = r;
            }),
          );
        }
        if (needCreatePub) {
          rentQueries.push(
            rpc.getMinimumBalanceForRentExemption(options.publicInputs.length).then((r) => {
              pubRentLamports = r;
            }),
          );
        }
        let rentFloorLamports = 0n;
        if (sessionKey) {
          rentQueries.push(
            rpc.getMinimumBalanceForRentExemption(0).then((r) => {
              rentFloorLamports = r;
            }),
          );
        }
        let lifetime = await getCachedBlockhash(true, bhCounter);
        let lifetimeFetchedAt = performance.now();
        await Promise.all([Promise.all(rentQueries), wsConnectPromise]);
        const activeWatcher = watcher?.connected ? watcher : undefined;

        if (sessionKey) {
          const fundingPlan = computeSessionFunding({
            proofRentLamports: needCreateProof ? proofRentLamports : 0n,
            pubRentLamports: needCreatePub ? pubRentLamports : 0n,
            rentFloorLamports,
            needCreate: needCreateProof || needCreatePub,
            writeCount: missingPubChunks.length + missingChunks.length,
            closeAfterVerify,
            verifyComputeLimit: verifyComputeUnitLimit(verifyCeiling),
            priorityFeeMicroLamports: priorityFee,
            feeMarginLamports: options.sessionFeeMarginLamports,
          });

          const currentSessionBal = resumedSession ? await getBalance(sessionKey.address) : 0n;
          const deficit =
            fundingPlan.fundingLamports > currentSessionBal
              ? fundingPlan.fundingLamports - currentSessionBal
              : 0n;

          // Persist encrypted session record BEFORE sending funds so a reload/crash can always recover.
          if (!resumedSession && sessionProtector) {
            const envelope = await sessionKey.wrap(sessionProtector, userAddress);
            persistedKeyId = envelope.keyId;
            await sessionStore.save({
              version: 1,
              sessionAddress: sessionKey.address,
              ownerAddress: userAddress,
              airIdHex,
              proofSeed,
              proofAccount,
              proofLength: proof.length,
              proofSha256Hex,
              pubStageSeed,
              pubStageAccount,
              createdAt: Date.now(),
              envelope,
            });
          }

          if (deficit > 0n || needCreateRecord || needDelegateRecord) {
            const fundIxs: Instruction[] = [...makeSmallBudget()];
            if (needCreateRecord && recordAccount) {
              fundIxs.push(
                createAccountWithSeedInstruction({
                  payer: funderAddress,
                  base: userAddress,
                  newAccount: recordAccount,
                  seed: RECORD_SEED,
                  lamports: recordRentLamports,
                  space: RECORD_BYTES,
                  owner: programs.caller,
                }),
              );
            }
            if (needDelegateRecord && recordAccount) {
              fundIxs.push(
                callerDelegateInstruction({
                  callerProgram: programs.caller,
                  recordAccount,
                  owner: userAddress,
                  delegate: sessionKey.address,
                }),
              );
            }
            if (deficit > 0n) {
              fundIxs.push(
                systemTransferInstruction({
                  from: funderAddress,
                  to: sessionKey.address,
                  lamports: deficit,
                }),
              );
            }
            const fundUnsigned = buildUnsignedTransaction({
              feePayer: funderAddress,
              lifetime,
              instructions: fundIxs,
              label: 'fund ephemeral session key',
            });
            let fundSigned: Uint8Array;
            if (feeSponsor) {
              let partial = fundUnsigned;
              if (needCreateRecord || needDelegateRecord) {
                options.onProgress?.({
                  phase: 'signing',
                  message: 'Requesting 1 wallet approval to authorize caller record account...',
                  total: 1,
                });
                partial = await options.signer.signTransaction(partial);
                walletPrompts += 1;
              }
              fundSigned = await feeSponsor.sponsorTransaction(partial, {
                kind: 'fund',
                airIdHex,
                userAddress,
                sessionAddress: sessionKey.address,
              });
            } else {
              options.onProgress?.({
                phase: 'signing',
                message: 'Requesting 1 wallet approval to fund ephemeral session key...',
                total: 1,
              });
              fundSigned = await options.signer.signTransaction(fundUnsigned);
              walletPrompts += 1;
            }

            const tf0 = performance.now();
            options.onProgress?.({ phase: 'funding', message: 'Funding ephemeral session key...' });
            const fundConf = await confirmSingle(
              fundSigned,
              'fund ephemeral session key',
              'upload',
              30_000,
              pollIntervalMs,
              activeWatcher,
              rebroadcastIntervalMs,
            );
            fundSig = fundConf.signature;
            fundMs = performance.now() - tf0;
            sessionFundedLamports = deficit;
            needCreateRecord = false;
            needDelegateRecord = false;
            // Reuse the fresh blockhash fetched moments ago (valid ~60-90s; saves an RPC RTT).
            lifetime = await getCachedBlockhash(false, bhCounter);
          }
        }

        // 5. Build the unsigned batch for create + writes + verify + close.
        const unsignedBatch: Uint8Array[] = [];
        let createBatchIdx = -1;

        if (needCreateProof || needCreateRecord || needCreatePub) {
          const createIxs: Instruction[] = [...makeSmallBudget()];
          if (needCreateProof) {
            createIxs.push(
              createAccountWithSeedInstruction({
                payer,
                newAccount: proofAccount,
                seed: proofSeed,
                lamports: proofRentLamports,
                space: proof.length,
                owner: programs.upload,
              }),
            );
          }
          if (needCreateRecord && recordAccount) {
            createIxs.push(
              createAccountWithSeedInstruction({
                payer,
                newAccount: recordAccount,
                seed: RECORD_SEED,
                lamports: recordRentLamports,
                space: RECORD_BYTES,
                owner: programs.caller,
              }),
            );
          }
          if (needCreatePub && pubStageAccount && pubStageSeed) {
            createIxs.push(
              createAccountWithSeedInstruction({
                payer,
                newAccount: pubStageAccount,
                seed: pubStageSeed,
                lamports: pubRentLamports,
                space: options.publicInputs.length,
                owner: programs.upload,
              }),
            );
          }
          createBatchIdx = unsignedBatch.length;
          unsignedBatch.push(
            buildUnsignedTransaction({
              feePayer: txFeePayer,
              lifetime,
              instructions: createIxs,
              label: 'create staging accounts',
            }),
          );
        }

        const pubWriteEntries: Array<{ chunkIndex: number; batchIdx: number }> = [];
        if (pubStageAccount && pubStageSeed) {
          for (const ci of missingPubChunks) {
            pubWriteEntries.push({ chunkIndex: ci, batchIdx: unsignedBatch.length });
            unsignedBatch.push(
              buildUnsignedTransaction({
                feePayer: txFeePayer,
                lifetime,
                instructions: makeWriteInstructions(
                  pubStageAccount,
                  payer,
                  pubStageSeed,
                  ci * writeChunkBytes,
                  chunkSlice(options.publicInputs, ci, writeChunkBytes),
                ),
                label: `public-input write chunk ${ci}`,
              }),
            );
          }
        }

        const proofWriteEntries: Array<{ chunkIndex: number; batchIdx: number }> = [];
        for (const ci of missingChunks) {
          proofWriteEntries.push({ chunkIndex: ci, batchIdx: unsignedBatch.length });
          unsignedBatch.push(
            buildUnsignedTransaction({
              feePayer: txFeePayer,
              lifetime,
              instructions: makeWriteInstructions(
                proofAccount,
                payer,
                proofSeed,
                ci * writeChunkBytes,
                chunkSlice(proof, ci, writeChunkBytes),
              ),
              label: `proof write chunk ${ci}`,
            }),
          );
        }

        const buildVerifyIxList = async (): Promise<Instruction[]> => {
          const extraCu = customCaller?.extraComputeUnits;
          const budget = defaultVerifyBudgetInstructions(verifyCeiling, priorityFee, extraCu);
          const directVerifyIx = buildVerifyInstruction({
            verifierProgram: programs.verifier,
            airAccount: airAddress,
            proofAccount,
            publicInputs: options.publicInputs,
          });
          if (customCaller) {
            const ctx: CustomCallerContext = {
              programs,
              airId: airIdBytes,
              airIdHex,
              airAccount: airAddress,
              proofAccount,
              publicInputs: options.publicInputs,
              publicHash,
              publicHashHex,
              ...(pubStageAccount ? { publicAccount: pubStageAccount } : {}),
              payer: txFeePayer,
              userAddress,
              verifyCeiling,
              verifyInstruction: directVerifyIx,
            };
            const built = await customCaller.buildInstruction(ctx);
            const list = Array.isArray(built) ? built : [built];
            return [...budget, ...list];
          }
          if (!useExampleCaller) {
            return [...budget, directVerifyIx];
          }
          const allowInline =
            typeof callerMode === 'object' && callerMode.mode === 'example'
              ? (callerMode.allowInlineSource ?? true)
              : true;
          const publicSource = pubStageAccount
            ? ({ kind: 'account', address: pubStageAccount } as const)
            : allowInline
              ? ({ kind: 'inline', bytes: options.publicInputs } as const)
              : ({ kind: 'fib', bytes: options.publicInputs } as const);
          return [
            ...budget,
            callerCheckInstruction({
              programs,
              airId: airIdBytes,
              airAccount: airAddress,
              proofAccount,
              recordAccount: recordAccount!,
              authority: payer,
              publicSource,
            }),
          ];
        };

        const verifyBatchIdx = unsignedBatch.length;
        unsignedBatch.push(
          buildUnsignedTransaction({
            feePayer: txFeePayer,
            lifetime,
            instructions: await buildVerifyIxList(),
            label: 'VERIFY',
          }),
        );

        const buildCloseIxList = (): Instruction[] => {
          const ixs: Instruction[] = [
            ...makeSmallBudget(),
            uploadCloseInstruction({
              uploadProgram: programs.upload,
              targetAccount: proofAccount,
              payer,
              seed: proofSeed,
            }),
          ];
          if (pubStageAccount && pubStageSeed) {
            ixs.push(
              uploadCloseInstruction({
                uploadProgram: programs.upload,
                targetAccount: pubStageAccount,
                payer,
                seed: pubStageSeed,
              }),
            );
          }
          return ixs;
        };

        let closeBatchIdx = -1;
        if (closeAfterVerify) {
          closeBatchIdx = unsignedBatch.length;
          unsignedBatch.push(
            buildUnsignedTransaction({
              feePayer: txFeePayer,
              lifetime,
              instructions: buildCloseIxList(),
              label: 'close staging account',
            }),
          );
        }

        if (!sessionKey) {
          options.onProgress?.({
            phase: 'signing',
            message: options.signer.supportsBatchSign
              ? `Requesting 1 wallet approval for ${unsignedBatch.length} transaction(s)...`
              : `Requesting ${unsignedBatch.length} wallet approvals (wallet does not support batch signing)...`,
            total: unsignedBatch.length,
          });
        }
        const initialSign = await signTransactionBatch(execSigner, unsignedBatch);
        if (!sessionKey) {
          walletPrompts += initialSign.walletPrompts;
        }
        const signedBatch =
          !sessionKey && feeSponsor
            ? await sponsorBatch(feeSponsor, initialSign.signedTxs, {
                kind: 'batch',
                airIdHex,
                userAddress,
              })
            : initialSign.signedTxs;

        let createMs = 0;
        let createSig: string | undefined;
        const writeSigs: string[] = [];
        let uploadedChunks = 0;
        let retriedChunks = 0;

        // Helper to close staging account(s) and sweep session funds back on failure.
        const cleanupSessionStorage = async (): Promise<void> => {
          if (!sessionKey) return;
          try {
            await sessionStore.delete(sessionKey.address);
          } catch {
            // Best-effort.
          }
          if (persistedKeyId) {
            try {
              await sessionProtector?.cleanup?.(persistedKeyId);
            } catch {
              // Best-effort.
            }
          }
        };

        const bestEffortCloseAndSweep = async (forceSweep = true): Promise<bigint> => {
          let closedRent = 0n;
          if (closeAfterVerify || (sessionKey && forceSweep)) {
            try {
              const proofAcc = await rpc.getAccountInfo(proofAccount, commitment);
              const pubAcc = pubStageAccount ? await rpc.getAccountInfo(pubStageAccount, commitment) : null;
              const openIxs: Instruction[] = [...makeSmallBudget()];
              let anyOpen = false;
              if (proofAcc && proofAcc.owner === programs.upload) {
                anyOpen = true;
                closedRent += proofAcc.lamports;
                openIxs.push(
                  uploadCloseInstruction({
                    uploadProgram: programs.upload,
                    targetAccount: proofAccount,
                    payer,
                    seed: proofSeed,
                  }),
                );
              }
              if (pubAcc && pubAcc.owner === programs.upload && pubStageAccount && pubStageSeed) {
                anyOpen = true;
                closedRent += pubAcc.lamports;
                openIxs.push(
                  uploadCloseInstruction({
                    uploadProgram: programs.upload,
                    targetAccount: pubStageAccount,
                    payer,
                    seed: pubStageSeed,
                  }),
                );
              }
              if (anyOpen) {
                const closeTx = sessionKey
                  ? await sessionKey.signer.signTransaction(
                      buildUnsignedTransaction({
                        feePayer: payer,
                        lifetime: await rpc.getLatestBlockhash(),
                        instructions: openIxs,
                        label: 'close staging account',
                      }),
                    )
                  : closeBatchIdx >= 0
                    ? signedBatch[closeBatchIdx]!
                    : await (async () => {
                        const signed = (
                          await signTransactionBatch(execSigner, [
                            buildUnsignedTransaction({
                              feePayer: txFeePayer,
                              lifetime: await rpc.getLatestBlockhash(),
                              instructions: openIxs,
                              label: 'close staging account',
                            }),
                          ])
                        ).signedTxs[0]!;
                        return feeSponsor
                          ? feeSponsor.sponsorTransaction(signed, { kind: 'close', airIdHex, userAddress })
                          : signed;
                      })();
                await confirmSingle(closeTx, 'close staging account', 'close', 15_000, pollIntervalMs);
              }
            } catch {
              closedRent = 0n;
            }
          }
          if (sessionKey && forceSweep) {
            try {
              await sweepSessionKey({
                sessionKey,
                destination: funderAddress,
                expectedMinBalance: closedRent,
                pollIntervalMs,
              });
              await cleanupSessionStorage();
            } catch {
              // Keep persisted session record intact so recoverSession() can still sweep later!
            }
          }
          return closedRent;
        };

        // 6. Execute Stage 1: Create staging accounts.
        const uploadPhaseStart = performance.now();
        let totalDispatchMs = 0;
        let totalConfirmWaitMs = 0;
        let totalPollCalls = 0;
        let totalWsConfirmed = 0;
        let totalRebroadcasts = 0;

        if (createBatchIdx >= 0) {
          const tc0 = performance.now();
          options.onProgress?.({ phase: 'creating-account', message: 'Creating proof staging account...' });
          try {
            const conf = await confirmSingle(
              signedBatch[createBatchIdx]!,
              'create staging accounts',
              'upload',
              30_000,
              pollIntervalMs,
              activeWatcher,
              rebroadcastIntervalMs,
            );
            createSig = conf.signature;
            createMs = performance.now() - tc0;
            handle.stage = 'uploading';
            options.onHandle?.({ ...handle, confirmedChunks: [...handle.confirmedChunks] });
          } catch (err) {
            if (sessionKey && options.sweepOnFailure !== false) {
              await bestEffortCloseAndSweep(true);
            }
            throw err;
          }
        }

        // 7. Execute Stage 2: Parallel chunk upload (public inputs if staged + proof chunks) with retries.
        const tu0 = performance.now();
        if (pubWriteEntries.length > 0) {
          const pubRes = await sendParallelChunkBatch({
            signedTxs: pubWriteEntries.map((w) => ({ chunkIndex: w.chunkIndex, wire: signedBatch[w.batchIdx]! })),
            concurrency,
            roundTimeoutMs,
            pollIntervalMs,
            rebroadcastIntervalMs,
            watcher: activeWatcher,
          });
          totalDispatchMs += pubRes.stats.dispatchMs;
          totalConfirmWaitMs += pubRes.stats.confirmWaitMs;
          totalPollCalls += pubRes.stats.pollCalls;
          totalWsConfirmed += pubRes.stats.wsConfirmed;
          totalRebroadcasts += pubRes.stats.rebroadcasts;
          writeSigs.push(...pubRes.confirmed.values());
          if (pubRes.failed.length > 0 && pubStageAccount && pubStageSeed) {
            const freshLife = await getCachedBlockhash(true, bhCounter);
            const retryUnsigned = pubRes.failed.map((ci) =>
              buildUnsignedTransaction({
                feePayer: txFeePayer,
                lifetime: freshLife,
                instructions: makeWriteInstructions(
                  pubStageAccount!,
                  payer,
                  pubStageSeed!,
                  ci * writeChunkBytes,
                  chunkSlice(options.publicInputs, ci, writeChunkBytes),
                ),
                label: `public-input retry chunk ${ci}`,
              }),
            );
            const retrySign = await signTransactionBatch(execSigner, retryUnsigned);
            if (!sessionKey) walletPrompts += retrySign.walletPrompts;
            const retrySignedTxs =
              !sessionKey && feeSponsor
                ? await sponsorBatch(feeSponsor, retrySign.signedTxs, { kind: 'write', airIdHex, userAddress })
                : retrySign.signedTxs;
            const pubRes2 = await sendParallelChunkBatch({
              signedTxs: pubRes.failed.map((ci, i) => ({ chunkIndex: ci, wire: retrySignedTxs[i]! })),
              concurrency,
              roundTimeoutMs,
              pollIntervalMs,
              rebroadcastIntervalMs,
              watcher: activeWatcher,
            });
            totalDispatchMs += pubRes2.stats.dispatchMs;
            totalConfirmWaitMs += pubRes2.stats.confirmWaitMs;
            totalPollCalls += pubRes2.stats.pollCalls;
            totalWsConfirmed += pubRes2.stats.wsConfirmed;
            totalRebroadcasts += pubRes2.stats.rebroadcasts;
            writeSigs.push(...pubRes2.confirmed.values());
            if (pubRes2.failed.length > 0) {
              if (options.sweepOnFailure) {
                await bestEffortCloseAndSweep(true);
              }
              throw new UploadError('PUBLIC_UPLOAD_FAILED', 'Failed to upload public-input staging chunks.', { handle });
            }
          }
        }

        let currentSignedWrites: Array<{ chunkIndex: number; wire: Uint8Array }> = proofWriteEntries.map((w) => ({
          chunkIndex: w.chunkIndex,
          wire: signedBatch[w.batchIdx]!,
        }));
        let usedFreshBlockhash = false;

        for (let round = 1; round <= maxRounds && currentSignedWrites.length > 0; round++) {
          options.onProgress?.({
            phase: 'uploading',
            message:
              round === 1
                ? `Uploading proof (${confirmedSet.size}/${totalChunks} chunks)...`
                : `Retrying ${currentSignedWrites.length} missing chunk(s) (round ${round}/${maxRounds})...`,
            completed: confirmedSet.size,
            total: totalChunks,
          });

          const roundRes = await sendParallelChunkBatch({
            signedTxs: currentSignedWrites,
            concurrency,
            roundTimeoutMs,
            pollIntervalMs,
            rebroadcastIntervalMs,
            watcher: activeWatcher,
            onChunkConfirmed: (ci, sig) => {
              confirmedSet.add(ci);
              uploadedChunks++;
              writeSigs.push(sig);
              handle.confirmedChunks = [...confirmedSet].sort((a, b) => a - b);
              options.onHandle?.({ ...handle, confirmedChunks: [...handle.confirmedChunks] });
              options.onProgress?.({
                phase: 'uploading',
                message: `Uploaded ${confirmedSet.size}/${totalChunks} chunks`,
                completed: confirmedSet.size,
                total: totalChunks,
              });
            },
          });
          totalDispatchMs += roundRes.stats.dispatchMs;
          totalConfirmWaitMs += roundRes.stats.confirmWaitMs;
          totalPollCalls += roundRes.stats.pollCalls;
          totalWsConfirmed += roundRes.stats.wsConfirmed;
          totalRebroadcasts += roundRes.stats.rebroadcasts;

          if (roundRes.failed.length === 0) {
            currentSignedWrites = [];
            break;
          }

          // Re-check on chain before resending (some dropped responses may actually have landed).
          const onChainAcc = await rpc.getAccountInfo(proofAccount, commitment);
          let remaining = roundRes.failed;
          if (onChainAcc && onChainAcc.data.length === proof.length) {
            const diff = findDifferingChunks(proof, onChainAcc.data, writeChunkBytes).chunks;
            remaining = diff;
            const diffSet = new Set(diff);
            for (let i = 0; i < totalChunks; i++) {
              if (!diffSet.has(i)) confirmedSet.add(i);
            }
            handle.confirmedChunks = [...confirmedSet].sort((a, b) => a - b);
            options.onHandle?.({ ...handle, confirmedChunks: [...handle.confirmedChunks] });
          }

          if (remaining.length === 0) {
            currentSignedWrites = [];
            break;
          }

          if (round === maxRounds) {
            if (options.sweepOnFailure) {
              await bestEffortCloseAndSweep(true);
            }
            throw new UploadError(
              'UPLOAD_ROUNDS_EXHAUSTED',
              `${remaining.length} proof chunk(s) remained unconfirmed after ${maxRounds} round(s). Pass the saved handle to resume or call recoverSession() to sweep funds back.`,
              { handle, details: { remainingChunks: remaining } },
            );
          }

          retriedChunks += remaining.length;
          const freshLifetime = await getCachedBlockhash(true, bhCounter);
          usedFreshBlockhash = true;
          const retryUnsigned = remaining.map((ci) =>
            buildUnsignedTransaction({
              feePayer: txFeePayer,
              lifetime: freshLifetime,
              instructions: makeWriteInstructions(
                proofAccount,
                payer,
                proofSeed,
                ci * writeChunkBytes,
                chunkSlice(proof, ci, writeChunkBytes),
              ),
              label: `proof retry chunk ${ci}`,
            }),
          );
          const retrySigned = await signTransactionBatch(execSigner, retryUnsigned);
          if (!sessionKey) walletPrompts += retrySigned.walletPrompts;
          const retryTxs =
            !sessionKey && feeSponsor
              ? await sponsorBatch(feeSponsor, retrySigned.signedTxs, { kind: 'write', airIdHex, userAddress })
              : retrySigned.signedTxs;
          currentSignedWrites = remaining.map((ci, i) => ({ chunkIndex: ci, wire: retryTxs[i]! }));
        }
        const uploadMs = performance.now() - tu0;
        handle.stage = 'uploaded';
        options.onHandle?.({ ...handle, confirmedChunks: [...handle.confirmedChunks] });

        // 8. Stage 3: Full on-chain byte read-back verification before VERIFY.
        let readbackMs = 0;
        if (verifyReadback) {
          const tr0 = performance.now();
          options.onProgress?.({ phase: 'verifying-upload', message: 'Verifying staged proof bytes on chain...' });
          let matched = false;
          let lastDiff: { chunks: number[]; firstOffset?: number } = { chunks: [] };
          for (let attempt = 0; attempt < 3; attempt++) {
            const acc = await rpc.getAccountInfo(proofAccount, commitment);
            if (!acc || acc.owner !== programs.upload || acc.data.length !== proof.length) {
              lastDiff = { chunks: Array.from({ length: totalChunks }, (_, i) => i), firstOffset: 0 };
            } else {
              lastDiff = findDifferingChunks(proof, acc.data, writeChunkBytes);
              if (lastDiff.chunks.length === 0) {
                matched = true;
                break;
              }
            }
            if (attempt < 2) await sleep(250);
          }
          readbackMs = performance.now() - tr0;
          if (!matched) {
            await bestEffortCloseAndSweep(true);
            throw new UploadIntegrityError(
              `Staged proof on chain does not match local proof bytes (${lastDiff.chunks.length} differing chunk(s), first mismatch at byte ${lastDiff.firstOffset ?? 0}). Verification aborted and staging rent refunded.`,
              lastDiff.chunks,
              { firstDiffOffset: lastDiff.firstOffset, handle },
            );
          }
        }

        // 9. Stage 4: Verify on chain and authenticate 73-byte ASTKRES1 return data.
        const tv0 = performance.now();
        options.onProgress?.({ phase: 'verifying-onchain', message: 'Verifying STARK proof on Solana...' });
        let verifySignedTx = signedBatch[verifyBatchIdx]!;
        let closeSignedTx = closeBatchIdx >= 0 ? signedBatch[closeBatchIdx]! : undefined;

        // If upload took a long time and the initial blockhash might have expired, refresh verify+close+sweep.
        if (uploadMs > 35_000) {
          const freshLife = await getCachedBlockhash(true, bhCounter);
          lifetime = freshLife;
          lifetimeFetchedAt = performance.now();
          const refreshUnsigned = [
            buildUnsignedTransaction({
              feePayer: txFeePayer,
              lifetime: freshLife,
              instructions: await buildVerifyIxList(),
              label: 'VERIFY',
            }),
            ...(closeAfterVerify
              ? [
                  buildUnsignedTransaction({
                    feePayer: txFeePayer,
                    lifetime: freshLife,
                    instructions: buildCloseIxList(),
                    label: 'close staging account',
                  }),
                ]
              : []),
          ];
          const refreshed = await signTransactionBatch(execSigner, refreshUnsigned);
          if (!sessionKey) walletPrompts += refreshed.walletPrompts;
          const refreshedTxs =
            !sessionKey && feeSponsor
              ? await sponsorBatch(feeSponsor, refreshed.signedTxs, { kind: 'verify', airIdHex, userAddress })
              : refreshed.signedTxs;
          verifySignedTx = refreshedTxs[0]!;
          if (closeAfterVerify) closeSignedTx = refreshedTxs[1]!;
        }

        if (simulate) {
          const sim = await rpc.simulateTransaction(toBase64(verifySignedTx));
          if (sim.err) {
            await bestEffortCloseAndSweep(true);
            const explanation = await maybeExplainProof(desc, options.publicInputs, proof);
            throw mapProgramError(sim.err, 'verify', sim.logs, explanation);
          }
        }

        let verifyConf: { signature: string; slot: bigint };
        try {
          verifyConf = await confirmSingle(
            verifySignedTx,
            'VERIFY',
            'verify',
            45_000,
            pollIntervalMs,
            activeWatcher,
            rebroadcastIntervalMs,
          );
        } catch (err) {
          await bestEffortCloseAndSweep(true);
          if (err instanceof SolmathStarkError) throw err;
          const explanation = await maybeExplainProof(desc, options.publicInputs, proof);
          throw mapProgramError(err, 'verify', undefined, explanation);
        }
        const verifyConfirmedAt = performance.now();

        // Fetch transaction metadata to authenticate the 73-byte return data.
        let txDetail = null;
        for (let i = 0; i < 30; i++) {
          txDetail = await rpc.getTransaction(verifyConf.signature, commitment);
          if (txDetail) break;
          await sleep(100);
        }
        if (!txDetail) {
          await bestEffortCloseAndSweep(true);
          throw new ReturnDataError(
            'RETURN_DATA_UNAVAILABLE',
            `Verification transaction ${verifyConf.signature} confirmed, but getTransaction did not return metadata.`,
            { stage: 'verify' },
          );
        }
        if (txDetail.err) {
          await bestEffortCloseAndSweep(true);
          const explanation = await maybeExplainProof(desc, options.publicInputs, proof);
          throw mapProgramError(txDetail.err, 'verify', txDetail.logs, explanation);
        }
        const expectReturnData = customCaller ? (customCaller.expectReturnData ?? true) : true;
        let parsedReturn: VerifiedReturnData | undefined;
        if (txDetail.returnData) {
          if (txDetail.returnData.programId === programs.verifier) {
            const wantReturn = expectedReturnData(airIdBytes, publicHash);
            if (!bytesEqual(txDetail.returnData.data, wantReturn)) {
              await bestEffortCloseAndSweep(true);
              throw new ReturnDataError(
                'Cpi:Malformed',
                'Verifier return data did not match expected ASTKRES1 || airId || SHA-256(publicInputs) || 0x01.',
                { stage: 'verify' },
              );
            }
            parsedReturn = parseReturnData(programs.verifier, txDetail.returnData.data)!;
          } else if (expectReturnData) {
            await bestEffortCloseAndSweep(true);
            throw new ReturnDataError(
              'Cpi:WrongProgram',
              `Return data came from ${txDetail.returnData.programId}, expected verifier ${programs.verifier}.`,
              { stage: 'verify' },
            );
          }
        } else if (expectReturnData) {
          await bestEffortCloseAndSweep(true);
          throw new ReturnDataError(
            'Cpi:NoReturnData',
            'Verification transaction succeeded without ASTKRES1 return data.',
            { stage: 'verify' },
          );
        }
        const verifyDoneAt = performance.now();
        const verifyMs = verifyDoneAt - tv0;
        handle.stage = 'verified';
        options.onHandle?.({ ...handle, confirmedChunks: [...handle.confirmedChunks] });

        // 10. Stage 5: Close staging account(s) and refund rent.
        let closeMs = 0;
        let closeSig: string | undefined;
        let rentRefundedLamports = 0n;
        if (closeAfterVerify && closeSignedTx) {
          const tcl0 = performance.now();
          options.onProgress?.({ phase: 'closing', message: 'Closing staging account and refunding rent...' });
          const closeConf = await confirmSingle(
            closeSignedTx,
            'close staging account',
            'close',
            30_000,
            pollIntervalMs,
            activeWatcher,
            rebroadcastIntervalMs,
          );
          closeSig = closeConf.signature;
          rentRefundedLamports = proofRentLamports + pubRentLamports;
          closeMs = performance.now() - tcl0;
          handle.stage = 'closed';
          options.onHandle?.({ ...handle, confirmedChunks: [...handle.confirmedChunks] });
        }

        // 11. Stage 6 (session mode): Sweep ALL remaining lamports (refunded rent + rent floor + unused fees)
        // back to the funder (sponsor when sponsored, otherwise user wallet), leaving 0 lamports in session account.
        if (sessionKey) {
          const tsw0 = performance.now();
          options.onProgress?.({ phase: 'sweeping', message: 'Sweeping refunded rent and unused fees back to wallet...' });
          const sweepLifetime =
            performance.now() - lifetimeFetchedAt > 20_000
              ? await getCachedBlockhash(true, bhCounter)
              : lifetime;
          const sweep = await sweepSessionKey({
            sessionKey,
            destination: funderAddress,
            expectedMinBalance: rentRefundedLamports,
            pollIntervalMs,
            lifetime: sweepLifetime,
            watcher: activeWatcher,
          });
          sweepSig = sweep.signature;
          sessionSweptLamports = sweep.sweptLamports;
          sweepMs = performance.now() - tsw0;
          if (closeAfterVerify && sweep.remainingLamports === 0n) {
            await cleanupSessionStorage();
          }
          handle.stage = 'swept';
          options.onHandle?.({ ...handle, confirmedChunks: [...handle.confirmedChunks] });
        }

        const totalMs = performance.now() - totalStart;
        options.onProgress?.({ phase: 'done', message: 'Proof verified on Solana.', elapsedMs: totalMs });

        const totalTransactions =
          (fundSig ? 1 : 0) +
          (createSig ? 1 : 0) +
          writeSigs.length +
          1 +
          (closeSig ? 1 : 0) +
          (sweepSig ? 1 : 0);

        const uploadProfile: UploadProfile = {
          concurrency,
          confirmMethod: activeWatcher ? 'websocket+poll' : 'poll',
          blockhashFetches: bhCounter.count,
          dispatchMs: Number(totalDispatchMs.toFixed(1)),
          confirmWaitMs: Number(totalConfirmWaitMs.toFixed(1)),
          pollCalls: totalPollCalls,
          wsConfirmed: totalWsConfirmed,
          rebroadcasts: totalRebroadcasts,
          uploadToVerifyConfirmedMs: Number((verifyConfirmedAt - uploadPhaseStart).toFixed(1)),
          uploadToVerifyTotalMs: Number((verifyDoneAt - uploadPhaseStart).toFixed(1)),
        };

        return {
          verified: true,
          signingMode,
          ...(sessionKey ? { sessionAddress: sessionKey.address } : {}),
          ...(feeSponsor ? { sponsorAddress: feeSponsor.address } : {}),
          airId: airIdBytes,
          airIdHex,
          airAddress,
          publicHash,
          publicHashHex,
          proof,
          attempts,
          proofAccount,
          proofSha256Hex,
          ...(parsedReturn ? { returnData: parsedReturn } : {}),
          recordAccount,
          signatures: {
            ...(fundSig ? { fund: fundSig } : {}),
            create: createSig,
            writes: writeSigs,
            verify: verifyConf.signature,
            close: closeSig,
            ...(sweepSig ? { sweep: sweepSig } : {}),
          },
          slot: txDetail.slot,
          computeUnits: txDetail.computeUnitsConsumed,
          rentRefundedLamports,
          ...(sessionFundedLamports !== undefined ? { sessionFundedLamports } : {}),
          ...(sessionSweptLamports !== undefined ? { sessionSweptLamports } : {}),
          handle,
          timings: {
            proveMs: Number(proveMs.toFixed(1)),
            ...(fundMs !== undefined ? { fundMs: Number(fundMs.toFixed(1)) } : {}),
            createMs: Number(createMs.toFixed(1)),
            uploadMs: Number(uploadMs.toFixed(1)),
            readbackMs: Number(readbackMs.toFixed(1)),
            verifyMs: Number(verifyMs.toFixed(1)),
            closeMs: Number(closeMs.toFixed(1)),
            ...(sweepMs !== undefined ? { sweepMs: Number(sweepMs.toFixed(1)) } : {}),
            totalMs: Number(totalMs.toFixed(1)),
          },
          counts: {
            totalTransactions,
            writeChunks: totalChunks,
            uploadedChunks,
            retriedChunks,
            walletPrompts,
          },
          uploadProfile,
        };
      } finally {
        watcher?.close();
        sessionKey?.zeroize();
      }
    },

    async estimate(circuit, proofLengthOverride, options = {}): Promise<CostEstimate> {
      const desc = unwrapCircuit(circuit);
      const pubLen = options.publicInputLength ?? 0;
      const info = await wasm.info(desc, pubLen);
      const proofBytes = proofLengthOverride ?? info.proofBytes;
      const estChunkBytes = computeWriteChunkBytes({
        feePayer: programs.verifier,
        payer: programs.verifier,
        targetAccount: programs.caller,
        uploadProgram: programs.upload,
        seed: 'p00000000000',
        priorityFeeMicroLamports: priorityFee,
      });
      const uploadChunks = Math.ceil(proofBytes / estChunkBytes);
      const descChunks = Math.ceil(desc.length / estChunkBytes);
      const registerTxs = 1 + descChunks + 1 + 1; // create desc + writes + REGISTER_AIR + close desc
      const totalForProveAndVerify = 1 + uploadChunks + 1 + 1; // create + writes + verify + close

      let rentBase = DEFAULT_RENT_BASE;
      let rentPerByte = DEFAULT_RENT_PER_BYTE;
      if (options.fetchRentFromRpc) {
        try {
          const r0 = await rpc.getMinimumBalanceForRentExemption(0);
          const r1 = await rpc.getMinimumBalanceForRentExemption(1);
          rentBase = r0;
          rentPerByte = r1 - r0;
        } catch {
          // Fall back to standard Solana mainnet/devnet rent formula.
        }
      }
      const rentFor = (bytes: number): bigint => rentBase + rentPerByte * BigInt(bytes);

      const airAccountNonRefundable = rentFor(AIR_HEADER_BYTES + desc.length);
      const recordAccountNonRefundable = rentFor(RECORD_BYTES);
      const proofStagingRefundable = rentFor(proofBytes);
      const descriptionStagingRefundable = rentFor(desc.length);

      const verifyLimit = verifyComputeUnitLimit(info.verifyCeiling);
      const priorityFeePerTx = (BigInt(verifyLimit) * priorityFee) / 1_000_000n;
      const feePerTx = LAMPORTS_PER_SIGNATURE + priorityFeePerTx;

      const sessionPlan = computeSessionFunding({
        proofRentLamports: proofStagingRefundable,
        pubRentLamports: 0n,
        rentFloorLamports: rentBase,
        needCreate: true,
        writeCount: uploadChunks,
        closeAfterVerify: true,
        verifyComputeLimit: verifyLimit,
        priorityFeeMicroLamports: priorityFee,
        feeMarginLamports: DEFAULT_SESSION_FEE_MARGIN_LAMPORTS,
      });
      const fundTxFee = LAMPORTS_PER_SIGNATURE + priorityFeeLamports(SMALL_COMPUTE_UNITS, priorityFee);

      // Empirical timing estimates calibrated from single-threaded Chromium benchmarks:
      // fib n=10 (2^23 domain, 2 base cols) ~7.8s; chain n=10 (2^23, 24 base cols) ~12.1s;
      // fib n=12 (2^25 domain, 2 base cols) ~31.5s.
      const domainScale = Math.pow(2, info.logRows + info.logBlowup - 23);
      const colFactor = 1 + Math.max(0, info.baseCols - 2) * 0.025;
      const proveSingleThread = Number((7.8 * domainScale * colFactor).toFixed(1));
      const uploadSec = Number(Math.max(1.5, (uploadChunks / defaultConcurrency) * 0.65).toFixed(1));
      const verifySec = 1.5;

      return {
        airIdHex: info.airId,
        registerStatus: info.register,
        proofBytes,
        descriptionBytes: desc.length,
        transactions: {
          register: registerTxs,
          create: 1,
          uploadChunks,
          verify: 1,
          close: 1,
          totalForProveAndVerify,
        },
        computeUnits: {
          verifyCeiling: info.verifyCeiling,
          verifyLimit,
          writePerChunk: WRITE_COMPUTE_UNITS,
          totalEstimated: info.verifyCeiling + uploadChunks * WRITE_COMPUTE_UNITS + SMALL_COMPUTE_UNITS * 2,
        },
        rentLamports: {
          airAccountNonRefundable,
          recordAccountNonRefundable,
          proofStagingRefundable,
          descriptionStagingRefundable,
          totalRefundable: proofStagingRefundable,
          totalNonRefundable: airAccountNonRefundable + recordAccountNonRefundable,
        },
        feeLamports: {
          perSignature: LAMPORTS_PER_SIGNATURE,
          priorityFeePerTx,
          totalForProveAndVerify: BigInt(totalForProveAndVerify) * feePerTx,
          totalWithRegister: BigInt(totalForProveAndVerify + registerTxs) * feePerTx,
        },
        walletPrompts: {
          sessionMode: 1,
          withBatchSign: 1,
          withoutBatchSign: totalForProveAndVerify,
        },
        sessionFunding: {
          fundingLamports: sessionPlan.fundingLamports,
          rentFloorLamports: sessionPlan.rentFloorLamports,
          feeMarginLamports: sessionPlan.feeMarginLamports,
          estimatedSessionFeesLamports: sessionPlan.estimatedSessionFeesLamports,
          netSpentLamports: fundTxFee + sessionPlan.estimatedSessionFeesLamports,
        },
        expectedSeconds: {
          proveSingleThread,
          upload: uploadSec,
          verify: verifySec,
          total: Number((proveSingleThread + uploadSec + verifySec).toFixed(1)),
        },
      };
    },

    templates: templatesApi,

    demo: {
      circuit(kind, logRows = 10, logBlowup = 13, queries = 21) {
        return wasm.demoCircuit(kind, logRows, logBlowup, queries);
      },
      fibWitness(logRows, a0, b0) {
        return wasm.demoFibWitness(logRows, a0, b0);
      },
      chainWitness(logRows, init) {
        const arr = init instanceof Uint32Array ? init : Uint32Array.from(init);
        return wasm.demoChainWitness(logRows, arr);
      },
    },

    dispose() {
      wasm.dispose();
    },
  };

  return client;
}
