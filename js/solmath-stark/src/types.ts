import type { Address, Instruction } from '@solana/kit';
import type { ProgramIds } from './constants.js';

export type ClusterName = 'devnet' | 'localnet' | 'custom';

export interface ExplainReport {
  ok: boolean;
  stage?: string;
  check?: string;
  rule?: string;
  failed?: string;
  where?: string;
  expected?: string;
  actual?: string;
  cause?: string;
  consistent?: boolean;
  reference?: string;
  referenceError?: string;
  text?: string;
  suggestions?: string[];
  details?: string[];
  raw?: unknown;
}

export interface DiagnosticsProvider {
  explainProof?(description: Uint8Array, publicInputs: Uint8Array, proof: Uint8Array): Promise<ExplainReport> | ExplainReport;
  explainDescription?(description: Uint8Array, registration?: boolean): Promise<ExplainReport> | ExplainReport;
}

export interface FeeSponsorContext {
  kind: 'fund' | 'create' | 'write' | 'verify' | 'close' | 'sweep' | 'register' | 'batch';
  airIdHex: string;
  userAddress: Address;
  sessionAddress?: Address;
}

/**
 * Pluggable fee-sponsor interface for gasless / sponsored proof verification.
 *
 * In `'session'` mode, the sponsor funds the ephemeral session key (receiving the swept
 * refundable staging rent and unused fee margin back after close) and pays transaction fees.
 * In `'wallet-batch'` mode, the sponsor acts as transaction `feePayer` and co-signs each
 * transaction alongside the user's signer.
 */
export interface FeeSponsor {
  readonly address: Address;
  sponsorTransaction(txBytes: Uint8Array, context: FeeSponsorContext): Promise<Uint8Array>;
  sponsorAllTransactions?(
    txBytesList: readonly Uint8Array[],
    context: FeeSponsorContext,
  ): Promise<Uint8Array[]>;
}

export interface TemplateCostReport {
  rows: number;
  columns: number;
  circuitColumns: number;
  columnLimit: number;
  lanes: number;
  instructions: number;
  registers: number;
  sumcheckDegree: number;
  logRows: number;
  logBlowup: number;
  queries: number;
  oodPoints: number;
  securityBits: number;
  masked: boolean;
  interpreterCeilingCu: number;
  verifyCeilingCu: number;
  estimatedVerifyCu: number;
  proofBytes: number;
  descriptionBytes: number;
  proofUploadTxs: number;
  descriptionUploadTxs: number;
  registerInstructions: number;
  fitsOneTransaction: boolean;
  refusal?: string;
}

export interface CompiledTemplate {
  description: Uint8Array;
  airId: Uint8Array;
  airIdHex: string;
  report: TemplateCostReport;
}

export interface TemplateWitnessResult {
  trace: Uint8Array;
  publicInputs: Uint8Array;
  publics: Uint32Array;
}

export interface MerkleProofResult {
  root: number[];
  siblings: number[][];
}

export interface AllowlistTemplateConfig {
  depth?: number;
  secretLen?: number;
  /** Number of public M31 elements for the optional bound payload (default: `9`; `0` to omit). */
  boundLen?: number;
  leafDomain?: number;
  nodeDomain?: number;
  /** Prefix witness masking (`FLAG_PREFIX`, default: `true`). */
  masked?: boolean;
}

export interface AllowlistWitnessInput {
  secret: readonly number[];
  index: number | bigint;
  /** Explicit Merkle root (required unless `leaves` is given). */
  root?: readonly number[];
  /** Explicit sibling digests (required unless `leaves` is given). */
  siblings?: ReadonlyArray<readonly number[]>;
  /** Full list of 10-element leaf digests; when given, `root` and `siblings` are derived automatically. */
  leaves?: ReadonlyArray<readonly number[]>;
  /** Bound payload as M31 elements (default: zeros of `boundLen`, or encoded from `boundBytes`). */
  bound?: readonly number[];
  /** Optional 32-byte payload (e.g. Solana address) automatically encoded to 9 M31 elements. */
  boundBytes?: Uint8Array;
}

export interface ClaimTemplateConfig {
  depth?: number;
  secretLen?: number;
  appId?: number;
  boundLen?: number;
  leafDomain?: number;
  nodeDomain?: number;
  nullifierDomain?: number;
  /** Prefix witness masking (`FLAG_PREFIX`, default: `true`). */
  masked?: boolean;
}

export interface ClaimWitnessInput {
  secret: readonly number[];
  index: number | bigint;
  root?: readonly number[];
  siblings?: ReadonlyArray<readonly number[]>;
  leaves?: ReadonlyArray<readonly number[]>;
  /** Optional explicit 10-element nullifier (derived from `secret` + `appId` if omitted). */
  nullifier?: readonly number[];
  /** Bound payload as M31 elements (default: zeros of `boundLen`, or encoded from `boundBytes`). */
  bound?: readonly number[];
  /** Optional 32-byte payload (e.g. Solana address) automatically encoded to 9 M31 elements. */
  boundBytes?: Uint8Array;
}

export interface PreimageTemplateConfig {
  len?: number;
  /** Number of public M31 elements for the optional bound payload (default: `9`; `0` to omit). */
  boundLen?: number;
  domain?: number;
  /** Prefix witness masking (`FLAG_PREFIX`, default: `true`). */
  masked?: boolean;
}

export interface PreimageWitnessInput {
  preimage: readonly number[];
  /** Optional explicit 10-element digest (derived from `preimage` if omitted). */
  digest?: readonly number[];
  /** Bound payload as M31 elements (default: zeros of `boundLen`, or encoded from `boundBytes`). */
  bound?: readonly number[];
  /** Optional 32-byte payload (e.g. Solana address) automatically encoded to 9 M31 elements. */
  boundBytes?: Uint8Array;
}

export interface RangeCheckTemplateConfig {
  bits?: number;
  blindingLen?: number;
  /** Number of public M31 elements for the optional bound payload (default: `9`; `0` to omit). */
  boundLen?: number;
  domain?: number;
  /** Prefix witness masking (`FLAG_PREFIX`, default: `true`). */
  masked?: boolean;
}

export interface RangeCheckWitnessInput {
  value: number;
  blinding: readonly number[];
  min: number;
  max: number;
  /** Optional explicit 10-element commitment (derived from `value` + `blinding` if omitted). */
  commitment?: readonly number[];
  /** Bound payload as M31 elements (default: zeros of `boundLen`, or encoded from `boundBytes`). */
  bound?: readonly number[];
  /** Optional 32-byte payload (e.g. Solana address) automatically encoded to 9 M31 elements. */
  boundBytes?: Uint8Array;
}

export interface TemplatesApi {
  encodeBytes32(bytes: Uint8Array): Promise<Uint32Array>;
  packPublicInputs(values: readonly number[] | Uint32Array): Promise<Uint8Array>;
  merkleLeaf(secret: readonly number[], leafDomain?: number): Promise<number[]>;
  merkleProof(
    leaves: ReadonlyArray<readonly number[]>,
    depth: number,
    index: number,
    nodeDomain?: number,
  ): Promise<MerkleProofResult>;
  deriveNullifier(secret: readonly number[], appId?: number, nullifierDomain?: number): Promise<number[]>;
  deriveCommitment(value: number, blinding: readonly number[], commitmentDomain?: number): Promise<number[]>;
  allowlist: {
    compile(config?: AllowlistTemplateConfig): Promise<CompiledTemplate>;
    witness(
      config: AllowlistTemplateConfig | undefined,
      input: AllowlistWitnessInput,
    ): Promise<TemplateWitnessResult & { root: number[]; bound: number[] }>;
  };
  claim: {
    compile(config?: ClaimTemplateConfig): Promise<CompiledTemplate>;
    witness(
      config: ClaimTemplateConfig | undefined,
      input: ClaimWitnessInput,
    ): Promise<TemplateWitnessResult & { root: number[]; nullifier: number[]; bound: number[] }>;
  };
  preimage: {
    compile(config?: PreimageTemplateConfig): Promise<CompiledTemplate>;
    witness(
      config: PreimageTemplateConfig | undefined,
      input: PreimageWitnessInput,
    ): Promise<TemplateWitnessResult & { digest: number[]; bound: number[] }>;
  };
  rangeCheck: {
    compile(config?: RangeCheckTemplateConfig): Promise<CompiledTemplate>;
    witness(
      config: RangeCheckTemplateConfig | undefined,
      input: RangeCheckWitnessInput,
    ): Promise<TemplateWitnessResult & { commitment: number[]; bound: number[] }>;
  };
}

export interface WasmOptions {
  /** Use Web Worker in browser environments (default: true). */
  useWorker?: boolean;
  /** Custom URL for the module Web Worker script (browser only). */
  workerUrl?: string | URL;
  /** Custom URL for the wasm-bindgen web JS glue (browser only). */
  wasmJsUrl?: string | URL;
  /** Custom URL or bytes for the .wasm binary. */
  wasmBinaryUrl?: string | URL;
}

export interface RpcLike {
  getLatestBlockhash(): Promise<{ blockhash: string; lastValidBlockHeight: bigint }>;
  getAccountInfo(address: Address, commitment?: Commitment): Promise<{
    data: Uint8Array;
    owner: Address;
    lamports: bigint;
    executable: boolean;
  } | null>;
  getMinimumBalanceForRentExemption(dataLength: number): Promise<bigint>;
  simulateTransaction(txBase64: string): Promise<{
    err: unknown;
    logs: string[];
    unitsConsumed?: bigint;
    returnData?: { programId: string; data: Uint8Array } | null;
  }>;
  sendTransaction(txBase64: string, options?: { skipPreflight?: boolean; maxRetries?: number }): Promise<string>;
  getSignatureStatuses(
    signatures: string[],
    options?: { searchTransactionHistory?: boolean },
  ): Promise<Array<{
    slot: bigint;
    confirmations: number | null;
    err: unknown;
    confirmationStatus: 'processed' | 'confirmed' | 'finalized' | null;
  } | null>>;
  getTransaction(signature: string, commitment?: Commitment): Promise<{
    slot: bigint;
    err: unknown;
    fee: bigint;
    computeUnitsConsumed?: bigint;
    logs: string[];
    returnData?: { programId: string; data: Uint8Array } | null;
  } | null>;
  getBlockHeight?(commitment?: Commitment): Promise<bigint>;
  getBalance?(address: Address, commitment?: Commitment): Promise<bigint>;
}

export type Commitment = 'processed' | 'confirmed' | 'finalized';

/**
 * Transaction signing mode for `proveAndVerify`:
 * - `'session'` (default): generates an ephemeral Ed25519 session key in memory, asks the
 *   user wallet for ONE funding transaction (works with 1 approval on EVERY wallet), signs
 *   create + chunk writes + verify + close in memory, and sweeps all remaining lamports
 *   (including refunded staging rent) back to the user wallet.
 * - `'wallet-batch'`: signs all transactions directly with the user's wallet (1 prompt on
 *   wallets supporting multi-transaction signing, N prompts otherwise).
 */
export type SigningMode = 'session' | 'wallet-batch';

/**
 * How an ephemeral session key is protected across page reloads for fund recovery:
 * - `'auto'` (default): uses IndexedDB non-extractable AES-256-GCM key in browsers (0 extra
 *   prompts), or in-memory AES-256-GCM protector when IndexedDB is unavailable.
 * - `'indexeddb'`: requires browser IndexedDB non-extractable AES-256-GCM key (0 extra prompts).
 * - `'wallet-signature'`: derives an AES-256-GCM key from `SHA-256(signer.signMessage(...))`.
 * - `'none'`: keeps session key purely in memory (no persistence across page reload).
 */
export type SessionRecoveryMode = 'auto' | 'indexeddb' | 'wallet-signature' | 'none';

export interface EncryptedSessionEnvelope {
  version: 1;
  kdf: 'indexeddb-aes-gcm' | 'wallet-signature-aes-gcm' | 'ephemeral-aes-gcm' | 'custom-aes-gcm';
  ivBase64: string;
  ciphertextBase64: string;
  keyId: string;
}

/**
 * Public metadata + AES-256-GCM encrypted session seed persisted across page reloads.
 * Never contains plaintext private key material.
 */
export interface PersistedSessionRecord {
  version: 1;
  sessionAddress: Address;
  ownerAddress: Address;
  airIdHex: string;
  proofSeed: string;
  proofAccount: Address;
  proofLength: number;
  proofSha256Hex: string;
  pubStageSeed?: string;
  pubStageAccount?: Address;
  createdAt: number;
  envelope: EncryptedSessionEnvelope;
}

export interface SessionStore {
  save(record: PersistedSessionRecord): Promise<void> | void;
  load(sessionAddress: Address): Promise<PersistedSessionRecord | null> | PersistedSessionRecord | null;
  list(ownerAddress?: Address): Promise<PersistedSessionRecord[]> | PersistedSessionRecord[];
  delete(sessionAddress: Address): Promise<void> | void;
}

export interface SessionKeyProtector {
  readonly kdf: EncryptedSessionEnvelope['kdf'];
  wrap(
    seed: Uint8Array,
    context: { ownerAddress: Address; sessionAddress: Address },
  ): Promise<EncryptedSessionEnvelope>;
  unwrap(
    envelope: EncryptedSessionEnvelope,
    context: { ownerAddress: Address; sessionAddress: Address },
  ): Promise<Uint8Array>;
  cleanup?(keyId: string): Promise<void>;
}

export interface RecoverSessionOptions {
  /** Owner wallet signer (used for `wallet-signature` recovery and destination verification). */
  signer?: SolmathSigner;
  /** Explicit owner destination address (defaults to `signer.address` or `record.ownerAddress`). */
  destination?: Address;
  /** Override session store (defaults to client config). */
  sessionStore?: SessionStore;
  /** Override session key protector (defaults to client config / envelope KDF). */
  sessionKeyProtector?: SessionKeyProtector;
  /** Poll interval in ms (default: 250). */
  pollIntervalMs?: number;
}

export interface RecoverSessionResult {
  sessionAddress: Address;
  ownerAddress: Address;
  closedAccounts: Address[];
  closeSignatures: string[];
  sweepSignature?: string;
  recoveredLamports: bigint;
  remainingSessionLamports: bigint;
}

export interface SolmathStarkConfig {
  /** RPC endpoint URL or a custom RpcLike implementation (e.g. for proxies or tests). */
  rpc: string | RpcLike;
  /** Target cluster. Devnet uses the published devnet program IDs; localnet/custom require `programs`. */
  cluster: ClusterName;
  /** Override program IDs (required for `localnet` and `custom`). */
  programs?: Partial<ProgramIds>;
  /** Default confirmation commitment (default: 'confirmed'). */
  commitment?: Commitment;
  /** Default signing mode for `proveAndVerify` (default: 'session'). */
  signingMode?: SigningMode;
  /** Default session key recovery strategy (default: 'auto'). */
  sessionRecoveryMode?: SessionRecoveryMode;
  /** Custom persistence backend for encrypted session records. */
  sessionStore?: SessionStore;
  /** Custom key protector for encrypting/decrypting persisted session seeds. */
  sessionKeyProtector?: SessionKeyProtector;
  /** Optional explicit WebSocket endpoint for `signatureSubscribe` (defaults to deriving wss:// from `rpc`). */
  wsUrl?: string;
  /** Use WebSocket `signatureSubscribe` alongside batched `getSignatureStatuses` polling (default: true). */
  useWebSocket?: boolean;
  /** Default concurrency for parallel chunk uploads (default: 16). */
  concurrency?: number;
  /** Priority fee in micro-lamports per compute unit (default: 0). */
  priorityFeeMicroLamports?: bigint;
  /** WebAssembly loading and Web Worker configuration. */
  wasm?: WasmOptions;
  /** Optional diagnostics provider (defaults to built-in `solmath-stark-explain` WASM bindings). */
  diagnostics?: DiagnosticsProvider;
  /** Optional pluggable fee sponsor for gasless / sponsored `proveAndVerify` flows. */
  feeSponsor?: FeeSponsor;
}

/**
 * Unified signer interface supported by both Wallet Standard browser wallets
 * and plain keypair signers in Node/tests.
 */
export interface SolmathSigner {
  readonly address: Address;
  /** True if the signer can sign multiple transactions in one user prompt. */
  readonly supportsBatchSign: boolean;
  /** Signs a single serialized wire transaction, returning the signed wire transaction bytes. */
  signTransaction(txBytes: Uint8Array): Promise<Uint8Array>;
  /** Signs multiple serialized wire transactions in one approval prompt, if supported. */
  signAllTransactions?(txBytesList: readonly Uint8Array[]): Promise<Uint8Array[]>;
  /** Signs an arbitrary off-chain message (used for optional `wallet-signature` session recovery). */
  signMessage?(message: Uint8Array): Promise<Uint8Array>;
}

/** Raw AIR description bytes or an object wrapping them. */
export type CircuitInput = Uint8Array | { description: Uint8Array };

/** Encoded `ASTRACE1` trace bytes or raw M31 column arrays. */
export type WitnessInput =
  | Uint8Array
  | {
      logRows: number;
      baseColumns: ReadonlyArray<Uint32Array | readonly number[]>;
      c1ExtColumns?: ReadonlyArray<Uint32Array | readonly number[]>;
    };

export interface CircuitInfo {
  airId: string;
  descriptionBytes: number;
  logRows: number;
  logBlowup: number;
  queries: number;
  baseCols: number;
  c1ExtCols: number;
  c2ExtCols: number;
  zk: boolean;
  masked?: boolean;
  degree: number;
  evalCeiling: number;
  proofBytes: number;
  register: string;
  verifyCeiling: number;
}

export interface TraceCheckResult {
  ok: boolean;
  code?: string;
  row?: number;
  constraint?: number;
  sumMismatch?: boolean;
  message?: string;
}

export interface ProgressEvent {
  phase:
    | 'checking'
    | 'proving'
    | 'verifying-local'
    | 'preparing'
    | 'signing'
    | 'funding'
    | 'creating-account'
    | 'uploading'
    | 'verifying-upload'
    | 'verifying-onchain'
    | 'closing'
    | 'sweeping'
    | 'done';
  message: string;
  completed?: number;
  total?: number;
  elapsedMs?: number;
}

export interface ProveOptions {
  /**
   * Optional 32-byte deterministic seed (never reuse across unlinkable proofs).
   * Makes one attempt; if the masked rank self-check fails, throws `ProveGuardError`
   * ("the self-check failed for this seed; call again with a fresh seed").
   */
  seed?: Uint8Array;
  /**
   * Optional source of independent fresh 32-byte seeds (one per attempt, up to 8 on `Prove:Guard`).
   * Omit both `seed` and `seedSource` in normal use to draw fresh seeds via `crypto.getRandomValues`.
   */
  seedSource?: () => Uint8Array;
  /** Run fast constraint check before full proving (default: true). */
  checkFirst?: boolean;
  /** Progress callback. */
  onProgress?: (event: ProgressEvent) => void;
}

export interface ProveStats {
  proof: Uint8Array;
  /** Number of independent proving attempts (`1..=8`). Local diagnostic; do not publish alongside the proof. */
  attempts: number;
  airId: Uint8Array;
  airIdHex: string;
  proofSha256: Uint8Array;
  proofSha256Hex: string;
  /** Local proving wall time (ms). Not part of the proof; do not publish alongside it. */
  proveMs: number;
  verifyLocalMs: number;
  memoryBytes: number;
}

export interface CustomCallerContext {
  programs: ProgramIds;
  airId: Uint8Array;
  airIdHex: string;
  airAccount: Address;
  proofAccount: Address;
  publicInputs: Uint8Array;
  publicHash: Uint8Array;
  publicHashHex: string;
  publicAccount?: Address;
  payer: Address;
  userAddress: Address;
  verifyCeiling: number;
  verifyInstruction: Instruction;
}

export interface CustomCallerMode {
  mode: 'custom';
  /**
   * Build the application's own instruction(s) consuming the verified proof (for example a CPI
   * into `ctx.programs.verifier` or a composed instruction alongside `ctx.verifyInstruction`).
   * The SDK prepends the compute-budget instructions automatically.
   */
  buildInstruction: (
    ctx: CustomCallerContext,
  ) => Promise<Instruction | readonly Instruction[]> | Instruction | readonly Instruction[];
  /** Stage `publicInputs` into a temporary upload account before calling `buildInstruction` (default: false). */
  stagePublicInputs?: boolean;
  /** Authenticate the `ASPISVFY` verifier return data on the transaction (default: true). */
  expectReturnData?: boolean;
  /** Extra compute-unit allowance above `verifyCeiling` (default: `CALLER_ALLOWANCE_CU` = 10,000). */
  extraComputeUnits?: number;
}

export type CallerMode =
  | 'example'
  | 'direct'
  | {
      mode: 'example';
      /** Use SOURCE_INLINE (2) for non-12-byte inline public inputs (requires updated caller). */
      allowInlineSource?: boolean;
      /** Force staging public inputs into an upload account (SOURCE_ACCOUNT = 1). */
      stagePublicInputs?: boolean;
    }
  | CustomCallerMode;

export interface UploadHandle {
  version: 1;
  airIdHex: string;
  airAddress: Address;
  /** Fee payer for staging/upload transactions (session address in `'session'` mode, user address in `'wallet-batch'` mode). */
  payer: Address;
  /** Signing mode that created this upload handle. */
  signingMode?: SigningMode;
  /** User wallet address that funded and owns the session (present in `'session'` mode). */
  ownerAddress?: Address;
  /** Ephemeral session key public address (present in `'session'` mode; never contains secret material). */
  sessionAddress?: Address;
  seed: string;
  proofAccount: Address;
  proofLength: number;
  proofSha256Hex: string;
  totalChunks: number;
  confirmedChunks: number[];
  stage: 'created' | 'uploading' | 'uploaded' | 'verified' | 'closed' | 'swept';
}

export interface RegisterResult {
  airId: Uint8Array;
  airIdHex: string;
  airAddress: Address;
  verifyCeiling: number;
  alreadyRegistered: boolean;
  signatures: string[];
  walletPrompts: number;
}

export interface ProveAndVerifyOptions {
  circuit: CircuitInput;
  /** Trace bytes or column arrays. Optional when `proof` is provided (e.g. resuming). */
  inputs?: WitnessInput;
  /** Already-generated proof bytes (skips proving when provided, e.g. on reload-and-resume). */
  proof?: Uint8Array;
  publicInputs: Uint8Array;
  signer: SolmathSigner;
  /** How verification is invoked on chain: `'example'` (default), `'direct'`, or `{ mode: 'custom', buildInstruction }`. */
  caller?: CallerMode;
  /** Optional per-call fee sponsor overriding `config.feeSponsor`. */
  feeSponsor?: FeeSponsor;
  /**
   * Signing mode: `'session'` (default, 1 wallet approval on EVERY wallet) or `'wallet-batch'`.
   */
  signingMode?: SigningMode;
  /**
   * Retry fee margin funded into the session account (default: `100_000n` lamports = 0.0001 SOL).
   * Unused margin is swept back to the user's wallet.
   */
  sessionFeeMarginLamports?: bigint;
  /** Override session recovery strategy for this call. */
  sessionRecovery?: SessionRecoveryMode;
  /** Override session persistence store for this call. */
  sessionStore?: SessionStore;
  /** Override session key protector for this call. */
  sessionKeyProtector?: SessionKeyProtector;
  /**
   * If true, close staging accounts and sweep remaining session funds back immediately
   * even on resumable upload errors (default: false on upload errors so reload-resume works;
   * non-resumable failures like tamper or verify rejection always close and sweep).
   */
  sweepOnFailure?: boolean;
  /** Optional resume handle from an interrupted run (also re-derivable from chain). */
  resume?: UploadHandle;
  /** Called as soon as the upload handle is created or updated (persist to localStorage for reload-resume). */
  onHandle?: (handle: UploadHandle) => void;
  onProgress?: (event: ProgressEvent) => void;
  /**
   * Deterministic 32-byte proving seed (one attempt; for tests/reproducibility; omit in production).
   */
  seed?: Uint8Array;
  /**
   * Optional source of independent fresh 32-byte seeds (one per attempt, up to 8 on `Prove:Guard`).
   * Omit both `seed` and `seedSource` in production to draw fresh seeds via `crypto.getRandomValues`.
   */
  seedSource?: () => Uint8Array;
  /** Bounded upload concurrency (defaults to client config, 16). */
  concurrency?: number;
  /** Maximum upload retry rounds (default: 4). */
  maxRounds?: number;
  /** Maximum milliseconds to wait for one batch of chunks to confirm before retrying (default: 20_000). */
  roundTimeoutMs?: number;
  /** Poll interval for signature statuses in ms (default: 150). */
  pollIntervalMs?: number;
  /** Rebroadcast interval for unconfirmed chunks in ms (default: 1000). */
  rebroadcastIntervalMs?: number;
  /**
   * Simulate verify transaction before sending. Defaults to `false` when local WASM
   * verification and on-chain byte read-back already passed (saves ~250-450 ms on devnet),
   * and `true` otherwise.
   */
  simulate?: boolean;
  /** Close staging account and refund rent after verify (default: true). */
  closeAfterVerify?: boolean;
  /** Read back and byte-verify staging account before sending verify (default: true). */
  verifyReadback?: boolean;
  /** Automatically register the circuit if not yet registered (default: false). */
  autoRegister?: boolean;
}

export interface VerifiedReturnData {
  programId: Address;
  magic: string;
  airIdHex: string;
  publicHashHex: string;
  verdict: number;
  raw: Uint8Array;
}

export interface UploadProfile {
  concurrency: number;
  confirmMethod: 'websocket+poll' | 'poll';
  blockhashFetches: number;
  dispatchMs: number;
  confirmWaitMs: number;
  pollCalls: number;
  wsConfirmed: number;
  rebroadcasts: number;
  /** Wall time from start of staging create through confirmed VERIFY transaction (before getTransaction/close). */
  uploadToVerifyConfirmedMs: number;
  /** Wall time from start of staging create through VERIFY + return-data authentication (before close/sweep). */
  uploadToVerifyTotalMs: number;
}

export interface ProveAndVerifyResult {
  verified: true;
  signingMode: SigningMode;
  sessionAddress?: Address;
  sponsorAddress?: Address;
  airId: Uint8Array;
  airIdHex: string;
  airAddress: Address;
  publicHash: Uint8Array;
  publicHashHex: string;
  proof: Uint8Array;
  /** Number of independent proving attempts (`1..=8`, or `0` when reusing a pre-built `proof`). Local diagnostic; do not publish alongside the proof. */
  attempts: number;
  proofAccount: Address;
  proofSha256Hex: string;
  returnData?: VerifiedReturnData;
  recordAccount?: Address;
  signatures: {
    fund?: string;
    create?: string;
    writes: string[];
    verify: string;
    close?: string;
    sweep?: string;
  };
  slot: bigint;
  computeUnits?: bigint;
  rentRefundedLamports: bigint;
  sessionFundedLamports?: bigint;
  sessionSweptLamports?: bigint;
  handle: UploadHandle;
  timings: {
    proveMs: number;
    fundMs?: number;
    createMs: number;
    uploadMs: number;
    readbackMs: number;
    verifyMs: number;
    closeMs: number;
    sweepMs?: number;
    totalMs: number;
  };
  counts: {
    totalTransactions: number;
    writeChunks: number;
    uploadedChunks: number;
    retriedChunks: number;
    walletPrompts: number;
  };
  uploadProfile?: UploadProfile;
}

export interface CostEstimate {
  airIdHex: string;
  registerStatus: string;
  proofBytes: number;
  descriptionBytes: number;
  transactions: {
    register: number;
    create: number;
    uploadChunks: number;
    verify: number;
    close: number;
    totalForProveAndVerify: number;
  };
  computeUnits: {
    verifyCeiling: number;
    verifyLimit: number;
    writePerChunk: number;
    totalEstimated: number;
  };
  rentLamports: {
    airAccountNonRefundable: bigint;
    recordAccountNonRefundable: bigint;
    proofStagingRefundable: bigint;
    descriptionStagingRefundable: bigint;
    totalRefundable: bigint;
    totalNonRefundable: bigint;
  };
  feeLamports: {
    perSignature: bigint;
    priorityFeePerTx: bigint;
    totalForProveAndVerify: bigint;
    totalWithRegister: bigint;
  };
  walletPrompts: {
    sessionMode: number;
    withBatchSign: number;
    withoutBatchSign: number;
  };
  sessionFunding?: {
    fundingLamports: bigint;
    rentFloorLamports: bigint;
    feeMarginLamports: bigint;
    estimatedSessionFeesLamports: bigint;
    netSpentLamports: bigint;
  };
  expectedSeconds: {
    proveSingleThread: number;
    upload: number;
    verify: number;
    total: number;
  };
}

export interface VerifyInstructionParams {
  airId: Uint8Array | string;
  proofAccount: Address;
  publicInputs: Uint8Array;
  programs?: Partial<ProgramIds>;
}

export interface BuiltVerifyInstructions {
  airAddress: Address;
  verifyInstruction: Instruction;
  computeBudgetInstructions: Instruction[];
}
