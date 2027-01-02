import { SolmathStarkError, ProveGuardError, mapWasmError } from './errors.js';
import type {
  CircuitInfo,
  CompiledTemplate,
  ExplainReport,
  MerkleProofResult,
  TemplateCostReport,
  TemplateWitnessResult,
  TraceCheckResult,
  WasmOptions,
} from './types.js';

interface RawCompiledTemplate {
  description: Uint8Array;
  airId: Uint8Array;
  airIdHex: string;
  report: string;
}

interface RawTemplateWitness {
  trace: Uint8Array;
  publicInputs: Uint8Array;
  publics: Uint32Array;
}

interface RawWasm {
  default?(moduleOrPath?: unknown): Promise<unknown>;
  version(): string;
  memoryBytes(): number;
  airId(description: Uint8Array): Uint8Array;
  prove(description: Uint8Array, trace: Uint8Array, publicInputs: Uint8Array, seed?: Uint8Array): Uint8Array;
  proveWithAttempts(
    description: Uint8Array,
    trace: Uint8Array,
    publicInputs: Uint8Array,
    seed?: Uint8Array,
  ): { proof: Uint8Array; attempts: number };
  proveWithSeedSource(
    description: Uint8Array,
    trace: Uint8Array,
    publicInputs: Uint8Array,
    nextSeed: () => Uint8Array,
  ): { proof: Uint8Array; attempts: number };
  verify(description: Uint8Array, publicInputs: Uint8Array, proof: Uint8Array): boolean;
  verifyDetailed(description: Uint8Array, publicInputs: Uint8Array, proof: Uint8Array): string;
  check(description: Uint8Array, trace: Uint8Array, publicInputs: Uint8Array): string;
  info(description: Uint8Array, publicLen: number): string;
  demoCircuit(kind: string, logRows: number, logBlowup: number, queries: number): Uint8Array;
  demoFibWitness(logRows: number, a0: number, b0: number): { trace: Uint8Array; publicInputs: Uint8Array };
  demoChainWitness(logRows: number, init: Uint32Array): { trace: Uint8Array; publicInputs: Uint8Array };
  encodeTrace(logRows: number, nBase: number, columns: Uint32Array, c1: Uint32Array): Uint8Array;
  explainProof(description: Uint8Array, publicInputs: Uint8Array, proof: Uint8Array): string;
  explainDescription(description: Uint8Array, registration: boolean): string;
  encodeBytes32(bytes: Uint8Array): Uint32Array;
  packPublicInputs(values: Uint32Array): Uint8Array;
  merkleLeaf(domain: number, secret: Uint32Array): Uint32Array;
  merkleProof(nodeDomain: number, leavesFlat: Uint32Array, depth: number, index: number): string;
  deriveNullifier(nullifierDomain: number, secret: Uint32Array, appId: number): Uint32Array;
  deriveCommitment(commitmentDomain: number, value: number, blinding: Uint32Array): Uint32Array;
  templateAllowlistCompile(
    depth: number,
    secretLen: number,
    boundLen: number,
    leafDomain: number,
    nodeDomain: number,
    masked: boolean,
  ): RawCompiledTemplate;
  templateAllowlistWitness(
    depth: number,
    secretLen: number,
    boundLen: number,
    leafDomain: number,
    nodeDomain: number,
    masked: boolean,
    root: Uint32Array,
    bound: Uint32Array,
    secret: Uint32Array,
    index: bigint,
    siblingsFlat: Uint32Array,
  ): RawTemplateWitness;
  templateClaimCompile(
    depth: number,
    secretLen: number,
    appId: number,
    boundLen: number,
    leafDomain: number,
    nodeDomain: number,
    nullifierDomain: number,
    masked: boolean,
  ): RawCompiledTemplate;
  templateClaimWitness(
    depth: number,
    secretLen: number,
    appId: number,
    boundLen: number,
    leafDomain: number,
    nodeDomain: number,
    nullifierDomain: number,
    masked: boolean,
    root: Uint32Array,
    nullifier: Uint32Array,
    bound: Uint32Array,
    secret: Uint32Array,
    index: bigint,
    siblingsFlat: Uint32Array,
  ): RawTemplateWitness;
  templatePreimageCompile(len: number, boundLen: number, domain: number, masked: boolean): RawCompiledTemplate;
  templatePreimageWitness(
    len: number,
    boundLen: number,
    domain: number,
    masked: boolean,
    digest: Uint32Array,
    bound: Uint32Array,
    preimage: Uint32Array,
  ): RawTemplateWitness;
  templateRangeCheckCompile(
    bits: number,
    blindingLen: number,
    boundLen: number,
    domain: number,
    masked: boolean,
  ): RawCompiledTemplate;
  templateRangeCheckWitness(
    bits: number,
    blindingLen: number,
    boundLen: number,
    domain: number,
    masked: boolean,
    commitment: Uint32Array,
    min: number,
    max: number,
    bound: Uint32Array,
    value: number,
    blinding: Uint32Array,
  ): RawTemplateWitness;
}

function parseCompiledTemplate(raw: RawCompiledTemplate): CompiledTemplate {
  return {
    description: new Uint8Array(raw.description),
    airId: new Uint8Array(raw.airId),
    airIdHex: raw.airIdHex,
    report: JSON.parse(raw.report) as TemplateCostReport,
  };
}

function parseTemplateWitness(raw: RawTemplateWitness): TemplateWitnessResult {
  return {
    trace: new Uint8Array(raw.trace),
    publicInputs: new Uint8Array(raw.publicInputs),
    publics: new Uint32Array(raw.publics),
  };
}

export interface WasmBridge {
  version(): Promise<string>;
  memoryBytes(): Promise<number>;
  airId(description: Uint8Array): Promise<Uint8Array>;
  info(description: Uint8Array, publicLen: number): Promise<CircuitInfo>;
  check(description: Uint8Array, trace: Uint8Array, publicInputs: Uint8Array): Promise<TraceCheckResult>;
  prove(
    description: Uint8Array,
    trace: Uint8Array,
    publicInputs: Uint8Array,
    options?: { seed?: Uint8Array; seedSource?: () => Uint8Array },
  ): Promise<{ proof: Uint8Array; attempts: number; proveMs: number; memoryBytes: number }>;
  verify(description: Uint8Array, publicInputs: Uint8Array, proof: Uint8Array): Promise<boolean>;
  verifyDetailed(
    description: Uint8Array,
    publicInputs: Uint8Array,
    proof: Uint8Array,
  ): Promise<{ ok: boolean; error?: string }>;
  encodeTrace(logRows: number, nBase: number, columns: Uint32Array, c1: Uint32Array): Promise<Uint8Array>;
  demoCircuit(
    kind: 'fib' | 'chain' | 'masked-fib' | 'masked-chain',
    logRows: number,
    logBlowup: number,
    queries: number,
  ): Promise<Uint8Array>;
  demoFibWitness(logRows: number, a0: number, b0: number): Promise<{ trace: Uint8Array; publicInputs: Uint8Array }>;
  demoChainWitness(logRows: number, init: Uint32Array): Promise<{ trace: Uint8Array; publicInputs: Uint8Array }>;
  explainProof(description: Uint8Array, publicInputs: Uint8Array, proof: Uint8Array): Promise<ExplainReport>;
  explainDescription(description: Uint8Array, registration?: boolean): Promise<ExplainReport>;
  encodeBytes32(bytes: Uint8Array): Promise<Uint32Array>;
  packPublicInputs(values: Uint32Array): Promise<Uint8Array>;
  merkleLeaf(domain: number, secret: Uint32Array): Promise<number[]>;
  merkleProof(nodeDomain: number, leavesFlat: Uint32Array, depth: number, index: number): Promise<MerkleProofResult>;
  deriveNullifier(nullifierDomain: number, secret: Uint32Array, appId: number): Promise<number[]>;
  deriveCommitment(commitmentDomain: number, value: number, blinding: Uint32Array): Promise<number[]>;
  templateAllowlistCompile(
    depth: number,
    secretLen: number,
    boundLen: number,
    leafDomain: number,
    nodeDomain: number,
    masked: boolean,
  ): Promise<CompiledTemplate>;
  templateAllowlistWitness(
    depth: number,
    secretLen: number,
    boundLen: number,
    leafDomain: number,
    nodeDomain: number,
    masked: boolean,
    root: Uint32Array,
    bound: Uint32Array,
    secret: Uint32Array,
    index: bigint,
    siblingsFlat: Uint32Array,
  ): Promise<TemplateWitnessResult>;
  templateClaimCompile(
    depth: number,
    secretLen: number,
    appId: number,
    boundLen: number,
    leafDomain: number,
    nodeDomain: number,
    nullifierDomain: number,
    masked: boolean,
  ): Promise<CompiledTemplate>;
  templateClaimWitness(
    depth: number,
    secretLen: number,
    appId: number,
    boundLen: number,
    leafDomain: number,
    nodeDomain: number,
    nullifierDomain: number,
    masked: boolean,
    root: Uint32Array,
    nullifier: Uint32Array,
    bound: Uint32Array,
    secret: Uint32Array,
    index: bigint,
    siblingsFlat: Uint32Array,
  ): Promise<TemplateWitnessResult>;
  templatePreimageCompile(len: number, boundLen: number, domain: number, masked: boolean): Promise<CompiledTemplate>;
  templatePreimageWitness(
    len: number,
    boundLen: number,
    domain: number,
    masked: boolean,
    digest: Uint32Array,
    bound: Uint32Array,
    preimage: Uint32Array,
  ): Promise<TemplateWitnessResult>;
  templateRangeCheckCompile(
    bits: number,
    blindingLen: number,
    boundLen: number,
    domain: number,
    masked: boolean,
  ): Promise<CompiledTemplate>;
  templateRangeCheckWitness(
    bits: number,
    blindingLen: number,
    boundLen: number,
    domain: number,
    masked: boolean,
    commitment: Uint32Array,
    min: number,
    max: number,
    bound: Uint32Array,
    value: number,
    blinding: Uint32Array,
  ): Promise<TemplateWitnessResult>;
  dispose(): void;
}

function isNodeRuntime(): boolean {
  return typeof process !== 'undefined' && Boolean(process.versions?.node);
}

class WorkerWasmBridge implements WasmBridge {
  private worker: Worker | null = null;
  private initPromise: Promise<void> | null = null;
  private nextId = 1;
  private pending = new Map<number, { resolve: (v: unknown) => void; reject: (e: unknown) => void }>();

  constructor(private readonly options: WasmOptions) {}

  private ensureWorker(): Promise<Worker> {
    if (this.worker && this.initPromise) {
      return this.initPromise.then(() => this.worker!);
    }
    const url = this.options.workerUrl ?? new URL('./worker.js', import.meta.url);
    const worker = new Worker(url, { type: 'module' });
    this.worker = worker;

    worker.onmessage = (event: MessageEvent<{ id: number; ok: boolean; result?: unknown; error?: { code?: string; message: string } }>) => {
      const msg = event.data;
      const entry = this.pending.get(msg.id);
      if (!entry) return;
      this.pending.delete(msg.id);
      if (msg.ok) {
        entry.resolve(msg.result);
      } else {
        const err = new Error(msg.error?.message ?? 'Worker execution failed') as Error & { code?: string };
        if (msg.error?.code) err.code = msg.error.code;
        entry.reject(err);
      }
    };

    worker.onerror = (ev) => {
      const err = new Error(ev.message || 'Web Worker error');
      for (const [, p] of this.pending) p.reject(err);
      this.pending.clear();
      this.worker = null;
      this.initPromise = null;
    };

    const wasmJsUrl = this.options.wasmJsUrl ? String(this.options.wasmJsUrl) : undefined;
    const wasmBinaryUrl = this.options.wasmBinaryUrl ? String(this.options.wasmBinaryUrl) : undefined;
    this.initPromise = this.callRaw(worker, { op: 'init', wasmJsUrl, wasmBinaryUrl }).then(() => undefined);
    return this.initPromise.then(() => worker);
  }

  private callRaw<T>(worker: Worker, payload: Record<string, unknown>): Promise<T> {
    const id = this.nextId++;
    return new Promise<T>((resolve, reject) => {
      this.pending.set(id, { resolve: resolve as (v: unknown) => void, reject });
      worker.postMessage({ id, ...payload });
    });
  }

  private async call<T>(payload: Record<string, unknown>, stage: string): Promise<T> {
    try {
      const worker = await this.ensureWorker();
      return await this.callRaw<T>(worker, payload);
    } catch (err) {
      throw mapWasmError(err, stage);
    }
  }

  version(): Promise<string> {
    return this.call<string>({ op: 'version' }, 'wasm');
  }

  memoryBytes(): Promise<number> {
    return this.call<number>({ op: 'memoryBytes' }, 'wasm');
  }

  airId(description: Uint8Array): Promise<Uint8Array> {
    return this.call<Uint8Array>({ op: 'airId', description }, 'circuit');
  }

  async info(description: Uint8Array, publicLen: number): Promise<CircuitInfo> {
    const json = await this.call<string>({ op: 'info', description, publicLen }, 'circuit');
    return JSON.parse(json) as CircuitInfo;
  }

  async check(description: Uint8Array, trace: Uint8Array, publicInputs: Uint8Array): Promise<TraceCheckResult> {
    const json = await this.call<string>({ op: 'check', description, trace, publicInputs }, 'check');
    return JSON.parse(json) as TraceCheckResult;
  }

  async prove(
    description: Uint8Array,
    trace: Uint8Array,
    publicInputs: Uint8Array,
    options?: { seed?: Uint8Array; seedSource?: () => Uint8Array },
  ): Promise<{ proof: Uint8Array; attempts: number; proveMs: number; memoryBytes: number }> {
    if (options?.seed && options?.seedSource) {
      throw new SolmathStarkError('Seed', 'pass at most one of seed or seedSource', { stage: 'prove' });
    }
    if (options?.seedSource) {
      const MAX_ATTEMPTS = 8;
      const seen = new Set<string>();
      const t0 = performance.now();
      for (let attempt = 1; attempt <= MAX_ATTEMPTS; attempt++) {
        const seed = options.seedSource();
        if (!(seed instanceof Uint8Array) || seed.length !== 32) {
          throw new SolmathStarkError('Seed', 'the seed source must return a 32-byte Uint8Array', { stage: 'prove' });
        }
        const key = Array.from(seed).join(',');
        if (seen.has(key)) {
          throw new SolmathStarkError('Prove:Config', 'proving failed (Config)', { stage: 'prove' });
        }
        seen.add(key);
        try {
          const res = await this.call<{ proof: Uint8Array; attempts: number; proveMs: number; memoryBytes: number }>(
            { op: 'prove', description, trace, publicInputs, seed },
            'prove',
          );
          return {
            proof: res.proof,
            attempts: attempt,
            proveMs: performance.now() - t0,
            memoryBytes: res.memoryBytes,
          };
        } catch (err) {
          if (err instanceof ProveGuardError && attempt < MAX_ATTEMPTS) {
            continue;
          }
          if (err instanceof ProveGuardError) {
            throw new ProveGuardError(
              'Prove:Guard',
              `the self-check failed after ${MAX_ATTEMPTS} attempts with fresh seeds`,
              { stage: 'prove', cause: err },
            );
          }
          throw err;
        }
      }
    }
    return this.call({ op: 'prove', description, trace, publicInputs, seed: options?.seed }, 'prove');
  }

  verify(description: Uint8Array, publicInputs: Uint8Array, proof: Uint8Array): Promise<boolean> {
    return this.call<boolean>({ op: 'verify', description, publicInputs, proof }, 'verify-local');
  }

  async verifyDetailed(
    description: Uint8Array,
    publicInputs: Uint8Array,
    proof: Uint8Array,
  ): Promise<{ ok: boolean; error?: string }> {
    const json = await this.call<string>({ op: 'verifyDetailed', description, publicInputs, proof }, 'verify-local');
    return JSON.parse(json) as { ok: boolean; error?: string };
  }

  encodeTrace(logRows: number, nBase: number, columns: Uint32Array, c1: Uint32Array): Promise<Uint8Array> {
    return this.call<Uint8Array>({ op: 'encodeTrace', logRows, nBase, columns, c1 }, 'trace');
  }

  demoCircuit(
    kind: 'fib' | 'chain' | 'masked-fib' | 'masked-chain',
    logRows: number,
    logBlowup: number,
    queries: number,
  ): Promise<Uint8Array> {
    return this.call<Uint8Array>({ op: 'demoCircuit', kind, logRows, logBlowup, queries }, 'demo');
  }

  demoFibWitness(logRows: number, a0: number, b0: number): Promise<{ trace: Uint8Array; publicInputs: Uint8Array }> {
    return this.call({ op: 'demoFibWitness', logRows, a0, b0 }, 'demo');
  }

  demoChainWitness(logRows: number, init: Uint32Array): Promise<{ trace: Uint8Array; publicInputs: Uint8Array }> {
    return this.call({ op: 'demoChainWitness', logRows, init }, 'demo');
  }

  async explainProof(description: Uint8Array, publicInputs: Uint8Array, proof: Uint8Array): Promise<ExplainReport> {
    const json = await this.call<string>({ op: 'explainProof', description, publicInputs, proof }, 'explain');
    return JSON.parse(json) as ExplainReport;
  }

  async explainDescription(description: Uint8Array, registration = true): Promise<ExplainReport> {
    const json = await this.call<string>({ op: 'explainDescription', description, registration }, 'explain');
    return JSON.parse(json) as ExplainReport;
  }

  encodeBytes32(bytes: Uint8Array): Promise<Uint32Array> {
    return this.call<Uint32Array>({ op: 'encodeBytes32', bytes }, 'template');
  }

  packPublicInputs(values: Uint32Array): Promise<Uint8Array> {
    return this.call<Uint8Array>({ op: 'packPublicInputs', values }, 'template');
  }

  async merkleLeaf(domain: number, secret: Uint32Array): Promise<number[]> {
    const res = await this.call<Uint32Array>({ op: 'merkleLeaf', domain, secret }, 'template');
    return Array.from(res);
  }

  async merkleProof(
    nodeDomain: number,
    leavesFlat: Uint32Array,
    depth: number,
    index: number,
  ): Promise<MerkleProofResult> {
    const json = await this.call<string>({ op: 'merkleProof', nodeDomain, leavesFlat, depth, index }, 'template');
    return JSON.parse(json) as MerkleProofResult;
  }

  async deriveNullifier(nullifierDomain: number, secret: Uint32Array, appId: number): Promise<number[]> {
    const res = await this.call<Uint32Array>({ op: 'deriveNullifier', nullifierDomain, secret, appId }, 'template');
    return Array.from(res);
  }

  async deriveCommitment(commitmentDomain: number, value: number, blinding: Uint32Array): Promise<number[]> {
    const res = await this.call<Uint32Array>({ op: 'deriveCommitment', commitmentDomain, value, blinding }, 'template');
    return Array.from(res);
  }

  async templateAllowlistCompile(
    depth: number,
    secretLen: number,
    boundLen: number,
    leafDomain: number,
    nodeDomain: number,
    masked: boolean,
  ): Promise<CompiledTemplate> {
    const raw = await this.call<RawCompiledTemplate>(
      { op: 'templateAllowlistCompile', depth, secretLen, boundLen, leafDomain, nodeDomain, masked },
      'template',
    );
    return parseCompiledTemplate(raw);
  }

  async templateAllowlistWitness(
    depth: number,
    secretLen: number,
    boundLen: number,
    leafDomain: number,
    nodeDomain: number,
    masked: boolean,
    root: Uint32Array,
    bound: Uint32Array,
    secret: Uint32Array,
    index: bigint,
    siblingsFlat: Uint32Array,
  ): Promise<TemplateWitnessResult> {
    const raw = await this.call<RawTemplateWitness>(
      {
        op: 'templateAllowlistWitness',
        depth,
        secretLen,
        boundLen,
        leafDomain,
        nodeDomain,
        masked,
        root,
        bound,
        secret,
        index,
        siblingsFlat,
      },
      'template',
    );
    return parseTemplateWitness(raw);
  }

  async templateClaimCompile(
    depth: number,
    secretLen: number,
    appId: number,
    boundLen: number,
    leafDomain: number,
    nodeDomain: number,
    nullifierDomain: number,
    masked: boolean,
  ): Promise<CompiledTemplate> {
    const raw = await this.call<RawCompiledTemplate>(
      { op: 'templateClaimCompile', depth, secretLen, appId, boundLen, leafDomain, nodeDomain, nullifierDomain, masked },
      'template',
    );
    return parseCompiledTemplate(raw);
  }

  async templateClaimWitness(
    depth: number,
    secretLen: number,
    appId: number,
    boundLen: number,
    leafDomain: number,
    nodeDomain: number,
    nullifierDomain: number,
    masked: boolean,
    root: Uint32Array,
    nullifier: Uint32Array,
    bound: Uint32Array,
    secret: Uint32Array,
    index: bigint,
    siblingsFlat: Uint32Array,
  ): Promise<TemplateWitnessResult> {
    const raw = await this.call<RawTemplateWitness>(
      {
        op: 'templateClaimWitness',
        depth,
        secretLen,
        appId,
        boundLen,
        leafDomain,
        nodeDomain,
        nullifierDomain,
        masked,
        root,
        nullifier,
        bound,
        secret,
        index,
        siblingsFlat,
      },
      'template',
    );
    return parseTemplateWitness(raw);
  }

  async templatePreimageCompile(len: number, boundLen: number, domain: number, masked: boolean): Promise<CompiledTemplate> {
    const raw = await this.call<RawCompiledTemplate>(
      { op: 'templatePreimageCompile', len, boundLen, domain, masked },
      'template',
    );
    return parseCompiledTemplate(raw);
  }

  async templatePreimageWitness(
    len: number,
    boundLen: number,
    domain: number,
    masked: boolean,
    digest: Uint32Array,
    bound: Uint32Array,
    preimage: Uint32Array,
  ): Promise<TemplateWitnessResult> {
    const raw = await this.call<RawTemplateWitness>(
      { op: 'templatePreimageWitness', len, boundLen, domain, masked, digest, bound, preimage },
      'template',
    );
    return parseTemplateWitness(raw);
  }

  async templateRangeCheckCompile(
    bits: number,
    blindingLen: number,
    boundLen: number,
    domain: number,
    masked: boolean,
  ): Promise<CompiledTemplate> {
    const raw = await this.call<RawCompiledTemplate>(
      { op: 'templateRangeCheckCompile', bits, blindingLen, boundLen, domain, masked },
      'template',
    );
    return parseCompiledTemplate(raw);
  }

  async templateRangeCheckWitness(
    bits: number,
    blindingLen: number,
    boundLen: number,
    domain: number,
    masked: boolean,
    commitment: Uint32Array,
    min: number,
    max: number,
    bound: Uint32Array,
    value: number,
    blinding: Uint32Array,
  ): Promise<TemplateWitnessResult> {
    const raw = await this.call<RawTemplateWitness>(
      {
        op: 'templateRangeCheckWitness',
        bits,
        blindingLen,
        boundLen,
        domain,
        masked,
        commitment,
        min,
        max,
        bound,
        value,
        blinding,
      },
      'template',
    );
    return parseTemplateWitness(raw);
  }

  dispose(): void {
    if (this.worker) {
      this.worker.terminate();
      this.worker = null;
      this.initPromise = null;
    }
    this.pending.clear();
  }
}

class DirectWasmBridge implements WasmBridge {
  private modPromise: Promise<RawWasm> | null = null;

  constructor(private readonly options: WasmOptions) {}

  private load(): Promise<RawWasm> {
    if (!this.modPromise) {
      this.modPromise = (async () => {
        if (isNodeRuntime()) {
          const { createRequire } = await import('node:module');
          const req = createRequire(import.meta.url);
          return req('../wasm/node/solmath_stark_wasm.js') as RawWasm;
        }
        const jsUrl = this.options.wasmJsUrl
          ? String(this.options.wasmJsUrl)
          : new URL('../wasm/web/solmath_stark_wasm.js', import.meta.url).href;
        const mod = (await import(/* @vite-ignore */ jsUrl)) as RawWasm;
        if (typeof mod.default === 'function') {
          if (this.options.wasmBinaryUrl) {
            await mod.default({ module_or_path: String(this.options.wasmBinaryUrl) });
          } else {
            await mod.default();
          }
        }
        return mod;
      })();
    }
    return this.modPromise;
  }

  async version(): Promise<string> {
    return (await this.load()).version();
  }

  async memoryBytes(): Promise<number> {
    return (await this.load()).memoryBytes();
  }

  async airId(description: Uint8Array): Promise<Uint8Array> {
    try {
      return new Uint8Array((await this.load()).airId(description));
    } catch (err) {
      throw mapWasmError(err, 'circuit');
    }
  }

  async info(description: Uint8Array, publicLen: number): Promise<CircuitInfo> {
    try {
      return JSON.parse((await this.load()).info(description, publicLen)) as CircuitInfo;
    } catch (err) {
      throw mapWasmError(err, 'circuit');
    }
  }

  async check(description: Uint8Array, trace: Uint8Array, publicInputs: Uint8Array): Promise<TraceCheckResult> {
    try {
      return JSON.parse((await this.load()).check(description, trace, publicInputs)) as TraceCheckResult;
    } catch (err) {
      throw mapWasmError(err, 'check');
    }
  }

  async prove(
    description: Uint8Array,
    trace: Uint8Array,
    publicInputs: Uint8Array,
    options?: { seed?: Uint8Array; seedSource?: () => Uint8Array },
  ): Promise<{ proof: Uint8Array; attempts: number; proveMs: number; memoryBytes: number }> {
    if (options?.seed && options?.seedSource) {
      throw new SolmathStarkError('Seed', 'pass at most one of seed or seedSource', { stage: 'prove' });
    }
    try {
      const mod = await this.load();
      const t0 = performance.now();
      const res = options?.seedSource
        ? mod.proveWithSeedSource(description, trace, publicInputs, options.seedSource)
        : mod.proveWithAttempts(description, trace, publicInputs, options?.seed);
      const proveMs = performance.now() - t0;
      const memoryBytes = mod.memoryBytes();
      return { proof: new Uint8Array(res.proof), attempts: res.attempts, proveMs, memoryBytes };
    } catch (err) {
      throw mapWasmError(err, 'prove');
    }
  }

  async verify(description: Uint8Array, publicInputs: Uint8Array, proof: Uint8Array): Promise<boolean> {
    try {
      return (await this.load()).verify(description, publicInputs, proof);
    } catch (err) {
      throw mapWasmError(err, 'verify-local');
    }
  }

  async verifyDetailed(
    description: Uint8Array,
    publicInputs: Uint8Array,
    proof: Uint8Array,
  ): Promise<{ ok: boolean; error?: string }> {
    try {
      return JSON.parse((await this.load()).verifyDetailed(description, publicInputs, proof)) as {
        ok: boolean;
        error?: string;
      };
    } catch (err) {
      throw mapWasmError(err, 'verify-local');
    }
  }

  async encodeTrace(logRows: number, nBase: number, columns: Uint32Array, c1: Uint32Array): Promise<Uint8Array> {
    try {
      return new Uint8Array((await this.load()).encodeTrace(logRows, nBase, columns, c1));
    } catch (err) {
      throw mapWasmError(err, 'trace');
    }
  }

  async demoCircuit(
    kind: 'fib' | 'chain' | 'masked-fib' | 'masked-chain',
    logRows: number,
    logBlowup: number,
    queries: number,
  ): Promise<Uint8Array> {
    try {
      return new Uint8Array((await this.load()).demoCircuit(kind, logRows, logBlowup, queries));
    } catch (err) {
      throw mapWasmError(err, 'demo');
    }
  }

  async demoFibWitness(logRows: number, a0: number, b0: number): Promise<{ trace: Uint8Array; publicInputs: Uint8Array }> {
    try {
      const res = (await this.load()).demoFibWitness(logRows, a0, b0);
      return { trace: new Uint8Array(res.trace), publicInputs: new Uint8Array(res.publicInputs) };
    } catch (err) {
      throw mapWasmError(err, 'demo');
    }
  }

  async demoChainWitness(logRows: number, init: Uint32Array): Promise<{ trace: Uint8Array; publicInputs: Uint8Array }> {
    try {
      const res = (await this.load()).demoChainWitness(logRows, init);
      return { trace: new Uint8Array(res.trace), publicInputs: new Uint8Array(res.publicInputs) };
    } catch (err) {
      throw mapWasmError(err, 'demo');
    }
  }

  async explainProof(description: Uint8Array, publicInputs: Uint8Array, proof: Uint8Array): Promise<ExplainReport> {
    try {
      return JSON.parse((await this.load()).explainProof(description, publicInputs, proof)) as ExplainReport;
    } catch (err) {
      throw mapWasmError(err, 'explain');
    }
  }

  async explainDescription(description: Uint8Array, registration = true): Promise<ExplainReport> {
    try {
      return JSON.parse((await this.load()).explainDescription(description, registration)) as ExplainReport;
    } catch (err) {
      throw mapWasmError(err, 'explain');
    }
  }

  async encodeBytes32(bytes: Uint8Array): Promise<Uint32Array> {
    try {
      return new Uint32Array((await this.load()).encodeBytes32(bytes));
    } catch (err) {
      throw mapWasmError(err, 'template');
    }
  }

  async packPublicInputs(values: Uint32Array): Promise<Uint8Array> {
    try {
      return new Uint8Array((await this.load()).packPublicInputs(values));
    } catch (err) {
      throw mapWasmError(err, 'template');
    }
  }

  async merkleLeaf(domain: number, secret: Uint32Array): Promise<number[]> {
    try {
      return Array.from((await this.load()).merkleLeaf(domain, secret));
    } catch (err) {
      throw mapWasmError(err, 'template');
    }
  }

  async merkleProof(
    nodeDomain: number,
    leavesFlat: Uint32Array,
    depth: number,
    index: number,
  ): Promise<MerkleProofResult> {
    try {
      return JSON.parse((await this.load()).merkleProof(nodeDomain, leavesFlat, depth, index)) as MerkleProofResult;
    } catch (err) {
      throw mapWasmError(err, 'template');
    }
  }

  async deriveNullifier(nullifierDomain: number, secret: Uint32Array, appId: number): Promise<number[]> {
    try {
      return Array.from((await this.load()).deriveNullifier(nullifierDomain, secret, appId));
    } catch (err) {
      throw mapWasmError(err, 'template');
    }
  }

  async deriveCommitment(commitmentDomain: number, value: number, blinding: Uint32Array): Promise<number[]> {
    try {
      return Array.from((await this.load()).deriveCommitment(commitmentDomain, value, blinding));
    } catch (err) {
      throw mapWasmError(err, 'template');
    }
  }

  async templateAllowlistCompile(
    depth: number,
    secretLen: number,
    boundLen: number,
    leafDomain: number,
    nodeDomain: number,
    masked: boolean,
  ): Promise<CompiledTemplate> {
    try {
      return parseCompiledTemplate(
        (await this.load()).templateAllowlistCompile(depth, secretLen, boundLen, leafDomain, nodeDomain, masked),
      );
    } catch (err) {
      throw mapWasmError(err, 'template');
    }
  }

  async templateAllowlistWitness(
    depth: number,
    secretLen: number,
    boundLen: number,
    leafDomain: number,
    nodeDomain: number,
    masked: boolean,
    root: Uint32Array,
    bound: Uint32Array,
    secret: Uint32Array,
    index: bigint,
    siblingsFlat: Uint32Array,
  ): Promise<TemplateWitnessResult> {
    try {
      return parseTemplateWitness(
        (await this.load()).templateAllowlistWitness(
          depth,
          secretLen,
          boundLen,
          leafDomain,
          nodeDomain,
          masked,
          root,
          bound,
          secret,
          index,
          siblingsFlat,
        ),
      );
    } catch (err) {
      throw mapWasmError(err, 'template');
    }
  }

  async templateClaimCompile(
    depth: number,
    secretLen: number,
    appId: number,
    boundLen: number,
    leafDomain: number,
    nodeDomain: number,
    nullifierDomain: number,
    masked: boolean,
  ): Promise<CompiledTemplate> {
    try {
      return parseCompiledTemplate(
        (await this.load()).templateClaimCompile(
          depth,
          secretLen,
          appId,
          boundLen,
          leafDomain,
          nodeDomain,
          nullifierDomain,
          masked,
        ),
      );
    } catch (err) {
      throw mapWasmError(err, 'template');
    }
  }

  async templateClaimWitness(
    depth: number,
    secretLen: number,
    appId: number,
    boundLen: number,
    leafDomain: number,
    nodeDomain: number,
    nullifierDomain: number,
    masked: boolean,
    root: Uint32Array,
    nullifier: Uint32Array,
    bound: Uint32Array,
    secret: Uint32Array,
    index: bigint,
    siblingsFlat: Uint32Array,
  ): Promise<TemplateWitnessResult> {
    try {
      return parseTemplateWitness(
        (await this.load()).templateClaimWitness(
          depth,
          secretLen,
          appId,
          boundLen,
          leafDomain,
          nodeDomain,
          nullifierDomain,
          masked,
          root,
          nullifier,
          bound,
          secret,
          index,
          siblingsFlat,
        ),
      );
    } catch (err) {
      throw mapWasmError(err, 'template');
    }
  }

  async templatePreimageCompile(len: number, boundLen: number, domain: number, masked: boolean): Promise<CompiledTemplate> {
    try {
      return parseCompiledTemplate((await this.load()).templatePreimageCompile(len, boundLen, domain, masked));
    } catch (err) {
      throw mapWasmError(err, 'template');
    }
  }

  async templatePreimageWitness(
    len: number,
    boundLen: number,
    domain: number,
    masked: boolean,
    digest: Uint32Array,
    bound: Uint32Array,
    preimage: Uint32Array,
  ): Promise<TemplateWitnessResult> {
    try {
      return parseTemplateWitness(
        (await this.load()).templatePreimageWitness(len, boundLen, domain, masked, digest, bound, preimage),
      );
    } catch (err) {
      throw mapWasmError(err, 'template');
    }
  }

  async templateRangeCheckCompile(
    bits: number,
    blindingLen: number,
    boundLen: number,
    domain: number,
    masked: boolean,
  ): Promise<CompiledTemplate> {
    try {
      return parseCompiledTemplate(
        (await this.load()).templateRangeCheckCompile(bits, blindingLen, boundLen, domain, masked),
      );
    } catch (err) {
      throw mapWasmError(err, 'template');
    }
  }

  async templateRangeCheckWitness(
    bits: number,
    blindingLen: number,
    boundLen: number,
    domain: number,
    masked: boolean,
    commitment: Uint32Array,
    min: number,
    max: number,
    bound: Uint32Array,
    value: number,
    blinding: Uint32Array,
  ): Promise<TemplateWitnessResult> {
    try {
      return parseTemplateWitness(
        (await this.load()).templateRangeCheckWitness(
          bits,
          blindingLen,
          boundLen,
          domain,
          masked,
          commitment,
          min,
          max,
          bound,
          value,
          blinding,
        ),
      );
    } catch (err) {
      throw mapWasmError(err, 'template');
    }
  }

  dispose(): void {
    // Nothing to terminate in direct mode.
  }
}

export function createWasmBridge(options: WasmOptions = {}): WasmBridge {
  const useWorker = options.useWorker ?? true;
  if (useWorker && !isNodeRuntime() && typeof Worker !== 'undefined') {
    return new WorkerWasmBridge(options);
  }
  return new DirectWasmBridge(options);
}
