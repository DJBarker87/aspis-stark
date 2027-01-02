/// <reference lib="webworker" />

interface WasmExports {
  default(moduleOrPath?: unknown): Promise<unknown>;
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
  ): { description: Uint8Array; airId: Uint8Array; airIdHex: string; report: string };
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
  ): { trace: Uint8Array; publicInputs: Uint8Array; publics: Uint32Array };
  templateClaimCompile(
    depth: number,
    secretLen: number,
    appId: number,
    boundLen: number,
    leafDomain: number,
    nodeDomain: number,
    nullifierDomain: number,
    masked: boolean,
  ): { description: Uint8Array; airId: Uint8Array; airIdHex: string; report: string };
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
  ): { trace: Uint8Array; publicInputs: Uint8Array; publics: Uint32Array };
  templatePreimageCompile(
    len: number,
    boundLen: number,
    domain: number,
    masked: boolean,
  ): { description: Uint8Array; airId: Uint8Array; airIdHex: string; report: string };
  templatePreimageWitness(
    len: number,
    boundLen: number,
    domain: number,
    masked: boolean,
    digest: Uint32Array,
    bound: Uint32Array,
    preimage: Uint32Array,
  ): { trace: Uint8Array; publicInputs: Uint8Array; publics: Uint32Array };
  templateRangeCheckCompile(
    bits: number,
    blindingLen: number,
    boundLen: number,
    domain: number,
    masked: boolean,
  ): { description: Uint8Array; airId: Uint8Array; airIdHex: string; report: string };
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
  ): { trace: Uint8Array; publicInputs: Uint8Array; publics: Uint32Array };
}

type WorkerRequest =
  | { id: number; op: 'init'; wasmJsUrl?: string; wasmBinaryUrl?: string }
  | { id: number; op: 'version' }
  | { id: number; op: 'memoryBytes' }
  | { id: number; op: 'airId'; description: Uint8Array }
  | { id: number; op: 'info'; description: Uint8Array; publicLen: number }
  | { id: number; op: 'check'; description: Uint8Array; trace: Uint8Array; publicInputs: Uint8Array }
  | { id: number; op: 'prove'; description: Uint8Array; trace: Uint8Array; publicInputs: Uint8Array; seed?: Uint8Array }
  | { id: number; op: 'verify'; description: Uint8Array; publicInputs: Uint8Array; proof: Uint8Array }
  | { id: number; op: 'verifyDetailed'; description: Uint8Array; publicInputs: Uint8Array; proof: Uint8Array }
  | { id: number; op: 'encodeTrace'; logRows: number; nBase: number; columns: Uint32Array; c1: Uint32Array }
  | { id: number; op: 'demoCircuit'; kind: string; logRows: number; logBlowup: number; queries: number }
  | { id: number; op: 'demoFibWitness'; logRows: number; a0: number; b0: number }
  | { id: number; op: 'demoChainWitness'; logRows: number; init: Uint32Array }
  | { id: number; op: 'explainProof'; description: Uint8Array; publicInputs: Uint8Array; proof: Uint8Array }
  | { id: number; op: 'explainDescription'; description: Uint8Array; registration: boolean }
  | { id: number; op: 'encodeBytes32'; bytes: Uint8Array }
  | { id: number; op: 'packPublicInputs'; values: Uint32Array }
  | { id: number; op: 'merkleLeaf'; domain: number; secret: Uint32Array }
  | { id: number; op: 'merkleProof'; nodeDomain: number; leavesFlat: Uint32Array; depth: number; index: number }
  | { id: number; op: 'deriveNullifier'; nullifierDomain: number; secret: Uint32Array; appId: number }
  | { id: number; op: 'deriveCommitment'; commitmentDomain: number; value: number; blinding: Uint32Array }
  | {
      id: number;
      op: 'templateAllowlistCompile';
      depth: number;
      secretLen: number;
      boundLen: number;
      leafDomain: number;
      nodeDomain: number;
      masked: boolean;
    }
  | {
      id: number;
      op: 'templateAllowlistWitness';
      depth: number;
      secretLen: number;
      boundLen: number;
      leafDomain: number;
      nodeDomain: number;
      masked: boolean;
      root: Uint32Array;
      bound: Uint32Array;
      secret: Uint32Array;
      index: bigint;
      siblingsFlat: Uint32Array;
    }
  | {
      id: number;
      op: 'templateClaimCompile';
      depth: number;
      secretLen: number;
      appId: number;
      boundLen: number;
      leafDomain: number;
      nodeDomain: number;
      nullifierDomain: number;
      masked: boolean;
    }
  | {
      id: number;
      op: 'templateClaimWitness';
      depth: number;
      secretLen: number;
      appId: number;
      boundLen: number;
      leafDomain: number;
      nodeDomain: number;
      nullifierDomain: number;
      masked: boolean;
      root: Uint32Array;
      nullifier: Uint32Array;
      bound: Uint32Array;
      secret: Uint32Array;
      index: bigint;
      siblingsFlat: Uint32Array;
    }
  | { id: number; op: 'templatePreimageCompile'; len: number; boundLen: number; domain: number; masked: boolean }
  | {
      id: number;
      op: 'templatePreimageWitness';
      len: number;
      boundLen: number;
      domain: number;
      masked: boolean;
      digest: Uint32Array;
      bound: Uint32Array;
      preimage: Uint32Array;
    }
  | {
      id: number;
      op: 'templateRangeCheckCompile';
      bits: number;
      blindingLen: number;
      boundLen: number;
      domain: number;
      masked: boolean;
    }
  | {
      id: number;
      op: 'templateRangeCheckWitness';
      bits: number;
      blindingLen: number;
      boundLen: number;
      domain: number;
      masked: boolean;
      commitment: Uint32Array;
      min: number;
      max: number;
      bound: Uint32Array;
      value: number;
      blinding: Uint32Array;
    };

let wasmMod: WasmExports | null = null;
let initPromise: Promise<WasmExports> | null = null;

async function ensureWasm(wasmJsUrl?: string, wasmBinaryUrl?: string): Promise<WasmExports> {
  if (wasmMod) return wasmMod;
  if (!initPromise) {
    initPromise = (async () => {
      const jsUrl = wasmJsUrl ?? new URL('../wasm/web/solmath_stark_wasm.js', import.meta.url).href;
      const mod = (await import(/* @vite-ignore */ jsUrl)) as WasmExports;
      if (wasmBinaryUrl) {
        await mod.default({ module_or_path: wasmBinaryUrl });
      } else {
        await mod.default();
      }
      wasmMod = mod;
      return mod;
    })();
  }
  return initPromise;
}

const ctx = self as unknown as DedicatedWorkerGlobalScope;

ctx.onmessage = async (event: MessageEvent<WorkerRequest>) => {
  const req = event.data;
  try {
    if (req.op === 'init') {
      await ensureWasm(req.wasmJsUrl, req.wasmBinaryUrl);
      ctx.postMessage({ id: req.id, ok: true, result: true });
      return;
    }
    const wasm = await ensureWasm();
    switch (req.op) {
      case 'version':
        ctx.postMessage({ id: req.id, ok: true, result: wasm.version() });
        break;
      case 'memoryBytes':
        ctx.postMessage({ id: req.id, ok: true, result: wasm.memoryBytes() });
        break;
      case 'airId': {
        const res = wasm.airId(req.description);
        ctx.postMessage({ id: req.id, ok: true, result: res }, [res.buffer]);
        break;
      }
      case 'info':
        ctx.postMessage({ id: req.id, ok: true, result: wasm.info(req.description, req.publicLen) });
        break;
      case 'check':
        ctx.postMessage({ id: req.id, ok: true, result: wasm.check(req.description, req.trace, req.publicInputs) });
        break;
      case 'prove': {
        const t0 = performance.now();
        const res = wasm.proveWithAttempts(req.description, req.trace, req.publicInputs, req.seed);
        const proveMs = performance.now() - t0;
        const memoryBytes = wasm.memoryBytes();
        ctx.postMessage(
          { id: req.id, ok: true, result: { proof: res.proof, attempts: res.attempts, proveMs, memoryBytes } },
          [res.proof.buffer],
        );
        break;
      }
      case 'verify':
        ctx.postMessage({ id: req.id, ok: true, result: wasm.verify(req.description, req.publicInputs, req.proof) });
        break;
      case 'verifyDetailed':
        ctx.postMessage({
          id: req.id,
          ok: true,
          result: wasm.verifyDetailed(req.description, req.publicInputs, req.proof),
        });
        break;
      case 'encodeTrace': {
        const res = wasm.encodeTrace(req.logRows, req.nBase, req.columns, req.c1);
        ctx.postMessage({ id: req.id, ok: true, result: res }, [res.buffer]);
        break;
      }
      case 'demoCircuit': {
        const res = wasm.demoCircuit(req.kind, req.logRows, req.logBlowup, req.queries);
        ctx.postMessage({ id: req.id, ok: true, result: res }, [res.buffer]);
        break;
      }
      case 'demoFibWitness': {
        const res = wasm.demoFibWitness(req.logRows, req.a0, req.b0);
        ctx.postMessage({ id: req.id, ok: true, result: res }, [res.trace.buffer, res.publicInputs.buffer]);
        break;
      }
      case 'demoChainWitness': {
        const res = wasm.demoChainWitness(req.logRows, req.init);
        ctx.postMessage({ id: req.id, ok: true, result: res }, [res.trace.buffer, res.publicInputs.buffer]);
        break;
      }
      case 'explainProof':
        ctx.postMessage({ id: req.id, ok: true, result: wasm.explainProof(req.description, req.publicInputs, req.proof) });
        break;
      case 'explainDescription':
        ctx.postMessage({ id: req.id, ok: true, result: wasm.explainDescription(req.description, req.registration) });
        break;
      case 'encodeBytes32': {
        const res = wasm.encodeBytes32(req.bytes);
        ctx.postMessage({ id: req.id, ok: true, result: res }, [res.buffer]);
        break;
      }
      case 'packPublicInputs': {
        const res = wasm.packPublicInputs(req.values);
        ctx.postMessage({ id: req.id, ok: true, result: res }, [res.buffer]);
        break;
      }
      case 'merkleLeaf': {
        const res = wasm.merkleLeaf(req.domain, req.secret);
        ctx.postMessage({ id: req.id, ok: true, result: res }, [res.buffer]);
        break;
      }
      case 'merkleProof':
        ctx.postMessage({
          id: req.id,
          ok: true,
          result: wasm.merkleProof(req.nodeDomain, req.leavesFlat, req.depth, req.index),
        });
        break;
      case 'deriveNullifier': {
        const res = wasm.deriveNullifier(req.nullifierDomain, req.secret, req.appId);
        ctx.postMessage({ id: req.id, ok: true, result: res }, [res.buffer]);
        break;
      }
      case 'deriveCommitment': {
        const res = wasm.deriveCommitment(req.commitmentDomain, req.value, req.blinding);
        ctx.postMessage({ id: req.id, ok: true, result: res }, [res.buffer]);
        break;
      }
      case 'templateAllowlistCompile': {
        const res = wasm.templateAllowlistCompile(
          req.depth,
          req.secretLen,
          req.boundLen,
          req.leafDomain,
          req.nodeDomain,
          req.masked,
        );
        ctx.postMessage({ id: req.id, ok: true, result: res }, [res.description.buffer, res.airId.buffer]);
        break;
      }
      case 'templateAllowlistWitness': {
        const res = wasm.templateAllowlistWitness(
          req.depth,
          req.secretLen,
          req.boundLen,
          req.leafDomain,
          req.nodeDomain,
          req.masked,
          req.root,
          req.bound,
          req.secret,
          req.index,
          req.siblingsFlat,
        );
        ctx.postMessage({ id: req.id, ok: true, result: res }, [
          res.trace.buffer,
          res.publicInputs.buffer,
          res.publics.buffer,
        ]);
        break;
      }
      case 'templateClaimCompile': {
        const res = wasm.templateClaimCompile(
          req.depth,
          req.secretLen,
          req.appId,
          req.boundLen,
          req.leafDomain,
          req.nodeDomain,
          req.nullifierDomain,
          req.masked,
        );
        ctx.postMessage({ id: req.id, ok: true, result: res }, [res.description.buffer, res.airId.buffer]);
        break;
      }
      case 'templateClaimWitness': {
        const res = wasm.templateClaimWitness(
          req.depth,
          req.secretLen,
          req.appId,
          req.boundLen,
          req.leafDomain,
          req.nodeDomain,
          req.nullifierDomain,
          req.masked,
          req.root,
          req.nullifier,
          req.bound,
          req.secret,
          req.index,
          req.siblingsFlat,
        );
        ctx.postMessage({ id: req.id, ok: true, result: res }, [
          res.trace.buffer,
          res.publicInputs.buffer,
          res.publics.buffer,
        ]);
        break;
      }
      case 'templatePreimageCompile': {
        const res = wasm.templatePreimageCompile(req.len, req.boundLen, req.domain, req.masked);
        ctx.postMessage({ id: req.id, ok: true, result: res }, [res.description.buffer, res.airId.buffer]);
        break;
      }
      case 'templatePreimageWitness': {
        const res = wasm.templatePreimageWitness(
          req.len,
          req.boundLen,
          req.domain,
          req.masked,
          req.digest,
          req.bound,
          req.preimage,
        );
        ctx.postMessage({ id: req.id, ok: true, result: res }, [
          res.trace.buffer,
          res.publicInputs.buffer,
          res.publics.buffer,
        ]);
        break;
      }
      case 'templateRangeCheckCompile': {
        const res = wasm.templateRangeCheckCompile(req.bits, req.blindingLen, req.boundLen, req.domain, req.masked);
        ctx.postMessage({ id: req.id, ok: true, result: res }, [res.description.buffer, res.airId.buffer]);
        break;
      }
      case 'templateRangeCheckWitness': {
        const res = wasm.templateRangeCheckWitness(
          req.bits,
          req.blindingLen,
          req.boundLen,
          req.domain,
          req.masked,
          req.commitment,
          req.min,
          req.max,
          req.bound,
          req.value,
          req.blinding,
        );
        ctx.postMessage({ id: req.id, ok: true, result: res }, [
          res.trace.buffer,
          res.publicInputs.buffer,
          res.publics.buffer,
        ]);
        break;
      }
    }
  } catch (err) {
    const code =
      typeof err === 'object' && err !== null && 'code' in err && typeof (err as { code: unknown }).code === 'string'
        ? (err as { code: string }).code
        : undefined;
    const message = err instanceof Error ? err.message : String(err);
    ctx.postMessage({ id: req.id, ok: false, error: { code, message } });
  }
};
