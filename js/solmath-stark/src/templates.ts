import type {
  AllowlistTemplateConfig,
  AllowlistWitnessInput,
  ClaimTemplateConfig,
  ClaimWitnessInput,
  CompiledTemplate,
  MerkleProofResult,
  PreimageTemplateConfig,
  PreimageWitnessInput,
  RangeCheckTemplateConfig,
  RangeCheckWitnessInput,
  TemplatesApi,
  TemplateWitnessResult,
} from './types.js';
import type { WasmBridge } from './wasm-bridge.js';

/** Domain separator for Merkle leaf hashes (`"MLEA"`). Matches `solmath_stark_gadgets::templates::DOMAIN_LEAF`. */
export const DOMAIN_LEAF = 0x4d4c_4541;
/** Domain separator for Merkle internal node compressions (`"MNOD"`). Matches `DOMAIN_NODE`. */
export const DOMAIN_NODE = 0x4d4e_4f44;
/** Domain separator for one-time claim nullifiers (`"NULL"`). Matches `DOMAIN_NULLIFIER`. */
export const DOMAIN_NULLIFIER = 0x4e55_4c4c;
/** Domain separator for range-check value commitments (`"COMM"`). Matches `DOMAIN_COMMITMENT`. */
export const DOMAIN_COMMITMENT = 0x434f_4d4d;
/** Default domain separator for hash preimage proofs (`"PREI"`). Matches `DOMAIN_PREIMAGE`. */
export const DOMAIN_PREIMAGE = 0x5052_4549;

function flattenDigests(digests: ReadonlyArray<readonly number[]>): Uint32Array {
  const out = new Uint32Array(digests.length * 10);
  for (let i = 0; i < digests.length; i++) {
    const d = digests[i]!;
    if (d.length !== 10) {
      throw new Error(`Expected 10-element M31 digest at index ${i}, got ${d.length}`);
    }
    out.set(d, i * 10);
  }
  return out;
}

function toUint32Array(vals: readonly number[] | Uint32Array): Uint32Array {
  return vals instanceof Uint32Array ? vals : Uint32Array.from(vals);
}

function resolveAllowlistConfig(config?: AllowlistTemplateConfig) {
  return {
    depth: config?.depth ?? 20,
    secretLen: config?.secretLen ?? 10,
    boundLen: config?.boundLen ?? 9,
    leafDomain: config?.leafDomain ?? DOMAIN_LEAF,
    nodeDomain: config?.nodeDomain ?? DOMAIN_NODE,
    masked: config?.masked ?? true,
  };
}

function resolveClaimConfig(config?: ClaimTemplateConfig) {
  return {
    depth: config?.depth ?? 20,
    secretLen: config?.secretLen ?? 10,
    appId: config?.appId ?? 1,
    boundLen: config?.boundLen ?? 9,
    leafDomain: config?.leafDomain ?? DOMAIN_LEAF,
    nodeDomain: config?.nodeDomain ?? DOMAIN_NODE,
    nullifierDomain: config?.nullifierDomain ?? DOMAIN_NULLIFIER,
    masked: config?.masked ?? true,
  };
}

function resolvePreimageConfig(config?: PreimageTemplateConfig) {
  return {
    len: config?.len ?? 10,
    boundLen: config?.boundLen ?? 9,
    domain: config?.domain ?? DOMAIN_PREIMAGE,
    masked: config?.masked ?? true,
  };
}

function resolveRangeCheckConfig(config?: RangeCheckTemplateConfig) {
  return {
    bits: config?.bits ?? 30,
    blindingLen: config?.blindingLen ?? 10,
    boundLen: config?.boundLen ?? 9,
    domain: config?.domain ?? DOMAIN_COMMITMENT,
    masked: config?.masked ?? true,
  };
}

async function resolveBound(
  wasm: WasmBridge,
  boundLen: number,
  bound?: readonly number[],
  boundBytes?: Uint8Array,
): Promise<readonly number[]> {
  if (bound) {
    return bound;
  }
  if (boundBytes) {
    return Array.from(await wasm.encodeBytes32(boundBytes));
  }
  return new Array<number>(boundLen).fill(0);
}

export function createTemplatesApi(wasm: WasmBridge): TemplatesApi {
  const merkleProof = async (
    leaves: ReadonlyArray<readonly number[]>,
    depth: number,
    index: number,
    nodeDomain = DOMAIN_NODE,
  ): Promise<MerkleProofResult> => {
    return wasm.merkleProof(nodeDomain, flattenDigests(leaves), depth, index);
  };

  return {
    encodeBytes32(bytes: Uint8Array): Promise<Uint32Array> {
      return wasm.encodeBytes32(bytes);
    },
    packPublicInputs(values: readonly number[] | Uint32Array): Promise<Uint8Array> {
      return wasm.packPublicInputs(toUint32Array(values));
    },
    merkleLeaf(secret: readonly number[], leafDomain = DOMAIN_LEAF): Promise<number[]> {
      return wasm.merkleLeaf(leafDomain, toUint32Array(secret));
    },
    merkleProof,
    deriveNullifier(secret: readonly number[], appId = 1, nullifierDomain = DOMAIN_NULLIFIER): Promise<number[]> {
      return wasm.deriveNullifier(nullifierDomain, toUint32Array(secret), appId);
    },
    deriveCommitment(value: number, blinding: readonly number[], commitmentDomain = DOMAIN_COMMITMENT): Promise<number[]> {
      return wasm.deriveCommitment(commitmentDomain, value, toUint32Array(blinding));
    },

    allowlist: {
      compile(config?: AllowlistTemplateConfig): Promise<CompiledTemplate> {
        const c = resolveAllowlistConfig(config);
        return wasm.templateAllowlistCompile(c.depth, c.secretLen, c.boundLen, c.leafDomain, c.nodeDomain, c.masked);
      },
      async witness(
        config: AllowlistTemplateConfig | undefined,
        input: AllowlistWitnessInput,
      ): Promise<TemplateWitnessResult & { root: number[]; bound: number[] }> {
        const c = resolveAllowlistConfig(config);
        let root: readonly number[];
        let siblings: ReadonlyArray<readonly number[]>;
        if (input.leaves) {
          const mp = await merkleProof(input.leaves, c.depth, Number(input.index), c.nodeDomain);
          root = input.root ?? mp.root;
          siblings = input.siblings ?? mp.siblings;
        } else {
          if (!input.root || !input.siblings) {
            throw new Error('allowlist.witness requires either `leaves` or both `root` and `siblings`.');
          }
          root = input.root;
          siblings = input.siblings;
        }
        const bound = await resolveBound(wasm, c.boundLen, input.bound, input.boundBytes);
        const res = await wasm.templateAllowlistWitness(
          c.depth,
          c.secretLen,
          c.boundLen,
          c.leafDomain,
          c.nodeDomain,
          c.masked,
          toUint32Array(root),
          toUint32Array(bound),
          toUint32Array(input.secret),
          BigInt(input.index),
          flattenDigests(siblings),
        );
        return { ...res, root: Array.from(root), bound: Array.from(bound) };
      },
    },

    claim: {
      compile(config?: ClaimTemplateConfig): Promise<CompiledTemplate> {
        const c = resolveClaimConfig(config);
        return wasm.templateClaimCompile(
          c.depth,
          c.secretLen,
          c.appId,
          c.boundLen,
          c.leafDomain,
          c.nodeDomain,
          c.nullifierDomain,
          c.masked,
        );
      },
      async witness(
        config: ClaimTemplateConfig | undefined,
        input: ClaimWitnessInput,
      ): Promise<TemplateWitnessResult & { root: number[]; nullifier: number[]; bound: number[] }> {
        const c = resolveClaimConfig(config);
        let root: readonly number[];
        let siblings: ReadonlyArray<readonly number[]>;
        if (input.leaves) {
          const mp = await merkleProof(input.leaves, c.depth, Number(input.index), c.nodeDomain);
          root = input.root ?? mp.root;
          siblings = input.siblings ?? mp.siblings;
        } else {
          if (!input.root || !input.siblings) {
            throw new Error('claim.witness requires either `leaves` or both `root` and `siblings`.');
          }
          root = input.root;
          siblings = input.siblings;
        }
        const nullifier =
          input.nullifier ?? (await wasm.deriveNullifier(c.nullifierDomain, toUint32Array(input.secret), c.appId));
        let bound: readonly number[];
        if (input.bound) {
          bound = input.bound;
        } else if (input.boundBytes) {
          bound = Array.from(await wasm.encodeBytes32(input.boundBytes));
        } else {
          bound = new Array<number>(c.boundLen).fill(0);
        }
        const res = await wasm.templateClaimWitness(
          c.depth,
          c.secretLen,
          c.appId,
          c.boundLen,
          c.leafDomain,
          c.nodeDomain,
          c.nullifierDomain,
          c.masked,
          toUint32Array(root),
          toUint32Array(nullifier),
          toUint32Array(bound),
          toUint32Array(input.secret),
          BigInt(input.index),
          flattenDigests(siblings),
        );
        return { ...res, root: Array.from(root), nullifier: Array.from(nullifier), bound: Array.from(bound) };
      },
    },

    preimage: {
      compile(config?: PreimageTemplateConfig): Promise<CompiledTemplate> {
        const c = resolvePreimageConfig(config);
        return wasm.templatePreimageCompile(c.len, c.boundLen, c.domain, c.masked);
      },
      async witness(
        config: PreimageTemplateConfig | undefined,
        input: PreimageWitnessInput,
      ): Promise<TemplateWitnessResult & { digest: number[]; bound: number[] }> {
        const c = resolvePreimageConfig(config);
        const digest = input.digest ?? (await wasm.merkleLeaf(c.domain, toUint32Array(input.preimage)));
        const bound = await resolveBound(wasm, c.boundLen, input.bound, input.boundBytes);
        const res = await wasm.templatePreimageWitness(
          c.len,
          c.boundLen,
          c.domain,
          c.masked,
          toUint32Array(digest),
          toUint32Array(bound),
          toUint32Array(input.preimage),
        );
        return { ...res, digest: Array.from(digest), bound: Array.from(bound) };
      },
    },

    rangeCheck: {
      compile(config?: RangeCheckTemplateConfig): Promise<CompiledTemplate> {
        const c = resolveRangeCheckConfig(config);
        return wasm.templateRangeCheckCompile(c.bits, c.blindingLen, c.boundLen, c.domain, c.masked);
      },
      async witness(
        config: RangeCheckTemplateConfig | undefined,
        input: RangeCheckWitnessInput,
      ): Promise<TemplateWitnessResult & { commitment: number[]; bound: number[] }> {
        const c = resolveRangeCheckConfig(config);
        const commitment =
          input.commitment ??
          (await wasm.deriveCommitment(c.domain, input.value, toUint32Array(input.blinding)));
        const bound = await resolveBound(wasm, c.boundLen, input.bound, input.boundBytes);
        const res = await wasm.templateRangeCheckWitness(
          c.bits,
          c.blindingLen,
          c.boundLen,
          c.domain,
          c.masked,
          toUint32Array(commitment),
          input.min,
          input.max,
          toUint32Array(bound),
          input.value,
          toUint32Array(input.blinding),
        );
        return { ...res, commitment: Array.from(commitment), bound: Array.from(bound) };
      },
    },
  };
}
