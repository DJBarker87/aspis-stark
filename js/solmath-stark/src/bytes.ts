import {
  getAddressDecoder,
  getAddressEncoder,
  getProgramDerivedAddress,
  type Address,
} from '@solana/kit';
import {
  AIR_HEADER_BYTES,
  AIR_MAGIC,
  AIR_SEED,
  OFF_AIR_ID,
  OFF_BUMP,
  OFF_CEILING,
  OFF_DESC_LEN,
  OFF_STATE,
  RESULT_BYTES,
  RESULT_MAGIC,
  SEED_LEN,
  VERDICT_ACCEPTED,
} from './constants.js';
import type { VerifiedReturnData } from './types.js';

const textEncoder = new TextEncoder();
const textDecoder = new TextDecoder();
const addressEncoder = getAddressEncoder();
const addressDecoder = getAddressDecoder();

export function utf8Bytes(s: string): Uint8Array {
  return textEncoder.encode(s);
}

export function concatBytes(...parts: ReadonlyArray<Uint8Array>): Uint8Array {
  let total = 0;
  for (const p of parts) total += p.length;
  const out = new Uint8Array(total);
  let off = 0;
  for (const p of parts) {
    out.set(p, off);
    off += p.length;
  }
  return out;
}

export function bytesEqual(a: Uint8Array, b: Uint8Array): boolean {
  if (a.length !== b.length) return false;
  for (let i = 0; i < a.length; i++) {
    if (a[i] !== b[i]) return false;
  }
  return true;
}

export function toHex(bytes: Uint8Array): string {
  let out = '';
  for (let i = 0; i < bytes.length; i++) {
    out += bytes[i]!.toString(16).padStart(2, '0');
  }
  return out;
}

export function fromHex(hex: string): Uint8Array {
  const clean = hex.startsWith('0x') ? hex.slice(2) : hex;
  if (clean.length % 2 !== 0 || !/^[0-9a-fA-F]*$/.test(clean)) {
    throw new Error(`Invalid hex string: ${hex}`);
  }
  const out = new Uint8Array(clean.length / 2);
  for (let i = 0; i < out.length; i++) {
    out[i] = parseInt(clean.slice(i * 2, i * 2 + 2), 16);
  }
  return out;
}

export function encodeU32LE(value: number): Uint8Array {
  const buf = new Uint8Array(4);
  new DataView(buf.buffer).setUint32(0, value >>> 0, true);
  return buf;
}

export function decodeU32LE(bytes: Uint8Array, offset = 0): number {
  return new DataView(bytes.buffer, bytes.byteOffset + offset, 4).getUint32(0, true);
}

export function encodeU64LE(value: bigint | number): Uint8Array {
  const buf = new Uint8Array(8);
  new DataView(buf.buffer).setBigUint64(0, BigInt(value), true);
  return buf;
}

export function decodeU64LE(bytes: Uint8Array, offset = 0): bigint {
  return new DataView(bytes.buffer, bytes.byteOffset + offset, 8).getBigUint64(0, true);
}

export function toBase64(bytes: Uint8Array): string {
  if (typeof Buffer !== 'undefined') {
    return Buffer.from(bytes.buffer, bytes.byteOffset, bytes.byteLength).toString('base64');
  }
  let binary = '';
  const step = 0x8000;
  for (let i = 0; i < bytes.length; i += step) {
    binary += String.fromCharCode(...bytes.subarray(i, i + step));
  }
  return btoa(binary);
}

export function fromBase64(b64: string): Uint8Array {
  if (typeof Buffer !== 'undefined') {
    const buf = Buffer.from(b64, 'base64');
    return new Uint8Array(buf.buffer, buf.byteOffset, buf.byteLength);
  }
  const binary = atob(b64);
  const out = new Uint8Array(binary.length);
  for (let i = 0; i < binary.length; i++) {
    out[i] = binary.charCodeAt(i);
  }
  return out;
}

export async function sha256(...parts: ReadonlyArray<Uint8Array>): Promise<Uint8Array> {
  const data = parts.length === 1 ? parts[0]! : concatBytes(...parts);
  const copy = new Uint8Array(data.byteLength);
  copy.set(data);
  const digest = await globalThis.crypto.subtle.digest('SHA-256', copy.buffer);
  return new Uint8Array(digest);
}

export function addressToBytes(addr: Address): Uint8Array {
  return new Uint8Array(addressEncoder.encode(addr));
}

export function bytesToAddress(bytes: Uint8Array): Address {
  if (bytes.length !== 32) {
    throw new Error(`Expected 32-byte address, got ${bytes.length}`);
  }
  return addressDecoder.decode(bytes);
}

/**
 * Deterministic staging seed: `kind` ('p', 'd', or 'u') + first 11 hex chars of SHA-256(bytes).
 * Matches `solmath_stark_client::staging_seed`.
 */
export async function stagingSeed(kind: 'p' | 'd' | 'u', bytes: Uint8Array): Promise<{ seed: string; digest: Uint8Array }> {
  const digest = await sha256(bytes);
  const seed = kind + toHex(digest).slice(0, SEED_LEN - 1);
  return { seed, digest };
}

/**
 * Solana `Pubkey::create_with_seed(base, seed, owner) = SHA-256(base || seed || owner)`.
 */
export async function deriveCreateWithSeedAddress(
  base: Address,
  seed: string,
  owner: Address,
): Promise<Address> {
  const seedBytes = utf8Bytes(seed);
  if (seedBytes.length === 0 || seedBytes.length > 32) {
    throw new Error(`Seed length must be 1..=32 bytes, got ${seedBytes.length}`);
  }
  const digest = await sha256(addressToBytes(base), seedBytes, addressToBytes(owner));
  return bytesToAddress(digest);
}

/**
 * Derives the verifier's AIR account PDA: `["aspis-stark-air", airId]`.
 */
export async function deriveAirPda(
  verifier: Address,
  airId: Uint8Array,
): Promise<{ address: Address; bump: number }> {
  if (airId.length !== 32) {
    throw new Error(`Expected 32-byte AIR id, got ${airId.length}`);
  }
  const [address, bump] = await getProgramDerivedAddress({
    programAddress: verifier,
    seeds: [utf8Bytes(AIR_SEED), airId],
  });
  return { address, bump };
}

export interface ParsedAirHeader {
  state: number;
  bump: number;
  descLen: number;
  verifyCeiling: number;
  airId: Uint8Array;
  airIdHex: string;
}

export function parseAirHeader(data: Uint8Array): ParsedAirHeader | null {
  if (data.length < AIR_HEADER_BYTES) return null;
  if (textDecoder.decode(data.subarray(0, 8)) !== AIR_MAGIC) return null;
  const state = data[OFF_STATE]!;
  const bump = data[OFF_BUMP]!;
  const descLen = decodeU32LE(data, OFF_DESC_LEN);
  const verifyCeiling = Number(decodeU64LE(data, OFF_CEILING));
  const airId = data.slice(OFF_AIR_ID, OFF_AIR_ID + 32);
  return { state, bump, descLen, verifyCeiling, airId, airIdHex: toHex(airId) };
}

export function expectedReturnData(airId: Uint8Array, publicHash: Uint8Array): Uint8Array {
  const out = new Uint8Array(RESULT_BYTES);
  out.set(utf8Bytes(RESULT_MAGIC), 0);
  out.set(airId, 8);
  out.set(publicHash, 40);
  out[72] = VERDICT_ACCEPTED;
  return out;
}

export function parseReturnData(programId: Address, raw: Uint8Array): VerifiedReturnData | null {
  if (raw.length !== RESULT_BYTES) return null;
  const magic = textDecoder.decode(raw.subarray(0, 8));
  if (magic !== RESULT_MAGIC) return null;
  const airIdHex = toHex(raw.subarray(8, 40));
  const publicHashHex = toHex(raw.subarray(40, 72));
  const verdict = raw[72]!;
  return { programId, magic, airIdHex, publicHashHex, verdict, raw };
}
