#!/usr/bin/env node
/**
 * Generates `src/generated/devnet-programs.ts` from `crates/aspis-stark-program/DEVNET.md`
 * and cross-checks exact agreement with `crates/solmath-stark-cpi/src/lib.rs`.
 *
 * Usage:
 *   node scripts/sync-devnet.mjs          # write generated file
 *   node scripts/sync-devnet.mjs --check  # verify generated file & Rust crate agree
 */
import fs from 'node:fs';
import path from 'node:path';
import { fileURLToPath } from 'node:url';

const __dirname = path.dirname(fileURLToPath(import.meta.url));
const pkgRoot = path.resolve(__dirname, '..');
const repoRoot = path.resolve(pkgRoot, '..', '..');

const devnetMdPath = path.join(repoRoot, 'crates', 'aspis-stark-program', 'DEVNET.md');
const cpiRsPath = path.join(repoRoot, 'crates', 'solmath-stark-cpi', 'src', 'lib.rs');
const outPath = path.join(pkgRoot, 'src', 'generated', 'devnet-programs.ts');

const BASE58_ALPHABET = '123456789ABCDEFGHJKLMNPQRSTUVWXYZabcdefghijkmnopqrstuvwxyz';
const BASE58_MAP = new Map([...BASE58_ALPHABET].map((ch, i) => [ch, BigInt(i)]));

function decodeBase58To32Bytes(str) {
  let num = 0n;
  for (const ch of str) {
    const digit = BASE58_MAP.get(ch);
    if (digit === undefined) {
      throw new Error(`Invalid Base58 character '${ch}' in '${str}'`);
    }
    num = num * 58n + digit;
  }
  const bytes = [];
  while (num > 0n) {
    bytes.push(Number(num & 0xffn));
    num >>= 8n;
  }
  bytes.reverse();
  let leadingZeros = 0;
  for (const ch of str) {
    if (ch === '1') leadingZeros++;
    else break;
  }
  const full = new Uint8Array(leadingZeros + bytes.length);
  full.set(bytes, leadingZeros);
  if (full.length !== 32) {
    throw new Error(`Expected 32-byte address for '${str}', decoded ${full.length} bytes`);
  }
  return full;
}

function parseDevnetMd(mdText) {
  const rows = new Map();
  const lines = mdText.split(/\r?\n/);
  for (const line of lines) {
    if (!line.startsWith('|')) continue;
    const cols = line
      .split('|')
      .slice(1, -1)
      .map((s) => s.trim());
    if (cols.length < 6) continue;
    const nameMatch = cols[0].match(/^`([^`]+)`$/);
    const idMatch = cols[2].match(/^`([1-9A-HJ-NP-Za-km-z]{32,44})`$/);
    const dataMatch = cols[3].match(/^`([1-9A-HJ-NP-Za-km-z]{32,44})`$/);
    const shaMatch = cols[5].match(/^`([0-9a-f]{64})`$/);
    if (nameMatch && idMatch) {
      rows.set(nameMatch[1], {
        programId: idMatch[1],
        programData: dataMatch ? dataMatch[1] : undefined,
        elfSha256: shaMatch ? shaMatch[1] : undefined,
      });
    }
  }
  const verifier = rows.get('solmath-stark-verifier');
  const caller = rows.get('solmath-stark-example-caller');
  const upload = rows.get('aspis-upload');
  if (!verifier || !caller || !upload) {
    throw new Error(
      `Failed to parse all three program IDs from ${devnetMdPath}. Found: ${[...rows.keys()].join(', ')}`,
    );
  }
  return { verifier, caller, upload };
}

function parseCpiDevnetBytes(rsText) {
  const out = {};
  for (const [rustConst, key] of [
    ['VERIFIER', 'verifier'],
    ['EXAMPLE_CALLER', 'caller'],
    ['UPLOAD', 'upload'],
  ]) {
    const re = new RegExp(`pub const ${rustConst}:\\s*\\[u8;\\s*32\\]\\s*=\\s*\\[([\\s\\S]*?)\\];`);
    const m = rsText.match(re);
    if (!m) {
      throw new Error(`Could not find devnet::${rustConst} in ${cpiRsPath}`);
    }
    const nums = m[1]
      .split(',')
      .map((s) => s.trim())
      .filter(Boolean)
      .map((s) => Number(s));
    if (nums.length !== 32 || nums.some((n) => !Number.isInteger(n) || n < 0 || n > 255)) {
      throw new Error(`Invalid byte array for devnet::${rustConst} in ${cpiRsPath}`);
    }
    out[key] = Uint8Array.from(nums);
  }
  return out;
}

function renderGeneratedTs(parsed) {
  return [
    '// Generated from crates/aspis-stark-program/DEVNET.md by scripts/sync-devnet.mjs.',
    '// Do not edit by hand; run `npm run sync-devnet` to regenerate.',
    "import type { Address } from '@solana/kit';",
    '',
    'export interface ProgramIds {',
    '  verifier: Address;',
    '  caller: Address;',
    '  upload: Address;',
    '}',
    '',
    '/**',
    ' * Program IDs for the Solana devnet deployment.',
    ' * Single source of truth: `crates/aspis-stark-program/DEVNET.md` (cross-checked against `solmath_stark_cpi::devnet`).',
    ' */',
    'export const DEVNET_PROGRAMS: Readonly<ProgramIds> = Object.freeze({',
    `  verifier: '${parsed.verifier.programId}' as Address,`,
    `  caller: '${parsed.caller.programId}' as Address,`,
    `  upload: '${parsed.upload.programId}' as Address,`,
    '});',
    '',
  ].join('\n');
}

const checkOnly = process.argv.includes('--check');

if (!fs.existsSync(devnetMdPath)) {
  console.error(`Missing source file: ${devnetMdPath}`);
  process.exit(1);
}

const parsed = parseDevnetMd(fs.readFileSync(devnetMdPath, 'utf8'));

// Cross-check against crates/solmath-stark-cpi/src/lib.rs byte arrays.
if (fs.existsSync(cpiRsPath)) {
  const cpiBytes = parseCpiDevnetBytes(fs.readFileSync(cpiRsPath, 'utf8'));
  for (const key of ['verifier', 'caller', 'upload']) {
    const fromMd = decodeBase58To32Bytes(parsed[key].programId);
    const fromCpi = cpiBytes[key];
    for (let i = 0; i < 32; i++) {
      if (fromMd[i] !== fromCpi[i]) {
        console.error(
          `Mismatch for devnet ${key}: DEVNET.md (${parsed[key].programId}) disagrees with solmath-stark-cpi byte[${i}] (${fromMd[i]} vs ${fromCpi[i]})`,
        );
        process.exit(1);
      }
    }
  }
}

const expected = renderGeneratedTs(parsed);

if (checkOnly) {
  if (!fs.existsSync(outPath)) {
    console.error(`Generated file missing: ${outPath}. Run 'npm run sync-devnet'.`);
    process.exit(1);
  }
  const actual = fs.readFileSync(outPath, 'utf8');
  if (actual !== expected) {
    console.error(`Generated file ${outPath} is out of sync with DEVNET.md. Run 'npm run sync-devnet'.`);
    process.exit(1);
  }
  console.log('devnet-programs.ts matches DEVNET.md and solmath-stark-cpi.');
  process.exit(0);
}

fs.mkdirSync(path.dirname(outPath), { recursive: true });
fs.writeFileSync(outPath, expected, 'utf8');
console.log(`Generated ${path.relative(pkgRoot, outPath)} from DEVNET.md (verified against solmath-stark-cpi).`);
