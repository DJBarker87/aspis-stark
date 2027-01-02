#!/usr/bin/env node
// Benchmarks the single-threaded wasm32 prover in Node.js for:
//   - fib-n10   (log_rows=10, log_blowup=13, queries=21)
//   - fib-n12   (log_rows=12, log_blowup=13, queries=21)
//   - chain-n10 (log_rows=10, log_blowup=13, queries=21)
// Prints JSON lines with proveMs, verifyMs, memoryBytes, proofBytes, sha256.
// Run with a single case name as argv[2] to measure clean peak linear memory per case.
import { createHash } from 'node:crypto';
import { createRequire } from 'node:module';
import { performance } from 'node:perf_hooks';
import path from 'node:path';
import { fileURLToPath } from 'node:url';

const __dirname = path.dirname(fileURLToPath(import.meta.url));
const require = createRequire(import.meta.url);
const pkgPath = process.env.WASM_NODE_PKG || path.resolve(__dirname, '../pkg/node/solmath_stark_wasm.js');
const wasm = require(pkgPath);

const SEED = new Uint8Array(32).fill(7);

function sha256Hex(bytes) {
  return createHash('sha256').update(bytes).digest('hex');
}

function makeCase(name) {
  if (name === 'fib-n10') {
    const desc = wasm.demoCircuit('fib', 10, 13, 21);
    const { trace, publicInputs } = wasm.demoFibWitness(10, 2, 3);
    return { name, desc, trace, publicInputs };
  }
  if (name === 'fib-n12') {
    const desc = wasm.demoCircuit('fib', 12, 13, 21);
    const { trace, publicInputs } = wasm.demoFibWitness(12, 2, 3);
    return { name, desc, trace, publicInputs };
  }
  if (name === 'chain-n10') {
    const desc = wasm.demoCircuit('chain', 10, 13, 21);
    const init = Uint32Array.from({ length: 24 }, (_, i) => 1000 + 17 * i);
    const { trace, publicInputs } = wasm.demoChainWitness(10, init);
    return { name, desc, trace, publicInputs };
  }
  throw new Error(`unknown case: ${name}`);
}

const filter = process.argv[2];
const cases = filter ? [filter] : ['fib-n10', 'fib-n12', 'chain-n10'];

for (const name of cases) {
  const { desc, trace, publicInputs } = makeCase(name);
  const checkRes = JSON.parse(wasm.check(desc, trace, publicInputs));
  if (!checkRes.ok) {
    throw new Error(`${name}: check failed: ${JSON.stringify(checkRes)}`);
  }
  const t0 = performance.now();
  const proof = wasm.prove(desc, trace, publicInputs, SEED);
  const proveMs = performance.now() - t0;

  const tv0 = performance.now();
  const ok = wasm.verify(desc, publicInputs, proof);
  const verifyMs = performance.now() - tv0;
  if (!ok) {
    throw new Error(`${name}: verify returned false`);
  }

  const out = {
    case: name,
    version: wasm.version(),
    proofBytes: proof.length,
    proveMs: Number(proveMs.toFixed(1)),
    verifyMs: Number(verifyMs.toFixed(2)),
    memoryBytes: wasm.memoryBytes(),
    rssBytes: process.memoryUsage().rss,
    sha256: sha256Hex(proof),
  };
  console.log(JSON.stringify(out));
}
