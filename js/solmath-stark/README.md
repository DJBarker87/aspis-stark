# `@solmath/stark`

Browser and Node.js TypeScript SDK for `solmath-stark`: prove Circle STARKs in WebAssembly (inside a Web Worker in browsers), stage the proof in parallel 960-byte chunks with WebSocket confirmation, verify it on Solana, authenticate the 73-byte `ASTKRES1` return data, and close the staging account to refund rent — with **1 wallet approval on every wallet**.

Built on `@solana/kit` and the Wallet Standard with no UI framework dependency.

## Install

```bash
npm install @solmath/stark @solana/kit
```

Building the WebAssembly module from source (requires Rust with `wasm32-unknown-unknown` and `wasm-bindgen-cli 0.2.130`):

```bash
bash crates/solmath-stark-wasm/build.sh
cd js/solmath-stark && npm install && npm run sync-wasm && npm run build
```

Devnet program IDs are generated from `crates/aspis-stark-program/DEVNET.md` (single source of truth, cross-checked against `crates/solmath-stark-cpi/src/lib.rs` on every build via `npm run check-devnet`).

## Quick start (`proveAndVerify`)

```ts
import { createSolmathStark, fromWalletStandard } from '@solmath/stark';

const stark = createSolmathStark({ rpc: process.env.SOLANA_RPC_URL!, cluster: 'devnet' });
const circuit = await stark.demo.circuit('fib', 10, 13, 21);
const { trace, publicInputs } = await stark.demo.fibWitness(10, 2, 3);
const signer = fromWalletStandard(wallet, undefined, { cluster: 'devnet' });

await stark.registerCircuit(circuit, signer); // idempotent; 0 txs once registered
const result = await stark.proveAndVerify({ circuit, inputs: trace, publicInputs, signer });
console.log(result.verified, result.signatures.verify, result.returnData.magic);
```

## One wallet approval on every wallet (session-key default)

By default (`signingMode: 'session'`), `proveAndVerify` requires **exactly 1 wallet transaction approval** on every Solana wallet — including wallets that do not support multi-transaction batch signing:

1. The page generates an ephemeral Ed25519 keypair in memory (`EphemeralSessionKey`). The secret seed never leaves the page, is never logged, is redacted from `toJSON`/`toString`, and is zeroized on completion.
2. Before funding, the 32-byte seed is encrypted with AES-256-GCM (96-bit random IV, AAD bound to `ownerAddress` and `sessionAddress`) and saved in `SessionStore`:
   - **Browser default (`sessionRecovery: 'auto'` / `'indexeddb'`):** wraps with a per-session **non-extractable** (`extractable: false`) AES-256-GCM `CryptoKey` stored in IndexedDB (`0` extra wallet prompts on the happy path; survives page reload on the same origin).
   - **Optional wallet-signature recovery (`sessionRecovery: 'wallet-signature'`):** derives the AES-256-GCM key from `SHA-256(signer.signMessage(...))` (works in both browsers with `solana:signMessage` and Node keypairs; survives IndexedDB deletion).
3. The user approves **one** wallet transaction that funds the session key with exact staging rent + estimated session transaction fees + a `100,000`-lamport (`0.0001 SOL`) retry margin + the 0-byte account rent floor (and creates the user's 73-byte example-caller record account if it does not yet exist).
4. The ephemeral session key signs staging account creation, every chunk write, `VERIFY`, staging account `CLOSE`, and a final sweep transaction that returns all remaining lamports (refunded staging rent, rent floor, and unused fee margin) back to the user's wallet — leaving **0 lamports** in the session account.
5. **Failure & reload recovery:**
   - Non-resumable failures (byte tamper before verify, on-chain proof rejection) automatically close any open staging accounts and sweep remaining lamports back to the user wallet (`0` lamports left).
   - If the page reloads or crashes mid-upload, call `stark.proveAndVerify({ ..., resume: handle })` to resume with `0` additional wallet prompts, or call `stark.recoverSession(sessionAddress, { signer })` / `stark.recoverAllSessions({ signer })` to close open staging accounts and sweep all funds back (`0` lamports left).

To sign all transactions directly with the user's wallet instead, pass `signingMode: 'wallet-batch'`.

### Identity binding under session keys

Because the ephemeral session key is the fee payer for `VERIFY`:

- **Example caller (`solmath-stark-example-caller`):** the record account `create_with_seed(userAddress, "aspis-stark-record", caller)` is created and anchored to the **user's wallet address** inside the single funding transaction, not to the disposable session address.
- **Custom Solana programs (recommended pattern):** bind the user/recipient identity inside `publicInputs` (and therefore inside the Fiat-Shamir transcript and the verifier's `ASTKRES1 || air_id || SHA-256(publicInputs) || 0x01` return data). Any fee payer or relayer can then submit `VERIFY` without front-running, keeping 1-approval UX.
- **Programs requiring `user.is_signer`:** either pass `signingMode: 'wallet-batch'` (user wallet signs `VERIFY` directly) or compose `stark.verifyInstruction(...)` into a custom transaction co-signed by the user wallet.

## Verify from your own Solana program

`proveAndVerify` accepts a `caller` option so an application's own instruction can consume the verified proof inside the same flow without going through `solmath-stark-example-caller`:

```ts
const result = await stark.proveAndVerify({
  circuit,
  inputs: trace,
  publicInputs,
  signer,
  caller: {
    mode: 'custom',
    extraComputeUnits: 20_000,
    buildInstruction: ({ airId, airAddress, proofAccount, publicInputs, feePayer, userAddress, programs }) => ({
      programAddress: myProgramId,
      accounts: [/* verifier, airAddress, proofAccount, app accounts */],
      data: encodeMyVerifyCall(airId, publicInputs),
    }),
  },
});
```

You can also call `stark.verifyInstruction(...)` directly to obtain the verifier `VERIFY` instruction and ComputeBudget instructions, or invoke the verifier by CPI from your Rust program using `solmath-stark-cpi` (`invoke_verify` / `invoke_verify_with_id`):

```ts
const { airAddress, verifyInstruction, computeBudgetInstructions } = await stark.verifyInstruction({
  airId,
  proofAccount,
  publicInputs,
  verifyCeiling: info.verifyCeiling,
});
```

Your program clears return data, invokes `VERIFY` with `[air_account, proof_account]` and data `[0x02] || public_inputs`, and checks that return data comes from the verifier program and equals `"ASTKRES1" || air_id (32) || SHA-256(public_inputs) (32) || 0x01`.

## Ready-made templates and diagnostics

The WASM module compiles directly against `solmath-stark-prover`, `solmath-stark-air`, `solmath-stark-circuit`, `solmath-stark-gadgets`, and `solmath-stark-explain` and exposes:

- **Templates (`stark.templates`):** `allowlist`, `claim`, `preimage`, and `rangeCheck` (all defaulting to `masked: true`), each returning `{ compile(config?), witness(config?, params) }` along with `merkleLeaf`, `merkleProof`, `deriveNullifier`, `deriveCommitment`, `encodeBytes32`, and `packPublicInputs`.
- **Diagnostics (`stark.explainProof`, `stark.explainDescription`):** structured reports from `solmath-stark-explain` pinpointing rejected proof sections or invalid AIR description rules (also wired into `proveAndVerify`'s default error reporting).

## Pluggable fee sponsor (`FeeSponsor`)

Pass `feeSponsor` to `proveAndVerify` (in either `'session'` or `'wallet-batch'` mode) to let a separate sponsor pay staging rent and transaction fees instead of the user's wallet. In `'session'` mode, the sponsor funds the ephemeral session key (0 user wallet prompts unless a user-signed setup instruction is needed) and receives the swept refund after closing staging accounts; in `'wallet-batch'` mode, the sponsor is set as fee payer on every transaction (with 864-byte write chunks to fit two signatures inside the 1,232-byte packet limit). The package exports the `FeeSponsor` interface and an in-memory test double `createKeypairFeeSponsor` (no hosted sponsor service is included).

### Solana devnet program IDs

Generated from `crates/aspis-stark-program/DEVNET.md` (matches `solmath_stark_cpi::devnet`):

| Program | Program ID |
|---|---|
| `solmath-stark-verifier` | `JYaNbM9tdQzw4bqKbfzGwu943L3FWRNGmGjhduCLn1x` |
| `solmath-stark-example-caller` | `5K3Gd8LNFLbBA2jEDhUB79utZPdwXkimE2Sa8375jEK` |
| `aspis-upload` | `6PYiup2nQ8CoYtRSYwzev4YX2t1n9ZY3wXEC7VYZx7Kk` |

## Cost and timing estimation

Before prompting a wallet or sending transactions, call `stark.estimate(circuit, proofLength?)` to inspect proof size, transaction count, static verify CU ceiling, refundable vs non-refundable rent, fees, exact session funding plan, wallet prompt count, and expected seconds:

```ts
const est = await stark.estimate(circuit, undefined, { publicInputLength: 12, fetchRentFromRpc: true });
```

## Proving benchmarks and binary sizes

All proofs were generated with fixed seed `[7; 32]` at `log_blowup = 13`, `queries = 21` and verified byte-for-byte identical across native Rust, Node.js WebAssembly, Chromium single-threaded, and Chromium 4-threaded:

- `fib-n10` (58,796 B): SHA-256 `36535a679f049dbec6386934127b72bfb444a76ea172ff63d0669c593e58f863`
- `fib-n12` (71,648 B): SHA-256 `58129d1d4f63908d2d9a6c2ffcc6a6332cac7a0b71255bac57b0161c9750462b`
- `chain-n10` (72,696 B): SHA-256 `fad668b4a19c0448cecf414926705d37814bb339b9f162878f08c57cc35935c7`

### WebAssembly binary size

| Build | Raw bytes | Gzip bytes | Headers required |
|---|---:|---:|---|
| Single-threaded (default, `web` & `node`, SIMD128, includes prover + circuit/templates + explain) | 1,561,337 | 587,789 | None (plain static host) |
| Threaded (optional, `web-threads`, nightly + atomics + rayon, prover-only baseline) | 1,123,904 | 320,048 | `COOP: same-origin` + `COEP: require-corp` |

### Proving time and peak memory (measured on Apple Silicon macOS)

| Circuit (`b=13, q=21`) | Proof (B) | Native (MT) | Node wasm (1T) | Chromium wasm (1T) | Chromium wasm (4T) | Peak WASM memory (1T / 4T) |
|---|---:|---:|---:|---:|---:|---:|
| Fibonacci `n=10` | 58,796 | 1,848 ms (526 MiB RSS) | 9,628 ms | 7,803 ms | 2,153 ms (3.62×) | 465.8 / 494.4 MiB |
| Fibonacci `n=12` | 71,648 | 16,569 ms (1,923 MiB RSS) | 75,039 ms | 31,514 ms | 9,196 ms (3.43×) | 1,858.3 / 1,947.1 MiB |
| Poseidon2 chain `n=10` | 72,696 | 4,221 ms (531 MiB RSS) | 12,713 ms | 12,111 ms | 3,748 ms (3.23×) | 466.9 / 495.7 MiB |

Local verification in WebAssembly takes 1.9–2.3 ms.

## Solana devnet end-to-end benchmarks (`confirmed` commitment)

Measured live on Solana devnet (`EtWTRABZaYq6iMfeYKouRu166VU2xqa1wcaWoxPkrZBG`, `confirmed` commitment) against the deployed programs above, comparing the Rust client reference (`DEVNET.md`), the Round-1 JS polling baseline (`concurrency=8`, `400 ms` poll, `simulate=true`, no WebSocket), and the optimized Round-2 JS pipeline (`concurrency=16` keep-alive pool, WebSocket `signatureSubscribe` + batched `getSignatureStatuses` at `150 ms` with `searchTransactionHistory: false`, 1 cached blockhash fetch, skipping redundant pre-verify simulation after local WASM verification):

| Run | Mode | Proof (B) | Chunks sent | Fund | Create | Upload (dispatch / wait) | Readback | Verify | **Upload → confirmed verify** | Close + Sweep | Wallet prompts | Verify CU | Session left |
|---|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| Rust CLI (`DEVNET.md`) — Fib `n=10` | Direct | 58,796 | 54 | — | — | 12.660 s | — | 4.137 s | **16.797 s** | — | — | 545,013 | — |
| Rust CLI (`DEVNET.md`) — Chain `n=10` | Direct | 72,696 | 67 | — | — | 14.392 s | — | 2.386 s | **16.778 s** | — | — | 847,798 | — |
| JS Baseline — Fib `n=10` | `wallet-batch` | 58,796 | 53 | — | 1.229 s | 2.185 s (1.122 / 1.061) | 0.262 s | 1.403 s | **4.990 s** (5.078 s w/ meta) | 1.215 s | 1 (batch) | 544,086 | — |
| JS Optimized — Fib `n=10` | `wallet-batch` | 58,796 | 53 | — | 0.659 s | 1.675 s (0.823 / 0.848) | 0.255 s | 1.057 s | **3.553 s** (3.646 s w/ meta) | 0.970 s | 1 (batch) | 545,381 | — |
| **JS Optimized — Fib `n=10`** | **`session` (single-sign)** | **58,796** | **54** | 1.103 s | 0.999 s | 1.602 s (0.841 / 0.758) | 0.267 s | 1.187 s | **3.957 s** (4.055 s w/ meta) | 0.737 + 1.104 s | **1 (any wallet)** | **547,669** | **0** |
| **JS Optimized — Chain `n=10`** | **`session` (single-sign)** | **72,696** | **66** | 0.956 s | 0.956 s | 1.745 s (1.052 / 0.690) | 0.271 s | 0.798 s | **3.680 s** (3.769 s w/ meta) | 1.764 + 1.036 s | **1 (any wallet)** | **849,697** | **0** |

### Devnet transaction signatures and lamport accounting

| Run | Fund signature | Verify signature (slot) | Close signature | Sweep signature | Rent refunded | Session funded / swept |
|---|---|---|---|---|---:|---:|
| Fib `n=10` (`wallet-batch`, opt) | — | `41MQ4rhMGEWC4QPeBg4Uoagw3zqPDxkQT2iGXnZZ7kkiTVxL5uY7ckEYoBHdi8M1Qj1GcVgEGEb4yu7bBP8FhnMn` (539488064) | `2YQDSNgws7Q81sX6DgkxA79bLPjm62UDYoxKzYhLhPYy8L6Pw1684HH2ynS1iiVbZJ2j5FaWzzS5jkVPKAB2jwQX` | — | 151,729,300 | — |
| Fib `n=10` (`session`) | `2m1E9Y96VY9bNs1Tzp6fZ31y2WH6kwSY1TnjvQ9XxnMDK2LZun3k82SG9GkuhLqdUBirKVWeDRA2JtzPtcDRMEpv` | `2g5qhXDFAU9WNTPgLzCcrd4fRRkNiet5s6DWJGkkfFEZznTyAzCWEB8gbbC7bXj6FW3hfqXVcL599MwXSpnpk9bg` (539488092) | `4E35EK338Rqhoi6cQzUsncKF1qtMPjfgbH7BLZHahXJGQT8tiufcWVf2dp5VTAqX4rdpaAr9uAjnuAGrdH3xFFYn` | `DRkoKTZ7q6ybTy6HJZL8t9PFNQkSmfe9RLgH7dzBNvqPHi5aNnTj2sU8X23WT1qw8y3hXeFFoirLVrjzYyQ85y2` | 151,729,300 | 152,448,900 / 152,158,900 |
| Chain `n=10` (`session`) | `4onxPf9LtauReTcLNUjnK1fEqhwEQRnn1dXFUwMWmwJujxZppvobhFBtzKgmABesBZitwAvnwVLXKRAsQfVBQNV1` | `3xt1q5zpFkNFDyrqycqNpt3wXqVFPrGBJx9GkouHd7BkyyM2tkSoGpMjwHAtvZDr9MYJmsttr5DiP9ge9r8fBUfN` (539488124) | `52nMzrLPY6Ew3YD2kJByhzwkXsVbRqLRy63zEuSPFS5EM4wCgvzvNPAJi8DCS4MeuFG9wwqDmpjVjasZnUtwGzmx` | `5QEJ32n3He2kNWxTergxw8NJXoQtAmq3k6Y9LjuXmvpBvcA1wJLUZdDiPtwGDuH6K71rGFAbwuzdrvCbqrjEQWqk` | 187,521,800 | 188,301,400 / 187,951,400 |

All-zero padding chunks in fresh staging accounts are skipped automatically. Every session account ended with **0 lamports** remaining; net session fee cost matched `sessionTxs × 5,000` lamports (`290,000` lamports for Fibonacci `n=10`, `350,000` lamports for Poseidon2 chain `n=10`).

### Local end-to-end timings (Agave 4.2.1 LiteSVM RPC, production ELFs)

| Scenario | Prove | Upload + Verify | Total | Txs (uploaded / total chunks) | Wallet prompts | Verify CU | Session left |
|---|---:|---:|---:|---:|---:|---:|---:|
| Node E2E (`session`, single-sign) — Fib `n=10` | 7,557 ms | 27 ms | 7,614 ms | 59 (54 / 62) | 1 | 545,684 | 0 |
| Node E2E (`session`, single-sign) — Chain `n=10` | 12,105 ms | 31 ms | 12,178 ms | 71 (66 / 76) | 1 | 850,944 | 0 |
| Chromium static page (`session`, IndexedDB key) — Fib `n=10` | 7,501 ms | 33 ms | 7,568 ms | 58 (53 / 62) | 1 | 545,402 | 0 |

## Browser support

- **Single-threaded default (no special headers):** Works in any modern browser supporting WebAssembly SIMD128 and module Web Workers (Chrome 91+, Edge 91+, Firefox 89+, Safari 16.4+) from any plain static host without `Cross-Origin-Opener-Policy` or `Cross-Origin-Embedder-Policy`.
- **Optional wasm threads:** Building with `THREADS=1 bash crates/solmath-stark-wasm/build.sh` yields a 3.2×–3.6× proving speedup at 4 threads, but requires `SharedArrayBuffer` and cross-origin isolation headers (`COOP: same-origin` and `COEP: require-corp`).

## Static demo

Serve the package root from any static file server (no COOP/COEP headers required) and open `/demo/index.html`:

```bash
cd js/solmath-stark
python3 -m http.server 8080
# open http://127.0.0.1:8080/demo/index.html
```
