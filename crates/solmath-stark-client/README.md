# solmath-stark-client

Blocking Rust client and CLI for the `solmath-stark` Circle STARK verifier on Solana: register an AIR, upload a proof in parallel 960-byte chunks, verify it through a calling program, close the staging buffer to reclaim rent, and estimate costs before sending transactions.

Proving is separate (`crates/solmath-stark-prover`).

## Devnet program IDs

- Verifier: `JYaNbM9tdQzw4bqKbfzGwu943L3FWRNGmGjhduCLn1x`
- Example caller: `5K3Gd8LNFLbBA2jEDhUB79utZPdwXkimE2Sa8375jEK`
- Staging / upload: `6PYiup2nQ8CoYtRSYwzev4YX2t1n9ZY3wXEC7VYZx7Kk`

See `crates/aspis-stark-program/DEVNET.md` for deploy transactions, ELF hashes, and measured devnet costs.

## Library API

Every operation is blocking and returns `Result<T, solmath_stark_client::Error>` with plain-English error messages. The chain transport is abstracted behind the `Rpc` trait (`HttpRpc` implements it over HTTPS JSON-RPC when the default `http` feature is enabled; `HttpRpc` never prints or logs the RPC URL).

| Function / Type | Purpose |
|---|---|
| `register_air(rpc, payer, description) -> Result<AirId, Error>` | Validates the AIR locally, derives the PDA from `SHA-256(description)`, returns immediately if already registered, otherwise stages the description, submits `REGISTER_AIR` (multi-instruction for descriptions over 10,176 bytes), checks the registered account, and closes the staging buffer. |
| `upload_proof(rpc, payer, proof) -> Result<ProofAccount, Error>` | Creates a `CreateAccountWithSeed` buffer under the upload program, writes non-zero 960-byte chunks in parallel with bounded concurrency and retries, verifies on-chain `SHA-256` against the local bytes, and resumes by sending only differing chunks if re-called after a failure. |
| `verify(rpc, payer, air_id, proof_account, public_inputs) -> Result<Verdict, Error>` | Checks AIR registration and on-chain proof hash, sets the compute-unit limit from the AIR's stored ceiling plus caller allowance and a 256 KiB heap, verifies through the example caller (staging large public inputs automatically), and checks the verifier's 73-byte return data. |
| `verify_instruction(air_id, proof_account, public_inputs) -> Instruction` | Builds the verifier's `VERIFY` instruction for a third-party program's own transaction (pair with 256 KiB heap and `verify_compute_limit(ceiling)`). |
| `close_proof(rpc, payer, proof_account) -> Result<u64, Error>` | Closes the staging buffer and refunds its lamports to the payer. |
| `cost_estimate(description, proof_len, fees) -> Result<CostEstimate, Error>` | Computes upper-bound transaction counts, non-refundable rent (AIR + record), refundable rent (staging buffers), and fees locally before sending anything. |
| `Client` / `Options` / `PriorityFee` / `Programs` | Configurable handle for custom program IDs, priority fees (`None`, `Lamports`, `MicroLamportsPerCu`, `Recent`), upload concurrency, simulation, and timeouts. |

Transactions are assembled as SIMD-0385 Transaction V1 messages carrying the compute-unit limit, heap size, loaded-account-data limit, and priority fee in the message header. Every staging write transaction is at most 1,202 bytes (under the 1,232-byte packet limit).

## CLI example (`solmath-stark`)

Build:

```sh
cargo build --manifest-path aspis-stark-workspace/Cargo.toml \
  -p solmath-stark-client --example solmath-stark --release
```

Subcommands:

- `solmath-stark register <description.bin>`
- `solmath-stark upload <proof.bin>`
- `solmath-stark verify (--air-id <hex> | --description <file>) (--proof <file> | --proof-account <pubkey>) --public <file>`
- `solmath-stark close (<proof.bin> | --proof <file> | --description <file> | --seed <seed>)`
- `solmath-stark cost <description.bin> <proof-file-or-bytes>`
- `solmath-stark status [--air-id <hex> | --description <file>] [--proof <file>]`

Configuration:

- RPC URL: `--rpc-url`, `--rpc-url-file`, `SOLMATH_STARK_RPC_URL`, `SOLMATH_STARK_RPC_URL_FILE`, or `SOLANA_RPC_URL`.
- Keypair path: `--keypair`, `SOLMATH_STARK_KEYPAIR`, or `SOLANA_KEYPAIR`.
- Optional flags: `--verifier`, `--caller`, `--upload`, `--priority-fee <lamports>`, `--concurrency <n>`, `--no-simulate`, `--no-check-proof`, `--json`.

Neither the RPC URL nor the keypair path or contents is printed to stdout or stderr.

## Tests

The LiteSVM integration suite (`tests/litesvm.rs`) runs against the compiled sBPF v3 ELFs (`solmath_stark_verifier.so`, `solmath_stark_example_caller.so`, `aspis_upload.so`):

```sh
STARK_ELF_DIR=/path/to/elfs cargo test \
  --manifest-path aspis-stark-workspace/Cargo.toml \
  -p solmath-stark-client --test litesvm --release -- --test-threads=1
```

It covers Fibonacci at `n = 10` and `n = 12`, Poseidon2 chain at `n = 10`, multi-instruction registration (> 10,176 bytes), idempotent registration, resumed upload after mid-way RPC outage, dropped-transaction resend, corrupted-chunk detection and single-chunk repair, wrong public input / wrong AIR / unregistered AIR rejections, direct `verify_instruction` execution, and the 1,232-byte transaction packet limit.

`examples/litesvm_rpc.rs` exposes the same Agave 4.2.1 LiteSVM 0.16.0 runtime over local HTTP JSON-RPC (`STARK_ELF_DIR=/path/to/elfs cargo run --release -p solmath-stark-client --example litesvm_rpc -- 127.0.0.1:8899`) for Node.js and browser integration tests against sBPF v3 ELFs.
