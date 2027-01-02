# Notes and requests for sibling solmath-stark crates

## Requests to Rust crates

1. **`crates/solmath-stark-prover`**: make `wasm32-unknown-unknown` a first-class target directly in the prover crate by gating `std::time::Instant` (zero-duration shim on `wasm32`) and `poly::par_ranges` (sequential on `wasm32`, optional `rayon` feature for wasm threads). This lets `crates/solmath-stark-wasm` depend directly on `solmath-stark-prover` and retire the `crates/solmath-stark-wasm/portable/` source-assembly wrapper (no longer present in this repository).
2. **`crates/solmath-stark-air` / `programs/solmath-stark-verifier`**: export `verify_ceiling` and `config_from_air` from a shared non-program crate so `crates/solmath-stark-wasm` does not pull `ceiling.rs` by relative `#[path]`.
3. **`crates/solmath-stark-explain` and `crates/solmath-stark-circuit`**: keep their library targets free of `std::time::Instant` and filesystem I/O so `crates/solmath-stark-wasm` can expose `explainProof`, `explainDescription`, and circuit compilation/cost-report passthroughs on `wasm32-unknown-unknown` when those crates merge into the workspace.
4. **`programs/solmath-stark-example-caller`**: keep `SOURCE_INLINE = 2` (from `solmath-stark-client`) alongside `SOURCE_FIB = 0` and `SOURCE_ACCOUNT = 1` so arbitrary short public inputs verify in one transaction without a separate public-input staging account.

## Measurements (Round 1: `crates/solmath-stark-wasm`)

All proofs generated with fixed seed `[7; 32]` at `log_blowup = 13, queries = 21` and checked byte-for-byte identical across native, Node wasm, Chromium 1T, and Chromium 4T:

- `fib-n10` (58,796 B): sha256 `36535a679f049dbec6386934127b72bfb444a76ea172ff63d0669c593e58f863`
- `fib-n12` (71,648 B): sha256 `58129d1d4f63908d2d9a6c2ffcc6a6332cac7a0b71255bac57b0161c9750462b`
- `chain-n10` (72,696 B): sha256 `fad668b4a19c0448cecf414926705d37814bb339b9f162878f08c57cc35935c7`

Binary sizes (0 local path leaks):

- Single-threaded default (`web` / `node`): 675,080 B raw / 267,373 B gzip
- Threaded optional (`web-threads`, nightly + atomics + `wasm-bindgen-rayon`, requires COOP/COEP): 1,123,904 B raw / 320,048 B gzip

Measured proving times and peak memory (Apple Silicon macOS development host):

| Case | Native (MT) | Node wasm (1T) | Chromium wasm (1T, no COI) | Chromium wasm (4T, COI) | Peak WASM linear memory (1T / 4T) |
|---|---:|---:|---:|---:|---:|
| Fibonacci n=10 | 1,848 ms (526 MiB RSS) | 9,628 ms | 7,803 ms | 2,153 ms (3.62x) | 465.8 / 494.4 MiB |
| Fibonacci n=12 | 16,569 ms (1,923 MiB RSS) | 75,039 ms | 31,514 ms | 9,196 ms (3.43x) | 1,858.3 / 1,947.1 MiB |
| Poseidon2 chain n=10 | 4,221 ms (531 MiB RSS) | 12,713 ms | 12,111 ms | 3,748 ms (3.23x) | 466.9 / 495.7 MiB |

## Measurements (Round 2: session-key flow, upload speed, and live Solana devnet)

Measured on Solana devnet (`EtWTRABZaYq6iMfeYKouRu166VU2xqa1wcaWoxPkrZBG`, `confirmed` commitment) using a fresh throwaway keypair funded with 1.0 devnet SOL from the devnet payer and swept back after the run (`0` lamports left in throwaway keypair; `0` lamports left in every ephemeral session account):

- **Baseline JS (`concurrency=8`, 400 ms poll, `simulate=true`, no WS) — Fib `n=10` (`wallet-batch`):** create 1,229.1 ms + upload 2,184.6 ms (dispatch 1,121.8 ms, confirm wait 1,061.0 ms) + readback 261.5 ms + verify 1,402.7 ms -> **4.990 s** upload-to-confirmed-verify (5.078 s incl. `getTransaction`), 544,086 CU, 1 wallet prompt.
- **Optimized JS (`concurrency=16`, WebSocket `signatureSubscribe` + 150 ms batched `getSignatureStatuses` with `searchTransactionHistory: false`, 1 blockhash fetch, 0 rebroadcasts) — Fib `n=10` (`wallet-batch`):** create 659.0 ms + upload 1,674.8 ms (dispatch 823.1 ms, confirm wait 847.6 ms, 53/53 WS confirmed) + readback 254.9 ms + verify 1,056.9 ms -> **3.553 s** upload-to-confirmed-verify (3.646 s incl. `getTransaction`), 545,381 CU, 1 wallet prompt.
- **Optimized JS Default (`session`, single-sign wallet) — Fib `n=10`:** fund 1,103.2 ms + create 998.9 ms + upload 1,601.7 ms (dispatch 841.3 ms, confirm wait 757.6 ms, 49/54 WS confirmed, 0 rebroadcasts) + readback 266.9 ms + verify 1,187.3 ms -> **3.957 s** upload-to-confirmed-verify (4.055 s incl. `getTransaction`), close 737.3 ms + sweep 1,104.0 ms, 547,669 CU, 1 wallet prompt, `sessionRemaining = 0`.
- **Optimized JS Default (`session`, single-sign wallet) — Chain `n=10` (72,696 B, 192 B inline public inputs):** fund 956.2 ms + create 956.1 ms + upload 1,744.6 ms (dispatch 1,051.5 ms, confirm wait 689.5 ms, 40/66 WS confirmed, 0 rebroadcasts) + readback 270.7 ms + verify 797.9 ms -> **3.680 s** upload-to-confirmed-verify (3.769 s incl. `getTransaction`), close 1,764.4 ms + sweep 1,035.6 ms, 849,697 CU, 1 wallet prompt, `sessionRemaining = 0`.
