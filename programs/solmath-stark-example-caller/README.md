# solmath-stark-example-caller

Reference Solana program showing how an application program invokes `solmath-stark-verifier` by CPI through `solmath-stark-cpi` and authenticates its return data.

## Instruction

- `CHECK = 0x01`:
  - Accounts: `[verifier, air, proof, record (writable, 73 bytes, owned by this program)]`, plus an optional fifth read-only `public_account` when `source == 1`.
  - Data: `[0x01] || air_id (32) || source (1) || payload`, where `source` is `0` (`SOURCE_FIB`, 12-byte inline Fibonacci public input), `1` (`SOURCE_ACCOUNT`, public input read from the fifth account), or `2` (`SOURCE_INLINE`, arbitrary inline public input).
  - Calls `solmath_stark_cpi::invoke_verify_with_id`, which clears return data, invokes `VERIFY`, and verifies that return data originated from the configured verifier program and matches `air_id` and `SHA-256(public_input)`. On acceptance, writes `[1] || air_id || public_hash || count (u64)` to `record`.

## Build

```sh
# Devnet verifier ID (solmath_stark_cpi::ID)
programs/solmath-stark-verifier/build-sbf.sh programs/solmath-stark-example-caller out/caller-devnet

# LiteSVM test harness verifier ID ([0x53; 32])
programs/solmath-stark-verifier/build-sbf.sh programs/solmath-stark-example-caller out/caller-harness "harness-ids"
```
