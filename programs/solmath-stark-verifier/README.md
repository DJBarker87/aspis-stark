# solmath-stark-verifier

Solana sBPF v3 on-chain Circle STARK verifier program.

## Instructions

- `REGISTER_AIR = 0x01`: accounts `[payer (signer, writable), air (writable), description (read-only), system_program]`, data `[0x01]`. Validates the description under `solmath_stark_air::register` (versions 1 and 2, rules S1–S11, `config_ok128`), checks `verify_ceiling <= 1,390,000`, creates and populates the immutable PDA `[b"aspis-stark-air", SHA-256(description)]`, and writes the 64-byte header (`AIR_MAGIC`, state `REGISTERED`, bump, `air_id`, `verify_ceiling`). Descriptions larger than one 10,240-byte reallocation step complete across multiple `REGISTER_AIR` instructions in one transaction.
- `VERIFY = 0x02`: accounts `[air (read-only), proof (read-only)]`, data `[0x02] || public_input`. Verifies the staged proof against the registered AIR description using `solmath_stark::verify`, `solmath_stark_air::stark_config`, and `air.weights()`. On acceptance, sets 73-byte Solana return data `b"ASTKRES1" || air_id || SHA-256(public_input) || 0x01`.

## Build

```sh
programs/solmath-stark-verifier/build-sbf.sh programs/solmath-stark-verifier out/verifier
```

Feature `no-entrypoint` exposes the library items (`config_of`, `ceiling`, `layout`, `AirEvaluator`) for native tests.
