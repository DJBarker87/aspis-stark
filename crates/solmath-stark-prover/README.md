# solmath-stark-prover

Generic Circle STARK prover for any `solmath-stark` configuration or registered AIR description, including version-2 `FLAG_PREFIX` masked descriptions.

## Public interface

- `prove` and `prove_retrying`: generates a proof for a `Config`, `ConstraintEvaluator`, witness columns, and public-input slices.
- `air::prove_air(air_bytes, public, base, c1_ext, rng, skip_checks, hash)`: validates an AIR description, builds C2 LogUp and masking columns, and produces a proof in the wire layout of `crates/solmath-stark/INTERFACE.md`.
- `trace::TraceFile`: binary encoding for witness traces.
- `demo`: reference Fibonacci, Poseidon2 chain, masked Fibonacci, and masked Poseidon2 chain descriptions and trace generators.
- `portable`: target-portable timing and parallel range helpers; compiles for `wasm32-unknown-unknown` without native threading or `std::time::Instant` panics.

## Feature flags

- Default: uses `std::thread::scope` on native targets and sequential execution on `wasm32`.
- `threads`: enables `rayon` parallelism on native targets.

## CLI example (`prove_air`)

```sh
cargo run --manifest-path aspis-stark-workspace/Cargo.toml --release \
  -p solmath-stark-prover --example prove_air -- \
  demo fib 10 13 21 out/fib

cargo run --manifest-path aspis-stark-workspace/Cargo.toml --release \
  -p solmath-stark-prover --example prove_air -- \
  prove out/fib/air.bin out/fib/trace.bin out/fib/public.bin out/fib/proof.bin

cargo run --manifest-path aspis-stark-workspace/Cargo.toml --release \
  -p solmath-stark-prover --example prove_air -- \
  verify out/fib/air.bin out/fib/public.bin out/fib/proof.bin
```

`prove_air verify` prints the `solmath-stark-explain` diagnostic report when a proof is rejected. See `MASKING.md` for prefix-masking behavior.
