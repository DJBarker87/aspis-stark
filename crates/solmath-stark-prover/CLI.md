# prove_air command line

Changes (newest first):

- 2027-01-01 (cf07ee979ba): the mask column is no longer part of the trace file. For a description with a mask column the prover fills that column itself with fresh random values (`MASKING.md`); the trace file holds the base columns and the C1 columns other than the mask column. The demo descriptions (`demo fib|chain`) now have the registration layout of AIR-FORMAT.md section 5.1 (mask column last as the one C1 column, four challenges before the C2 root, theta at row 4, zerocheck point from row 5), so `solmath_stark_air::register` accepts them at sizes that pass rule 14 (for example `n = 10`, `b = 13`, 21 queries).
- 2027-01-01 (d257e079220): first version.

```text
prove_air prove  <air.bin> <trace.bin> <public.bin> <proof.bin>
prove_air verify <air.bin> <public.bin> <proof.bin>
prove_air demo   <fib|chain|masked-fib|masked-chain> <log_rows> <log_blowup> <queries> <out-dir>
```

- `air.bin`: an AIR description (`crates/solmath-stark-air/AIR-FORMAT.md`); `prove` checks it with `validate`.
- `trace.bin`: the trace file of `src/trace.rs` (magic `ASTRACE1`, `log_rows`, `n_base`, `n_c1`, base columns as canonical `u32`, C1 columns as five canonical `u32` limbs per row, all little-endian, column after column). `n_c1` excludes the mask column. The C2 (helper) columns are built by the prover.
- `public.bin`: the public-input buffer as one piece.
- `proof.bin`: the proof in the wire layout of `crates/solmath-stark/INTERFACE.md`, verified with `air_binding = Hash(SHA-256(air.bin))`, the AIR interpreter as evaluator and `air.weights()` from the validated description.
- Each proof uses a fresh 32-byte OS seed as described in `MASKING.md`.
- Exit status: 0 on success, 1 when proving fails or the proof is rejected, 2 on bad arguments or unreadable files.
- `demo` writes `air.bin`, `trace.bin`, `public.bin` of the Fibonacci AIR (initial values 2, 3) or the Poseidon2-24 chain (initial state `1000 + 17 i`).

## Prefix examples

```text
prove_air demo masked-fib 10 13 21 fib
prove_air prove fib/air.bin fib/trace.bin fib/public.bin fib/proof.bin
prove_air verify fib/air.bin fib/public.bin fib/proof.bin
prove_air demo masked-chain 10 13 21 chain
prove_air prove chain/air.bin chain/trace.bin chain/public.bin chain/proof.bin
prove_air verify chain/air.bin chain/public.bin chain/proof.bin
```

Both examples allocate 1,024 rows and use the first 512 for the circuit.
The unflagged demos use all 1,024. The CLI validates the description before
selecting weights. Verification alone does not check registration or the
prover rank guard. The fixed-tape claim in [MASKING.md](MASKING.md)
excludes adaptive challenges, hashes and publication behaviour.
