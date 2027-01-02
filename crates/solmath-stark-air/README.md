# solmath-stark-air

`no_std`, `#![forbid(unsafe_code)]` AIR description bytecode format (versions 1 and 2), static validator, registration checker, constraint interpreter, and verification-cost ceiling model for `solmath-stark`.

## Public interface

- `validate(bytes) -> Result<Info, Error>` and `validate_located(bytes) -> Result<Info, Located>`: checks format version 1 or 2, flags (`FLAG_PREFIX = 1`, `FLAG_LANES = 2`, `FLAG_RUNS = 4`), instruction validity, degree bound, and static CU ceiling; `validate_located` also records the failing instruction index, register, column, or byte offset.
- `register(bytes) -> Result<Info, Error>`: runs `validate`, enforces registration rules S1–S11 (including LogUp copy-table scope rules S8–S10 and degree saturation S11), and checks `config_ok128`.
- `view(bytes) -> Result<Air<'_>, Error>`: zero-copy view of a validated description, with `Air::weights()` selecting `NoZk` or prefix-masking `AirWeights`.
- `evaluate`, `run`, `combine`: executes the constraint bytecode (including `POS2`, `LOGUP`, `SELPROD`, and version-2 `LANES` and run-encoded lookup tables) at a sumcheck point.
- `stark_config(air, binding) -> Config`: constructs the verifier core `Config` from an `Air` view and `AirBinding`.
- `ceiling::{verify_ceiling, mask_cost, air_verify_ceiling, MAX_VERIFY_CEILING}`: static Solana `VERIFY` compute-unit ceiling shared by the on-chain verifier, client, and circuit compiler.
- `cu::{instruction, instruction_parts, gated_worst, epilogue}`: per-instruction static interpreter CU accounting.
- `builder` (optional feature): typed `Desc`, `Instr`, `encode`, and `decode` for building and inspecting AIR bytecodes.

See `AIR-FORMAT.md` for the binary format specification.
