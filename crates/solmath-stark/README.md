# solmath-stark

`no_std`, `#![forbid(unsafe_code)]` Circle STARK verifier core over Mersenne-31 (M31), its degree-5 extension `F`, and degree-10 extension `G`.

## Public interface

- `verify(cfg, public, proof, eval, zk, hash) -> Result<(), Error>`: verifies a proof against `Config`, public-input slices, a `ConstraintEvaluator`, a `ZkWeights` implementation (`NoZk` or `masking::AirWeights`), and a `Digest32` SHA-256 backend.
- `verify_recording(...)`: runs `verify` while recording transcript challenges into `Challenges`.
- `verify_explained(...) -> Result<(), (VerifyStage, Error)>`: off-hot-path wrapper that reports which verification stage failed.
- `config_ok128(cfg) -> bool` and `ok128::bits(model) -> u32`: exact 128-bit registration security check and reached-bit counter.
- `layout::Layout`: deterministic byte offsets and lengths for every section of a proof wire buffer.
- `semantic::read_row`, `verify::batch_claim`, `merkle::walk_tree`: public helpers shared with `solmath-stark-explain`.
- `masking::AirWeights`: prefix-masking opening weights for version-2 masked AIRs.

See `INTERFACE.md` for the wire layout and evaluator contract, and `ZK-DESIGN.md` for the prefix-masking design.
