# Lean decoder agreement receipt

Comparison of `solmath_stark_air::register` against the Lean decoder differential
vectors produced by `StarkGen.Bytecode.Differential`.

- Rust revision tested: `cb5639c359f148c29bd2e211c6133b1d6c009750`
- Synced Lean tree (`proofs/v2/starkgen`): `archive/aspis-stark-bytecode` commit `59e26f6bf925968d9ab627e579b9ebe4f705875c` (receipts under `proofs/v2/starkgen/receipts/` reused unchanged)
- Runner: `crates/solmath-stark-air/examples/lean_agreement.rs` (`--release`)
- Measurement: exit `0`, `0.35 s` wall, `12,656 KiB` peak RSS, `0` swaps

## Vector sets and verdicts

| Vector file | SHA-256 | Cases | Accept | Reject | Disagreements |
|---|---|---:|---:|---:|---:|
| `agreement.tsv` | `a344c9fda3a708b39a134026e10bbb5e58af675e378b1c6b7dff92ed424c0d10` | 6,144 | 3,114 | 3,030 | 0 |
| `active.tsv` | `837ae597ca1f9e125a0e3665762cfb1243e59d8cd176ddeb50996419177f7709` | 451 | 144 | 307 | 0 |
| `payment.v1` (9,260 B) | `1c386467c2b5096496652074dffb083c70db93e5f9b1784d5a6c9cb599bb5e64` | 1 | 1 | 0 | 0 |
| `payment.v2` (8,967 B) | `b87c089acef7d705451c9f1ce277fcbf8742c351832ccaddc7b7d9d436fe2e08` | 1 | 1 | 0 | 0 |

All 6,595 TSV vectors are distinct. `payment.v1` and `payment.v2` both register
with `n_emit = 33`, `degree = 27`.

## Helper-alias delta cases (`active.tsv` 448–450)

The three descriptions in `active.tsv` that the earlier pinned scope accepted
and the strengthened S9 distinct-helper scope rejects are rejected by
`solmath_stark_air::register` with `Error::ScopeHelperAlias` (on-chain custom
code `0x126`):

| Case | Lean `pinned` | Lean `full` | Rust `register` |
|---:|---|---|---|
| 448 | `true` | `false` | `Err(Error::ScopeHelperAlias)` |
| 449 | `true` | `false` | `Err(Error::ScopeHelperAlias)` |
| 450 | `true` | `false` | `Err(Error::ScopeHelperAlias)` |

No other case in `active.tsv` produces `Error::ScopeHelperAlias`.

## Public-input CPI bound delta cases (`tests/vectors/b3_public_input_delta.tsv`)

Rust `solmath_stark_air::register` enforces `public_buffer_len(air) <= 10,239` bytes
(`MAX_CPI_INSTRUCTION_DATA_LEN - 1`), making Rust registration strictly narrower than
the Lean predicate (which bounds only `n_pub <= 4096`). The 7 boundary and divergence
vectors (`sha256=f49a164d7e6edb1a1f26b7e8d0b2b06c6c1b68e13203f2ddf4a4ca00b5dad554`)
verify exact agreement at the boundary and `Err(Error::PublicTypes)` above it:

| Case | Public input layout | Buffer (B) | Lean predicate | Rust `register` |
|---:|---|---:|---|---|
| 0 | 1 bit + 2,558 base | 10,236 | `true` | `Ok` |
| 1 | 1 bit + 3 base + 511 ext | 10,236 | `true` | `Ok` |
| 2 | 1 bit + 2,559 base | 10,240 | `true` | `Err(Error::PublicTypes)` |
| 3 | 512 ext | 10,240 | `true` | `Err(Error::PublicTypes)` |
| 4 | 1 bit + 4 base + 511 ext | 10,240 | `true` | `Err(Error::PublicTypes)` |
| 5 | 1 bit + 2,602 base | 10,412 | `true` | `Err(Error::PublicTypes)` |
| 6 | 4,096 ext | 81,920 | `true` | `Err(Error::PublicTypes)` |

## Reproduction

```sh
cargo run --manifest-path aspis-stark-workspace/Cargo.toml \
  -p solmath-stark-air --features std --example lean_agreement --release -- \
  <agreement.tsv> <active.tsv> <payment.v1> <payment.v2> \
  --b3-delta crates/solmath-stark-air/tests/vectors/b3_public_input_delta.tsv
```
