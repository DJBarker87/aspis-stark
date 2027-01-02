# solmath-stark verifier core: interface

Changes (newest first):

- 2027-01-01 v5:
  - `Config::validate` bounds `sumcheck_degree <= MAX_SUMCHECK_DEGREE` (`255`) and `slot_nodes[i] <= MAX_SLOT_NODES` (`65,535`) and uses checked arithmetic for `log_rows + log_blowup`, `cols()`, `semantic_rows()`, and `query_blocks * 8`.
  - `Layout::try_new(cfg) -> Option<Layout>` added with checked offset arithmetic; `verify_inner` and `verify_explained` use `Layout::try_new` (returning `Error::Config` on overflow instead of panicking).
  - `ok128` (`least_threshold`, `derive`, `wf`, `upper_le_pow2`) uses checked `u32`/`u128` arithmetic and returns `None`/`false` on overflow inside `derive`'s documented domain.
- 2027-01-01 v4:
  - Batching exponents are the same with and without ZK: boundary `kappa^0`, claim set `p` `kappa^(1+p)`, OOD point `k` `kappa^(1+claim_sets+k)` (`batch_claim` and `at_table_g` now agree; before, `zk = None` proofs failed with `Relation`).
  - `log_rows + log_blowup <= 28` (was 23), `log_rows <= 20`.
  - Semantic rows `n_ch + n + 1 <= 64` (was 30).
  - solmath-fields is `=0.1.0` from crates.io.
  - Honest test vectors from the generic prover are in `tests/vectors/`.
  - Configuration 1 is byte-identical.
- 2027-01-01 v3: section "Lean model correspondence" (Config field -> `StarkGen.Config` field). Fold count and arity are fixed at two four-to-one folds (the proved shape); `validate` rejects anything else. `config_ok128(cfg)` registration hook added (admits nothing until the Lean predicate is ported). The hash trait is now `solmath_stark::Digest32` (was `aspis_core::Digest32`; same two methods) and solmath-stark has no Aspis crate dependency. Configuration 1 moved to `crates/aspis-stark-payment-tests` (Rust library name `solmath_stark_payment`, adapter `Hash<H>` from an Aspis digest backend).
- 2027-01-01 v2: `ZkWeights::accumulate` receives `m` all zero (the ZK weights are the first contribution, so an implementation may assign). `verify_recording` added (records the transcript challenges). Core pipeline implemented (`src/verify.rs`).
- 2027-01-01 v1: first version. `Config`, `ConstraintEvaluator`, `ZkWeights`, seed and public-input convention, wire layout.

This file is the contract between the parametrised verifier core (`crates/solmath-stark`) and circuit-specific code: the hand-written payment terminal (configuration 1, the Aspis-side crate `crates/aspis-stark-payment-tests`) and the AIR bytecode interpreter. The Rust definitions are in `src/config.rs` and `src/evaluator.rs`; when they change, this file changes with them and the list above says what changed.

Field types: `F` is the quintic field `M31[X]/(X^5 - X - 6)` and `G = F[Y]/(Y^2 + 1)`, both from solmath-fields (`solmath_stark::field::{F, G}`; `F` is `Quintic(pub [u32; 5])` with canonical limbs). The hash is SHA-256 behind `solmath_stark::Digest32` (`src/hash.rs`: `digest(parts)` and `digest_into(parts, out)`; the Solana program passes its syscall backend). solmath-stark depends only on solmath-fields in its normal build.

## Entry point

```rust
pub fn verify<H: Digest32, E: ConstraintEvaluator, Z: ZkWeights>(
    cfg: &Config, public: &[&[u8]], proof: &[u8], eval: &E, zk: &Z, hash: H,
) -> Result<(), Error>;
```

`cfg.validate()` runs first. `Error` has the variants of the V2 verifier error (`Parse`, `Semantic`, `Transcript`, `Relation`, `Merkle`, `Query`, `Allocation`) plus `Config`. An `Err` from the evaluator is reported as `Semantic`.

## (a) `Config`

Plain data (`Clone + Copy`, no const generics), so the AIR interpreter can build one from a parsed AIR description at run time. Fields:

| Field | Meaning | Payment (configuration 1) |
|---|---|---|
| `log_rows` | `n`; `2^n` rows, `n` sumcheck rounds; even, `8..=20` | 10 |
| `base_cols` | M31 columns in tree C1; claim columns `0..base_cols` | 27 |
| `c2_ext_cols` | quintic columns in tree C2 (at least 1); claim columns follow the base columns | 2 (`H1`, `H2`) |
| `c1_ext_cols` | quintic columns in tree C1 after the base lanes; claim columns come last | 1 (`D`) |
| `points[..num_points]` | opening points, in claim-set order; `points[0] = Current` | `[Current, Next, Xor(12)]` |
| `tau[..n/2]` | digit permutation between coefficient order and row order: `row = OR_d digit_d(j) << 2*tau[d]` | `[3, 4, 2, 0, 1]` |
| `pre_c2_challenges` | challenge rows before the C2-root row | 4 |
| `post_c2_challenges` | challenge rows from the C2-root row (inclusive) up to the rounds | 12 |
| `zk` | `Some(ZkLayout { mask_col })` enables the mask-sum row, the boundary claim and the mask claim set | `Some(mask_col = 29)` |
| `sumcheck_degree` | round polynomial degree; each round sends `sumcheck_degree` coefficients (the linear one is implied) | 27 |
| `log_blowup` | `b`; domain `2^(n+b)` points, `n + b <= 28` (`MAX_LOG_DOMAIN`) | 13 |
| `queries` | query fibres (at most 64) | 21 |
| `query_blocks`, `query_draws` | query sampler limits | 8, 64 |
| `ood_points`, `ood_max_attempts` | out-of-domain points (at most 4), attempts per point | 3, 16 |
| `slot_nodes` | multiproof node capacities of C1, C2, folded tree | `[347, 347, 307]` |
| `fold_log_arity` | the two folds; only `[2, 2]` is implemented | `[2, 2]` |
| `magic`, `variant` | proof header | `ASPIS5F5`, 2 |
| `seed_domain` | seed domain bytes | `UNPROVED:R1:PRIVATE-SALTED:SEMANTIC:FEE:V2` ‖ `v2-f5h-a2t-gaff-b21-q21-nk1` |
| `opening_domain` | opening-transcript domain bytes | `UNPROVED:V2:F5G:PRIVATE-SALTED:P3` |
| `air_binding` | `None` (V2 seed) or `Hash(air_hash)` | `None` to reproduce V2; `Hash(..)` in bound mode |

Derived quantities: `cols = base_cols + c2_ext_cols + c1_ext_cols` (at most 255); Merkle depth `n + b - 2` for all three trees; final message `2^(n-4)` elements of G; `n - 4` final-sumcheck rounds; claim sets `num_points + [zk]`; challenges `pre + post + [zk]`; semantic rows `challenges + n + 1` (at most `MAX_SEMANTIC_ROWS = 64`; this covers `n = 20` with a mask column and an independent zerocheck point, and up to 43 challenges at `n = 20`). The constraint degree enters only through `sumcheck_degree`, which must bound the degree of the zerocheck round polynomial of the circuit.

## (b) `ConstraintEvaluator`

```rust
pub trait ConstraintEvaluator {
    fn evaluate(&self, cfg: &Config, public: &[&[u8]], claims: &[F], point: &[F], challenges: &[F])
        -> Result<F, EvalError>;
}
```

This generalises `terminal_f5w24(stmt, claims: &[[F; 30]; 3], alpha: &[F; 10], wide: &[F; 17]) -> Result<F, ()>`:

- `claims`: `num_points * cols` values, point-major, `claims[p * cols + c]` = column `c` at the opening point of `points[p]`. The payment gets `claims[0..30]` at `alpha`, `claims[30..60]` at the successor point, `claims[60..90]` at the xor-12 point (the V2 `claims[0..3]`). The mask claim set (ZK) is not passed.
- `point`: `alpha`, `n` values, `point[0]` the most significant row bit. The opening point of `Next` is the carry-chain successor (`successor_point_f`), of `Xor(m)` the point with coordinates `n-1-k` replaced by `1 - x` for every set bit `k` of `m`.
- `challenges`: transcript order. Row `r < pre_c2_challenges` samples `challenges[r]`; the C2-root row samples `challenges[pre_c2_challenges]`; with ZK the last entry is the mask-row challenge `zeta`. Payment: `challenges[0..4]` = V2 `wide[13..17]`, `challenges[4]` = `wide[12]`, `challenges[5..17]` = `wide[0..12]` (the payment evaluator permutes).
- `public`: the public-input pieces passed to `verify`, unchanged.
- Return value `C`, the combined constraint value (including any `eq(z, alpha)` factor and the combination challenge: the core does not know which challenges form the zerocheck point).

The verifier calls `evaluate` exactly once per proof, after the last sumcheck round, and checks `final_claim == C` without ZK, or `final_claim == claim(mask_col at mask point) + zeta * C` with ZK (the V2 check `running == mask + wide[11] * terminal`). The initial sumcheck claim is 0 without ZK and the mask-row payload with ZK.

## `ZkWeights` (only when `cfg.zk` is `Some`)

```rust
pub trait ZkWeights {
    fn accumulate(&self, cfg: &Config, m: &mut [[F; 4]; 4], alpha: &[F], eq: &[F], k_mask: F);
}
```

`m` is all zero on entry (this is the first contribution to it). Adds the weights of the boundary claim (batching kind 0) and of the mask point (kind `1 + num_points`, coefficient `k_mask = kappa^(1 + num_points)`) to the 4x4 fold-position matrix of the final-sumcheck check, given the final equality table `eq` (`2^(n-4)` entries). The payment implementation is the V2 `accum_inactive_and_mask_f`. `NoZk` is the implementation for circuits without hiding; an AIR without ZK never needs this trait.

For a generic bytecode AIR, validate the description before using
`air.weights()` with its evaluator and configuration. The version 2 prefix
flag selects `masking::AirWeights::Prefix`. The evaluator gates the entire
result by `1 - alpha[0]` and the weights contract the final
`n (sumcheck_degree + 1)` coefficients of D with successive powers of the
round challenges. The boundary weights vanish. Flag 0 selects
`AirWeights::Disabled`, equivalent to `NoZk`. Both use the existing wire
slots. `Config.zk` alone carries no privacy guarantee.
[ZK-DESIGN.md](ZK-DESIGN.md) gives the fixed-tape experiment.

## (c) Transcript seed and AIR hash

The semantic transcript state starts as

- `AirBinding::None`: `H(seed_domain ‖ 0x00 ‖ u32le(len) ‖ public[0] ‖ … ‖ public[k-1] ‖ c1_root)`, which is the V2 seed (V2: `seed_domain = r1_wire::DOMAIN ‖ DOMAIN_TAG`);
- `AirBinding::Hash(h)`: `H(seed_domain ‖ 0x01 ‖ h ‖ u32le(len) ‖ public[0] ‖ … ‖ c1_root)`,

where `len` is the total length of the public pieces and `c1_root` the first 32 bytes of the semantic section. The AIR hash is absorbed once, here, before any challenge. For an AIR account, `h` is the SHA-256 of the registered AIR description (which includes the trace shape and protocol parameters from which the `Config` is built). For a hand-written circuit, `h = SHA-256("ASPIS-STARK-AIR1" ‖ Config::encode_into bytes ‖ circuit tag)`; configuration 1 provides `payment_air_hash()`.

Everything after the seed is as in V2:
- semantic row tags are `0xa0 + row` (at most `0xdf`);
- the opening transcript is started with `opening_domain ‖ variant`;
- the opening rows are 30 to 35, 49 and 50 onwards.

The opening transcript is a separate chain starting from `H(opening_domain ‖ variant ‖ semantic_state)`, so semantic rows numbered 30 or more do not collide with opening rows.

Batching (both modes): `claim = boundary + sum_p kappa^(1+p) <g, V_p> + sum_k kappa^(1+claim_sets+k) <g, V_ood_k>`. The boundary is at `kappa^0` and is zero without ZK.

## Domain size limit

The committed domain has `2^L` points, `L = n + b <= 28`. The fibre point of index `u < 2^(L-2)` is `g^(2^(30-L) + 16 rev26(u))`. The verifier evaluates it from:
- the `L = 23` tables `TABLE_A` and `TABLE_B` (for `u mod 2^21`);
- a 32-entry `TABLE_C` (for `u >> 21`; identity when `L <= 23`);
- one correction factor.

The order `2^31` of the circle group bounds `L` by 30. The limit 28 comes from the tables (fibre indices below `2^26`). Every index type is at least 32 bits: query positions and Merkle indices are `u32` masked to the depth `n + b - 2 <= 26`. `src/domain.rs` checks the formula for every `L` from 10 to 28.

## Test vectors and the switches they cover

`tests/vectors/` holds honest proofs written by the generic prover (commit named in `SOURCE.txt`). `tests/vectors.rs` accepts them with a hand-written evaluator of the same constraints.

| Switch | Honest accepting proof |
|---|---|
| `zk = None` | `fib_n8_b8_q16`, `fib_n10_b6_q12` |
| `zk = Some` with `NoZk` weights (zero mask) | `fib_n8_b8_q16_mask` |
| `zk = Some` with real weights (`PaymentZk`) | payment V2 proofs (`crates/aspis-stark-payment-tests`) |
| `AirBinding::Hash` | the three Fibonacci vectors; payment bound-mode proofs |
| `AirBinding::None` | payment V2 proofs |
| `RowOffset::Next` | all of the above |
| `RowOffset::Xor` | payment V2 proofs |
| `c1_ext_cols > 0` | payment V2 proofs |
| `c1_ext_cols = 0` | the Fibonacci vectors |
| `n = 8`, `n = 10` | Fibonacci; payment (`n = 10`) |
| `n + b` from 16 to 23 | Fibonacci (16), payment (23) |
| `n + b` from 24 to 28 | zero-trace proofs only (`tests/config2.rs`, `large_domains_zero_trace`) |

An honest proof with `n + b > 23` needs the AIR description validator (solmath-stark-air) to admit the new limit.

## (d) Public-input buffer

The public input is an opaque byte string given as a list of slices (so a caller can hash account data in place without copying). The core hashes it into the seed and hands the same slices to the evaluator. It attaches no meaning to it: the calling program decodes and checks the bytes (the Pool checks the payment statement, the live-lane snapshot and the afterstate), and the evaluator reads whatever values its constraints need from them. Configuration 1 passes `["ASF24V01", pay_bytes, meta(17 bytes), live_tree_bytes, afterstate_bytes]`, which reproduces the V2 seed.

## Lean model correspondence

The soundness model (`proofs/v2/starkgen/StarkGen/Config.lean`, worktree aspis-stark-sound) fixes V2's protocol shape: the fifteen-stage transcript order, exactly two folds, each four-to-one, and degree-two final rounds. Other fold counts or arities are outside the proved shape, and `Config::validate` rejects them (`fold_log_arity` must be `[2, 2]`). Registration calls `config::config_ok128(cfg)` after `validate`. That function is the computable 128-bit predicate from the Lean side; it admits no configuration until that predicate is ported.

| Rust (`Config` / derived) | `StarkGen.Config` | Payment (config 1) = Lean `v2` |
|---|---|---|
| `log_rows` | `n` | 10 |
| `sumcheck_degree` | `dR` | 27 |
| `cols()` = `base_cols + c2_ext_cols + c1_ext_cols` | `cols` | 30 |
| `claim_sets()` = `num_points` + (1 if `zk`) | `openings` | 4 |
| `ood_points` | `k` | 3 |
| `2^log_rows` | `dO` | 1024 |
| `2^(log_rows + log_blowup)` | `N₀` | 2^23 |
| `N₀ / 4` (first fold, fixed) | `N₁` | 2^21 |
| `N₁ / 4` (second fold, fixed) | `N₂` | 2^19 |
| `2^log_rows / 4 - 1` | `d₁` | 255 |
| `2^log_rows / 16 - 1` | `d₂` | 63 |
| `FOLD_ROUND_COEFFS` = 6 (fixed) | `dF` | 6 |
| `queries` | `q` | 21 |
| `final_rounds()` = `log_rows - 4` | `f` | 6 |
| evaluator (circuit): constraint lanes combined by theta | `lanes` | 33 |
| evaluator (circuit): helper sums | `helpers` | 4 |
| evaluator (circuit): copy links, link degree | `links`, `dLink` | 133, 24 |
| not in `Config` (analysis only) | `L`, `T₀..T₂`, `K₀..K₂`, `a`, `b`, `c` | see `v2` |

The structural conditions of `Config.WF` that the Rust fields determine are checked by `validate`: `rows` (`dO = 2^n`, by type), `fold₀`/`fold₁` (by the fixed arity), `cols_pos`, and `q_pos`. `lanes_pos` is a property of the circuit, checked when an evaluator is loaded. The thresholds, Johnson conditions, list bound and the error bound are numeric, and `config_ok128` decides them.

## Wire layout

All offsets follow from `Config` (`src/layout.rs`). `F` is 20 bytes (five `u32le` limbs), `G` 40 bytes.

1. Header (16): `magic` (8), `variant` (1), 7 zero bytes.
2. Semantic section: `c1_root` (32), then one record per semantic row, each `tag (1) ‖ u32le(size) ‖ payload`: challenge rows (tag 0, size 0) except the C2-root row (tag 1, 32 bytes); with ZK the mask-sum row (tag 2, one F); `n` round rows (tag 2, `sumcheck_degree` F); the claims row (tag 3, `claim_sets * cols` F, set-major).
3. OOD claims: `ood_points * cols` F (point-major).
4. With ZK: the boundary claim (one G).
5. First fold round (6 G), folded root (32), second fold round (6 G), final message (`2^(n-4)` G).
6. Openings, per query: C1 leaf (4 points x (`4*base_cols + 20*c1_ext_cols`)), C2 leaf (4 x `20*c2_ext_cols`), C1 salt (32), C2 salt (32), folded leaf (4 G), folded salt (32).
7. Multiproof nodes: three slots of `slot_nodes[i]` 32-byte nodes, zero padded.
8. Final-sumcheck certificate (`n - 4` rounds x 2 G), geometry hints (`queries` x 5 M31 inverses).
