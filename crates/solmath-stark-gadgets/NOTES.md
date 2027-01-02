# Implementation notes and interface status

## Status of round-1 interface requests

Requests 1 through 5 from round 1 have been implemented in `crates/solmath-stark-circuit` and verified against the 240-random-circuit differential gate (both overflow-check modes) and registration rules S8 to S11:

1. **Tuple copy links (`Circuit::copy_tuple`, `Circuit::copy_tuple_when`)** — implemented in `circuit.rs`, `check.rs`, `compile.rs`. Packs contiguous and non-contiguous column slices into LogUp `lanes` with overlap reuse, emits `Window::Concat` when both halves already exist, loads consecutive runs with `LDCOLS`, and supports public-bit gating (`cond = 1 / 2`).
2. **Public-block and constant-block dot contraction (`Circuit::bind_blocks`, `DOTS` lowering)** — implemented in `circuit.rs`, `native.rs`, `check.rs`, `compile.rs`, `report.rs`. Lowers `K`-element (`1 <= K <= 16`) public and constant block terms (with optional bit gates) to one `DOTS` instruction (`flags = 1`), populates and deduplicates `desc.consts`, and packs the `K` lane errors into `ceil(K / 4)` emitted lanes.
3. **Disjoint-row constraint packing** — implemented in `compile.rs` (`pack_disjoint_chunks`). Computes sound exact-0/1 and over-approximated Boolean-row supports bottom-up over the DAG (`n <= 16`) and packs chunks with pairwise disjoint supports into shared `PMA`/`FMA` lanes by First-Fit Decreasing.
4. **Bit-typed public inputs (`Circuit::public_bit`, `SEL` lowering)** — implemented in `circuit.rs`, `check.rs`, `codegen.rs`, `compile.rs`. Marks bit publics as `pub_type = 1`, checks `< 2` in `Circuit::check`, and lowers `p * x`, `(1 - p) * x`, `b + p * (a - b)`, `a - p * (a - b)`, and `p * a + (1 - p) * b` to `Instr::Sel`.
5. **`SELPROD` + `MUL` row-selector fallback** — implemented in `compile.rs`. When no copy table is present, compares static CU cost of `ROWSEL` against `SELPROD` + `MUL` (checking both `n / 2` and `nl = 4` to share `POS2`'s `selprod_low(4)` block) and switches whenever cheaper within register headroom.
6. **AIR format v2: LogUp membership lookups for range checks** — open format-level request (not part of format v1). Savings estimates remain in `README.md`.

### Before/after verify ceiling across all five steps (CU, static verifier bound)

| Stage | `gadget_payment` | `allowlist` | `claim` | `preimage` | `range_check` |
|---|---:|---:|---:|---:|---:|
| Baseline (round 1 / step 1) | 2,116,270 | 1,158,529 | 1,152,400 | 768,100 | 882,985 |
| + `copy_tuple` / `copy_tuple_when` | 1,680,717 | 1,158,529 | 1,009,245 | 768,100 | 882,985 |
| + `bind_blocks` (`DOTS`) | 1,396,130 | 1,158,529 | 1,009,245 | 768,100 | 882,985 |
| + Disjoint-row constraint packing | 1,376,959 | 1,155,782 | 1,005,494 | 767,348 | 881,512 |
| + `public_bit` (`SEL`) | 1,363,701 | 1,155,782 | 1,005,494 | 767,348 | 881,512 |
| + `SELPROD`+`MUL` fallback | 1,363,701 | 938,123 | 1,005,494 | 767,348 | 875,894 |
| **Total delta** | **-752,569** | **-220,406** | **-146,906** | **-752** | **-7,091** |

## Witness masking (`FLAG_PREFIX`, format version 2) checklist for templates

Checked against `AIR-FORMAT.md` section 3.1.1 and `validate.rs` on branch `solmath-stark-air` so the four templates can be switched to prefix masking once format v2 lands in this branch:

1. **Compiler & prover plumbing (`solmath-stark-circuit`)**:
   * Expose a `masked: bool` compilation flag that sets `desc.masked = true` (version 2, `FLAG_PREFIX = 1`).
   * Allocate reserved C2 masking columns `U, V` disjoint from every `LDCOL`/`LDCOLS` (`col + m <= n_cols - 3`): set `n_c2 = if has_copies { 4 } else { 2 }` instead of `2 / 1` (keeping LogUp helpers `h_1, h_2` at `n_base .. n_base + 2` and `U, V` at `n_base + n_c2 - 2 .. n_base + n_c2`, with `D = mask_col = n_cols - 1`).
   * Account for `gate_0 = 1` (`sumcheck_degree` +1, e.g., `27 -> 28` for `POS2`), `MASK_GATE = 500 CU` in the interpreter ceiling, and `mask_cost` in `verify_ceiling`; pass `air.weights()` and `masked = true` in `prove.rs`.
   * `tau = (0..n/2)` already satisfies `tau[0] = 0 != n/2 - 1` for all `n >= 8`.
2. **Row count and rank inequalities per template** (`N/2 - 1 >= 5p + 4q` and `N >= n (sumcheck_degree + 1) + p - 1 + 4q`, with `p = n_open + 1 + ood_points` and all active rows / copy endpoints `< N/2`):
   * `allowlist` (default `depth = 20`): uses 21 blocks = 336 rows `< 512 = N/2` at `N = 1024`; rank RHS `10 * 29 + 4 + 76 = 370 <= 1024`. Stays at `1,024` rows (`n_c2: 1 -> 2`). General configs should size `rows(2 * 16 * total_blocks)`.
   * `claim` (default `depth = 20`): uses 22 blocks = 352 rows `< 512 = N/2` at `N = 1024`; `copy_tuple` endpoints are rows `0` and `16` (`< 512`); rank RHS `370 <= 1024`. Stays at `1,024` rows (`n_c2: 2 -> 4`). General configs should size `rows(2 * 16 * total_blocks)`.
   * `preimage` (default `len = 10`): at `N = 256` (`n = 8, q = 18, ood = 1, deg = 28`), rank RHS is `8 * 29 + 3 + 72 = 307 > 256`, which `validate` rejects (`Error::Masking`). Must bump trace height from `256` to `1,024` rows (`rows(1024.max(2 * 16 * blocks))`) and `n_c2: 1 -> 2`.
   * `range_check` (default `bits = 30`): same rank bound (`307 > 256` at `N = 256`, `deg = 28`). Must bump trace height from `256` to `1,024` rows (`rows(1024.max(2 * 16 * blocks))`) and `n_c2: 1 -> 2`. All 5 vertical value rows (`0..4`) are `< 512`.

## Test status

| Test suite | Status | Scope |
|---|---|---|
| `crates/solmath-stark-circuit/tests/differential.rs` | Passing (5 tests, overflow checks on & off) | 240 random circuits (245,760 rows), 6 demos (24,576 rows), `copy_tuple`/`copy_tuple_when`, `bind_blocks` (`DOTS`), `public_bit`/`SEL`, and registration rules S8 to S11 |
| `crates/solmath-stark-circuit/tests/{api_shape,demos,fib_e2e}.rs` | Passing (9 tests) | API shape, 6 demo circuits E2E, Fibonacci E2E |
| `crates/solmath-stark-gadgets/tests/templates.rs` | Passing (5 tests) | Domain distinctness + compile, cost report, prove, verify, and tamper tests for `allowlist`, `claim`, `preimage`, `range_check` |
| `crates/solmath-stark-gadgets/tests/{basic,poseidon,merkle,e2e}.rs` | Passing (28 tests) | All basic, amount, Poseidon2, Merkle, and E2E gadget suites |
| `crates/solmath-stark-gadgets/examples/template_*.rs` | Passing (4 binaries, 20–31 lines each) | Runnable template examples with prove, verify, and tamper refusal |
| `crates/solmath-stark-gadgets/examples/{allowlist,transfer,hash_chain}.rs` | Passing (3 binaries) | Custom gadget-composed examples |
| `aspis-stark-gadgets-payment-tests/tests/payment_from_gadgets.rs` (source repository; not included here) | Passing (3 tests) | 6 real V2 fixtures, 15 mutation cases, cost breakdown vs `payment_air()` (`1,363,701 CU <= 1,390,000 CU`), E2E prove/verify/tamper for transfer and withdrawal |
