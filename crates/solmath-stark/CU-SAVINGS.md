# `solmath-stark` sBPF v3 VERIFY CU savings ledger

Base revision: `2c4b8308ed4` (merge of `PIN-BASE:` `56137f09f2a`). Final code revision: `acbdf1f160d`.
Build recipe: `programs/solmath-stark-verifier/build-sbf.sh` (Solana platform-tools `v1.57`, `--arch v3`, fat LTO, 1 codegen unit, `opt-level = 2`, overflow checks off).
Translator toolchain: `charon 0.1.315`, `aeneas 0d21a9ec`, `RUSTUP_TOOLCHAIN=nightly-2026-09-17`, `--preset aeneas --mir built --sysroot default`.

No proof bytes, AIR IDs, account layouts, or verdicts changed. No Class C items (`C1–C6`) were implemented.

## Final before / after summary (all seven benchmark cases)

| Case | Before (`2c4b8308ed4`) | After (`acbdf1f160d`) | Saving (CU) | Saving (%) |
|---|---:|---:|---:|---:|
| `payment-v2-declared` | 1,090,131 | **991,009** | **-99,122** | **-9.09%** |
| `allowlist` (masked) | 919,457 | **800,727** | **-118,730** | **-12.91%** |
| `claim` (masked) | 991,548 | **864,639** | **-126,909** | **-12.80%** |
| `preimage` (masked) | 898,068 | **781,394** | **-116,674** | **-12.99%** |
| `range_check` (masked) | 1,000,267 | **870,213** | **-130,054** | **-13.00%** |
| `fib-n10-b13` | 542,474 | **495,954** | **-46,520** | **-8.58%** |
| `chain-n10-b13` | 847,847 | **763,608** | **-84,239** | **-9.94%** |

Total verifier ELF size dropped from `957,432` B (`41f570c0d3fa5882`) to **`935,856` B** (`da8eced110e93a2db7a840973927236221ca075822cc569472e8542aed0a068e`), a reduction of **`-21,576` B (`-2.25%`)**, with `0` stack-frame overflow diagnostics (`maxframe = 3,984` B, unchanged from base).

## Measured VERIFY CU progression (exact, per commit)

| Step | Commit | Verifier ELF bytes / sha16 | `payment-v2-declared` | `allowlist` | `claim` | `preimage` | `range_check` | `fib-n10-b13` | `chain-n10-b13` |
|---|---|---|---:|---:|---:|---:|---:|---:|---:|
| Base (`PIN-BASE:` merge) | `2c4b8308ed4` | 957,432 / `41f570c0d3fa5882` | 1,090,131 | 919,457 | 991,548 | 898,068 | 1,000,267 | 542,474 | 847,847 |
| **A1** (`masking::prefix_accumulate`) | `91f9b9eaa67` | 966,864 / `41d91e7bf0a6f835` | 1,090,125 | 870,530 | 942,621 | 849,141 | 951,340 | 542,473 | 847,846 |
| **A2** (`fold::lane_vals`) | `b8aa315e60a` | 967,040 / `bd4ea52d4f06b1a2` | 1,055,265 | 839,534 | 904,245 | 818,145 | 913,702 | 532,513 | 817,136 |
| **A4** (`masking::{declared,paired}`) | `0e2511be2f7` | 966,744 / `baebee2276c2f6ca` | 1,048,115 | 839,534 | 904,245 | 818,145 | 913,702 | 532,513 | 817,136 |
| **B1** (`heap::filled` `Vec::resize`) | `68b06733dc4` | 967,384 / `0cc8121c6ada388f` | 1,041,645 | 833,885 | 898,478 | 812,506 | 907,885 | 527,536 | 811,087 |
| **A5** (`merkle` padding & outline) | `92186fe6bcb` | 963,072 / `9e67f9d44c06a4f2` | 1,036,142 | 829,086 | 894,407 | 808,294 | 903,804 | 507,218 | 790,900 |
| Translator alignment (A1/A2/A4/A5) | `e6c366fc3d5` | 962,824 / `608cf1eebf80c123` | 1,034,686 | 827,739 | 893,050 | 806,947 | 902,457 | 506,861 | 789,444 |
| **A3** (`logup::side_sums*` flat loops) | `40c86669b1e` | 959,808 / `ee2bbf80f2c3bcc5` | 1,029,289 | 827,739 | 893,041 | 806,947 | 902,457 | 506,861 | 789,444 |
| **A6** (`fold::dot_slice_f` 3-pass conv9) | `22d0cfe5cb8` | 952,504 / `397c3c09f399fc7e` | 1,020,203 | 819,343 | 884,489 | 798,551 | 893,567 | 499,403 | 780,500 |
| **A7** (`verify::batch_claim` row-major) | `c0933928221` | 951,048 / `f617faf01a5f7a92` | 1,016,547 | 816,161 | 881,059 | 795,369 | 889,285 | 499,445 | 777,458 |
| **A8** (`semantic::round_eval` split_at) | `a2ccc77a8b2` | 950,632 / `ef6f4071a3bad1c5` | 1,013,543 | 813,017 | 877,921 | 792,225 | 886,168 | 497,983 | 774,421 |
| **A9** (`eval::dots` split_at + borrow-free) | `e6bd8033a62` | 949,568 / `bcf55d1f44537d42` | 1,005,606 | 812,893 | 877,467 | 792,340 | 886,008 | 497,970 | 774,394 |
| **A11** (`eval::run` outlined opcodes) | `2e79e87e6ad` | 948,136 / `bd2bde7a86b749a4` | 1,000,304 | 811,256 | 875,192 | 791,797 | 880,824 | 497,705 | 772,919 |
| **B2** (`domain::{cmul,doublem}` + `query_weight_mle_pairs`) | `0357da724c2` | 949,056 / `7639764e1110a98e` | 998,581 | 808,298 | 872,211 | 788,963 | 877,784 | 495,954 | 771,180 |
| **A12** (`poseidon` linear layers & `pos2_raw`) | `acbdf1f160d` | 935,856 / `da8eced110e93a2d` | 991,009 | 800,727 | 864,639 | 781,394 | 870,213 | 495,954 | 763,608 |
| **Cumulative delta (Base -> A12)** | | **-21,576 B** (0 frame overflows, max 3,984 B) | **-99,122 (-9.09%)** | **-118,730 (-12.91%)** | **-126,909 (-12.80%)** | **-116,674 (-12.99%)** | **-130,054 (-13.00%)** | **-46,520 (-8.58%)** | **-84,239 (-9.94%)** |

## Step-by-step details and verification receipts

Every committed code step passed the full release verification suite on `BUILD_HOST` inside a memory-capped scope (`MemoryHigh=6G`, `MemoryMax=8G`, `MemorySwapMax=0`):
- `cargo test --workspace --release` (`0` failures);
- `lean_agreement` across `6,628` distinct TSV vectors (`agreement.tsv` `6,144`, `active.tsv` `451`, `s12_domains.tsv` `33`, plus `payment.v1`, `payment.v2`, `b3_public_input_delta.tsv`, `0` disagreements);
- `aspis-stark-program` (source repository; not included here) full matrix + `ownmask` (`declared_transactions`) + `templates`;
- `declared_vectors` (`4,139` proof mutations and negative cases);
- zero sBPF stack-frame overflow diagnostics (`diag=0`, `maxframe=3984`).

Summary of implemented items:
- **A1** (`91f9b9eaa67`, `crates/solmath-stark/src/masking.rs`): mod-16 block folding via `x^16`, `[x, x^2, x^4, x^8]` segment starts, `Prepared::new(x)`, `run_block`, raw `[[u64; 5]; 16]` accumulators, `k_mask` factored to end. Delta: `-48,927` CU on all 4 masked templates, `-6` on payment, `-1` on `fib`/`chain`.
- **A2** (`b8aa315e60a`, `crates/solmath-stark/src/fold.rs`): split `lane_vals` into `#[inline(never)] butterfly_lane` and 3+2 limb-split `dot3_u32` + `dot2_u32`. Delta: `-34,860` payment, `-30,996` allowlist/preimage, `-38,376` claim, `-37,638` range_check, `-9,960` fib, `-30,710` chain.
- **A4** (`0e2511be2f7`, `crates/solmath-stark/src/masking.rs`): raw `[[u64; 5]; 16]` boundary/paired accumulators, `Prepared::new(k)` + `Prepared::new(x)`, `pow_small`, reusing `run_block`. Delta: `-7,150` payment, `0` others.
- **B1** (`68b06733dc4`, `crates/solmath-stark/src/heap.rs`): `out.resize(n, v)` after `try_reserve_exact` (ported from V2-PIN-10 `crates/aspis-core/src/r0/heap.rs`). Delta: `-6,470` payment, `-4,977` to `-6,049` others.
- **A5** (`92186fe6bcb`, `crates/solmath-stark/src/merkle.rs`): 32-byte word-wide `padding_check`, `padding_pair_check` delegating to two `padding_check` calls, `#[inline(never)]` on `parent_level`/`parent_pair_level` with hoisted slice bounds. Delta: `-5,503` payment, `-4,071` to `-4,799` templates, `-20,318` fib, `-20,187` chain.
- **Translator-shape alignment** (`e6c366fc3d5`, `crates/solmath-stark/src/{masking,fold,merkle}.rs`): replaced `chunks_exact`, `zip`, `enumerate`, `trailing_zeros`, and array destructuring with plain `while`/`split_at` loops. Unblocked `fold::lane_vals` and `fold::butterfly_lane` in Aeneas and saved an additional `-357` to `-1,456` CU across all 7 cases.
- **A3** (`40c86669b1e`, `crates/solmath-stark-air/src/logup.rs`): flattened `side_sums` and `side_sums_runs` into single-loop `split_at` helpers (`accum_run`, `reduce_side_windows` in-place into `&mut [F; 64]`, outlined `dot_push`, early condition check). Unblocked full `logup.rs` in Charon/Aeneas with zero `--opaque`. Delta: `-5,397` payment, `-9` claim, `0` others.
- **A6** (`22d0cfe5cb8`, `crates/solmath-stark/src/fold.rs`): shared 3-pass zero-spill `conv9` quintic dot product `dot_slice_f` (with 2x delayed folds on `c0/c1/c7/c8`), split `line_sums_half_g` into `butterfly_folded_half` + contiguous `line0`/`line1` calls to `dot_slice_f`, borrow-free `joint_base_g_inner`, and single-buffer `[F; 128]` reuse in `final_message_at_g`. Unblocked both `line_sums_half_g` (no longer opaque) and `joint_base_g`. Delta: `-9,086` payment, `-7,458` to `-8,944` others.
- **A7** (`c0933928221`, `crates/solmath-stark/src/verify.rs`): borrow-free `batch_claim_inner`, row-major `split_at(20)` Horner helpers (`init_ood_row`, `horner_ood_row`, `horner_val_row`), fused single scratch allocation, reusing `fold::dot_slice_f`. Unblocked `verify::batch_claim`. Delta: `-3,656` payment, `-3,042` to `-4,282` templates/chain, `+42` fib (noise on 1-column circuit).
- **A8** (`a2ccc77a8b2`, `crates/solmath-stark/src/semantic.rs`): split `round_eval` into forward `split_at(20)` check+sum and `#[inline(never)] horner_round_bytes` reverse `split_at(20)` loop; replaced `chunks_exact(20).enumerate()` in `decode_f_slice` with `split_at(20)`. Delta: `-3,004` payment, `-3,037` to `-3,144` templates/chain, `-1,462` fib.
- **A9** (`e6bd8033a62`, `crates/solmath-stark-air/src/eval.rs`): borrow-free `dots(bytes, const_at, ...)`, `split_at` loops (`dots_accum_k`, `dots_fold_k`), hoisted `x0..x4`. Unblocked `eval::dots`. Delta: `-7,937` payment, `-13` to `-454` others (`+115` preimage, recovered in A11/B2/A12).
- **A10** (measured, reverted — `crates/solmath-stark/src/weights.rs:PointWeights::at_table_g`): splitting into 3 borrow-free helpers saved only `-384` CU on payment (`0.04%`) and `-70` CU on the other 6 cases (far below the `0.3%` / `3,270` CU cutoff); outlining `dot3_f`/`dot3_gf`/`mul_g`/`scale_g` regressed CU by `+686` to `+1,242`. Reverted cleanly.
- **A11** (`2e79e87e6ad`, `crates/solmath-stark-air/src/eval.rs`): outlined length-guarded `op_mul`, `op_sqr`, `op_sqsub`, `op_mulc`, `op_addc`, `op_mulp`, `op_fma`, `op_pack4`, `op_pma`, `op_sum`, `op_linc` (with `split_at` loops in `op_sum`/`op_linc`/`lanes`), slice-advancing `code = &code[step..]` in `run_inner`, and borrow-free `#[inline(always)]` inner wrappers (`check_publics_inner`, `run_inner`, `combine_inner`) plus borrow-free `selsum`/`do_pos2`/`do_logup`. Resolved all remaining Aeneas failures in `eval.rs` (`0` errors). Delta: `-5,302` payment, `-5,184` range_check, `-2,275` claim, `-1,637` allowlist, `-1,475` chain, `-543` preimage, `-265` fib.
- **B2** (`0357da724c2`, `crates/solmath-stark/src/{domain,fold}.rs`): single-`mod64` `domain::doublem`, 2-`mod64` `domain::cmul` (down from 6 `mod64`s), and `query_weight_mle_pairs` using `[F; MAX_QUERIES]` + 3-pass `dot_slice_f` with hoisted slice bounds. Delta: `-1,723` payment (breaking `1,000,000` CU), `-2,834` to `-3,040` templates, `-1,751` fib, `-1,739` chain.
- **A12** (`acbdf1f160d`, `crates/solmath-stark-air/src/poseidon.rs`): borrow-free `(b, at)` helpers (`internal_linear_raw`, `eval_leading`, `eval_full`, `eval_quad`, `eval_double`, `pos2_raw`) resolving all 4 `PoseidonParams` translation blockers, limb-outer `external_linear` (`192` B stack vs `1,120` B), hoisted shift and round-constant slices, outlined `add_pow5`, and hoisted `Prepared::mul_add` in `pos2_raw` replacing `DenseDot::push`. Resolved all 4 Aeneas failures in `poseidon.rs` (`0` errors). Delta: `-7,569` to `-7,572` CU across all 6 Poseidon circuits, `0` fib, and `-13,200` B ELF size.

## Static compute ceilings (`crates/solmath-stark-air/src/cu.rs`)

Static ceilings in `cu.rs` were left **unchanged** (every measured VERIFY cost fell strictly further below its existing ceiling). Every circuit in `ownmask`, `templates` (all 8 masked and unmasked rows), and `matrix` (all 5 verified circuits) passes with `0` violations:

| Case | Final measured VERIFY CU | Static ceiling (`cu.rs`) | Margin (CU) | Margin (%) |
|---|---:|---:|---:|---:|
| `payment-v2-declared` | 991,009 | 1,306,362 | +315,353 | +31.8% |
| `allowlist` (masked) | 800,727 | 1,070,128 | +269,401 | +33.6% |
| `claim` (masked) | 864,639 | 1,139,822 | +275,183 | +31.8% |
| `preimage` (masked) | 781,394 | 1,045,087 | +263,693 | +33.7% |
| `range_check` (masked) | 870,213 | 1,154,289 | +284,076 | +32.6% |
| `fib-n10-b13` | 495,954 | 610,859 | +114,905 | +23.2% |
| `chain-n10-b13` | 763,608 | 961,824 | +198,216 | +26.0% |

(Other matrix/template rows also remain strict upper bounds: unmasked `allowlist` `757,810 < 895,721`, `claim` `805,378 < 941,833`, `preimage` `631,747 < 733,853`, `range_check` `709,741 < 831,465`, `fib-n12-b13` `677,614 < 764,474`, `chain-n10-b14` `775,968 < 974,815`, `payment-n10-b13` `959,447 < 1,183,937`.)

## Verifier ELF size and largest stack frames (`acbdf1f160d`)

- Final ELF: `solmath_stark_verifier.so`, **`935,856` B** (`-21,576` B vs `957,432` B at base `2c4b8308ed4`)
- SHA-256: `da8eced110e93a2db7a840973927236221ca075822cc569472e8542aed0a068e`
- Stack-frame overflow diagnostics: `0` (sBPF limit `4,096` B)

Top 15 stack frames (measured by `build-sbf.sh` from disassembly `r10` accesses):

| Frame (B) | Function |
|---:|---|
| 3,984 | `solmath_stark::ok128::upper_le_pow2` |
| 3,312 | `solmath_stark::weights::PointWeights::at_table_g` |
| 2,864 | `solmath_stark::fold::final_message_at_g` |
| 2,744 | `solmath_stark_air::logup::side_sums_runs` |
| 2,432 | `solmath_stark_air::validate::validate_impl` |
| 2,424 | `solmath_stark_air::logup::side_sums` |
| 2,296 | `solmath_stark::verify::verify_inner` |
| 1,968 | `solmath_stark_air::logup::logup` |
| 1,936 | `solmath_stark_air::eval::do_pos2` |
| 1,904 | `solmath_stark_verifier::process_verify` |
| 1,784 | `solmath_stark_air::logup::window_values` |
| 1,712 | `solmath_stark::fold::joint_base_g_inner` |
| 1,616 | `solmath_stark::fold::finish_relation_round_g` |
| 1,616 | `solmath_stark::masking::declared` |
| 1,528 | `solmath_stark_air::poseidon::pos2_raw` |

## Charon + Aeneas translation summary

Full before/after tables are recorded in `crates/solmath-stark/CU-PROFILE.md`:
- `solmath-stark`: opaque local functions `6 -> 5` (`fold::line_sums_half_g` unblocked), failing function bodies `12 -> 9` (`fold::lane_vals`, `fold::joint_base_g`, `verify::batch_claim` unblocked), Lean defs `462 -> 549`, external axioms `87 -> 85`, `0` new failures.
- `solmath-stark-air`: opaque local functions `2 -> 0` (zero `--opaque` flags; `logup::side_sums` and `logup::side_sums_runs` unblocked), failing function bodies `25 -> 16` (all 5 `eval.rs` and all 4 `poseidon.rs` failures resolved), Lean defs `552 -> 653`, external axioms `84 -> 82`, `0` new failures.
