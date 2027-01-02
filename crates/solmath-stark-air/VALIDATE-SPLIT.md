# `validate.rs` split for Charon / Aeneas translation

Refactor of `crates/solmath-stark-air/src/validate.rs` from the 835-line `validate_impl` at commit `d13ac37aa2b` into rule-level helper functions (split commit `61595b9a909`, differential oracle test commit `432bf2a86fc`).

## Structural changes

1. **Flat, single-phase rule functions**: `validate_impl` is reduced to a 12-line dispatcher calling one function per registration phase (`parse_view`, `check_shape`, `check_protocol`, `check_publics`, `check_constants`, `check_poseidon`, `check_rowsets`, `check_tables`, `check_program`, `finalize_validation`), with each instruction family and loop body extracted into its own helper (all functions under ~55 lines).
2. **Elimination of nested-loop returns and outer-loop continues**: `check_rowset`, `check_table`, and `check_runs` previously failed Aeneas (`Continue to outer loops` / `Returns inside of nested loops`). Every nested loop is now a flat single-loop helper; `check_rowset_lo`, `check_rowset_hi`, and `row_is_active` use a boolean loop-termination flag so no `return` occurs inside a loop with trailing operations.
3. **Borrow-free metadata snapshot (`AirMeta`) and owned `ProgState`**: `Air<'a>` holds `bytes: &'a [u8]`, so passing `&Air` into any `while` loop triggered Aeneas's `Joining region abstractions containing shared loans whose shared value contains borrows is not supported yet`. Loop helpers now take `(b: &[u8], m: &AirMeta)` where `AirMeta` is a `Copy` struct with no borrows. `ProgState` owns `def`, `deg`, `ledger`, `open_kind`, and `tables: [TableView; 4]` (replacing `[Option<TableView>; 4]`, which triggered Aeneas's enum-array expansion error, and removing `Checker`'s `&'a mut Option<u16>` field). `loc: &mut Located` is passed explicitly.
4. **Replacement of `const TRACK: bool` with runtime `track: bool`**: With `const TRACK: bool`, Aeneas raised `[Error] Unreachable` on the seven phase helpers whose first statement assigned `loc.section` / `loc.offset` inside `if TRACK { ... }`. Replacing `const TRACK: bool` with a plain `track: bool` parameter eliminates all seven errors while keeping `validate` (`track = false`) and `validate_located` (`track = true`) identical in signature and behaviour. Under the sBPF release build (`LTO=fat`, `codegen-units=1`, `opt-level=2`), LLVM folds `track = false` away on-chain.
5. **Removal of closures and trait objects**: Removed the `lmax` closure in `pos2_degree` (previously untranslatable in Aeneas), replaced `.map_err(|e| (e, loc))` in `validate_located` with a `match`, replaced `cu::instruction_parts(&air, ins, &mut |p, gate, e| ...)` (`&mut dyn FnMut`) with plain `instr_cu` / `cu_linc` / `cu_dots` / `cu_lanes` helpers over `cu::*` constants and functions, and replaced `Air::alignment` / `Air::is_active` iterator calls with plain `while`-loop helpers `active_alignment` / `row_is_active`. Replaced `u8::saturating_mul` in `dscale` with explicit `u16` clamping.

## Rust function to Lean predicate table

Lean references are in `proofs/v2/starkgen/StarkGen/Bytecode/Checks.lean` and `Syntax.lean`.

| Rust function (`src/validate.rs`) | Rule / section (`AIR-FORMAT.md`) | Lean predicate (`Checks.lean` / `Syntax.lean`) |
|---|---|---|
| `parse_view` | Rule 1, §3.1 (framing, lengths) | Decoded prior to `Description` (`Syntax.lean`) |
| `check_shape`, `opening_param_ok`, `check_opening_distinct`, `check_openings`, `check_tau` | Rule 2, §3.2 (Shape) | `shapeOk`, `openingOk`, `layoutOk`, `alignedOpening` |
| `active_alignment`, `row_is_active` | §3.2 / §3.8 (active intervals) | `aligned`, `containsRow` |
| `check_protocol`, `check_protocol_core`, `check_protocol_masking`, `check_protocol_domains` | Rule 2, §3.3 (Protocol, masking) | `protocolOk`, `prefixOk`, `paddingFits`, `formatOk` (`seedLen`, `slotNodes`) |
| `check_publics`, `check_public_types` | Rule 2, §3.4 (PublicInputs) | `pubsOk` |
| `check_constants`, `check_constant_values` | Rule 2, §3.5 (Constants) | `constsOk` |
| `check_poseidon`, `check_poseidon_rc`, `check_poseidon_shifts` | Rule 2, §3.6 (Poseidon2) | `poseidonOk` |
| `check_rowsets`, `check_rowset`, `check_rowset_groups`, `check_rowset_lo`, `check_rowset_hi`, `lo_lex_lt`, `check_rowset_order`, `check_rowset_disjoint_from`, `check_rowset_disjoint`, `lists_intersect_u8`, `lists_intersect_u16` | Rule 2, §3.7 (RowSets) | `rowSetOk`, `splitOk`, `strictInc`, `lexLt`, `RowSet.rows.Nodup` |
| `check_tables`, `check_table`, `check_windows`, `check_entry`, `check_table_entries`, `check_runs`, `check_runs_loop`, `check_run_entries` | Rule 2, §3.8 / §3.8.1 (LogUpTables) | `tableOk`, `windowsOk`, `entryOk`, `keyLt`, `compileRuns` |
| `check_sref`, `check_bref`, `check_bit_pub`, `check_gate`, `sref_max` | Rules 2, 8, 9 (operands) | `srefOk`, `brefOk`, `Description.isBitPub`, `gateOk`, `smax` |
| `ProgState` (`new`, `read`, `read_block`, `check_out`, `write`, `write_block`), `overlaps` | Rules 4–7 (registers, def/use, aliasing) | `Walk`, `Walk.init`, `reads`, `writes`, `multiOut`, `disjointL`, `blockDeg` |
| `dget`, `dset`, `max8`, `sadd8`, `dmax`, `dadd`, `dscale`, `opening_degree`, `full_degree`, `selprod_degree`, `pos2_degree`, `logup_degree` | Rule 11, §6 (degree arithmetic) | `Deg`, `dmax`, `dadd`, `dscale`, `openingDeg`, `pos2Deg`, `logupDeg` |
| `check_program`, `walk_program`, `instr_min_len`, `step_instruction` | Rules 3–10, §4 (program walk) | `validOk` (program header), `walk`, `walkStep`, `walkGood` |
| `step_arith_bin`, `step_sqr`, `step_arith_const`, `step_fma`, `step_pack4`, `step_pma`, `read_sum_terms`, `step_sum`, `read_linc_terms`, `step_linc` | §4.1 (arithmetic ops) | `walkGood`, `operandOk`, `outDeg` (arithmetic cases) |
| `step_ldcol`, `step_ldcols`, `step_ldpub`, `step_ldch`, `step_ldchs`, `step_ldk` | §4.2 (loads, reserved-col check) | `walkGood`, `operandOk`, `outDeg`, `prefixOk` (reserved columns) |
| `step_mulp`, `step_sel` | §4.3 (public-input ops) | `walkGood`, `operandOk`, `outDeg` (`mulp`, `sel`) |
| `step_emit` | §4.4 (output ops) | `walkStep` (`emit`, `emitsum`) |
| `step_selprod`, `step_rowsel`, `step_selsum` | §4.5 (selector ops) | `walkGood`, `operandOk`, `outDeg` (`selprod`, `rowsel`, `selsum`) |
| `check_dots_terms`, `step_dots`, `check_lanes_terms`, `step_lanes`, `check_pos2_inputs`, `write_pos2_outputs`, `step_pos2`, `check_logup_blocks`, `check_logup_reps`, `step_logup` | §4.6–§4.8, §4.10 (macro ops) | `walkGood`, `operandOk`, `outDeg` (`dots`, `lanes`, `pos2`, `logup`) |
| `instr_cu`, `cu_linc`, `cu_dots`, `cu_lanes` | Rule 12, §7 (static CU ceiling) | Omitted from `Registered` (resource bound only) |
| `finalize_validation`, `check_flags_and_emits`, `compute_degree_bound`, `check_one_table_links`, `check_table_links`, `check_soundness_counts` | Rules 10–13, S11 | `formatOk` (`lanesOk`, `runs`), `degreeBound`, `gateDegree`, `s11`, `prefixOk` (table active rows), `linksCount`, `linkDegreeCount`, `validOk` (counts) |
| `separate_init`, `check_scope_domains`, `check_scope_domains_air` | S12, §5.1 (transcript domain separation) | `s12`, `separateInit`, `frameLengths`, `reserved`, `boundSeedSize`, `unboundSeedSize`, `openingSize` |
| `validate`, `validate_located`, `validate_impl` | §5 top-level entry points | `validOk` + `s11` + `s12` (plus framing and CU ceiling) |

## Equivalence evidence

1. **Workspace test suites exercising registration** (all exit `0`, `--release`):
   - `solmath-stark-air --features builder`: 78 passed, 0 failed (`lib`: 2, `fib`: 5, `negative`: 26, `ok128`: 6, `poseidon_chain`: 3, `register`: 21, `review_a_interpreter`: 4, `review_a_parser`: 4, `review_a_registration`: 6, `review_a_verifier`: 1).
   - `solmath-stark-explain`: 28 passed, 0 failed (`description_fuzz`: 1, `description_rules`: 16, `proof_cases`: 9, `proof_flips`: 2).
   - `solmath-stark-circuit`: 22 passed, 0 failed (`api_shape`: 2, `demos`: 6, `differential`: 5, `fib_e2e`: 1, `v2_features`: 8).
   - `solmath-stark-gadgets`: 38 passed, 0 failed (`basic`: 9, `e2e`: 5, `merkle`: 6, `poseidon`: 8, `review_c_circuits`: 1, `review_c_counting`: 1, `s9_positive`: 3, `templates`: 5).
   - `aspis-stark-air-payment-tests` (source repository; not included here): 10 passed, 0 failed (`ceiling_bench`: 1, `payment_diff`: 6, `payment_scope`: 2, `sparse_layout`: 1).
   - `solmath-stark-prover` (`air_fib`, `air_chain`, `masking`): 4 passed, 0 failed.
   - `aspis-stark-program` (source repository, not included here; `air_compat`, plus LiteSVM `masked` and `sparse` on post-split ELF): 7 passed, 0 failed (`air_compat`: 1, `masked`: 3, `sparse`: 3).
2. **Rust-vs-Lean differential vector suite** (`examples/lean_agreement.rs --release`, exit `0`):
   - `agreement.tsv` (`sha256=a344c9fd...`): 6,144 cases (3,114 accept, 3,030 reject), **0 disagreements**.
   - `active.tsv` (`sha256=837ae597...`): 451 cases (144 accept, 307 reject; S9 delta cases 448–450 all `Err(Error::ScopeHelperAlias)`), **0 disagreements**.
   - `payment.v1` (9,260 B, `sha256=1c386467...`): accept, `n_emit = 33`, `degree = 27`, **0 disagreements**.
   - `payment.v2` (8,967 B, `sha256=b87c089a...`): accept, `n_emit = 33`, `degree = 27`, **0 disagreements**.
   - `tests/vectors/b3_public_input_delta.tsv` (`sha256=f49a164d...`): 7 cases (2 accept, 5 stricter-Rust `Err(Error::PublicTypes)`), **0 mismatches**.
   - Total distinct TSV vectors: **6,595**, total disagreements: **0**.
3. **Verbatim-oracle differential test** (`crates/solmath-stark-air/tests/validate_diff.rs`, `--features builder --release`, exit `0`, 2.11 s):
   - Preserves pre-split `validate_impl` (commit `d13ac37aa2b`) verbatim under `#[cfg(test)] mod oracle` and asserts exact equality of both `validate(bytes)` (`Result<Info, Error>`) and `validate_located(bytes)` (`Result<Info, (Error, Located)>`).
   - Inputs tested: **240,379** (`80,033 Ok`, `160,346 Err`, **27 distinct `Error` variants**, all **9 `Located.section` values**), covering 10 constructed fixture descriptions spanning all v1/v2 flags and opcodes, every truncation and extension, exhaustive single-byte mutations across all fixtures and `payment.v1`/`payment.v2`, 100,000 deep multi-byte mutations, 30,000 random and magic-prefixed buffers, all 6,595 Lean TSV vectors, and all 7 B3 delta vectors. **0 disagreements**.
4. **AIR IDs unchanged**: `aspis-stark-program --test air_compat` (`devnet_and_suite_air_ids_unchanged`) and `aspis-stark-air-payment-tests --test payment_scope` (`payment_satisfies_s8_to_s11`) both pass, confirming every example and payment (`payment_v1`, `payment_v2`, `declared_payment`) retains its exact byte length and SHA-256 AIR ID.

## On-chain sBPF check (before vs after)

Built with `programs/solmath-stark-verifier/build-sbf.sh` (Solana platform-tools `v1.57`, `--arch v3`, `LTO=fat`, `codegen-units=1`, `opt-level=2`, `overflow-checks=false`, `-j2`, `MemoryMax=8G`, `MemorySwapMax=0`).

### ELF size and largest stack frames (4,096-byte limit)

| Metric | Before (`d13ac37aa2b`) | After (`61595b9a909`) | Delta |
|---|---:|---:|---:|
| `solmath_stark_verifier.so` size (B) | 928,592 | 954,640 | +26,048 (+2.80%) |
| ELF SHA-256 prefix (Linux x86_64 build) | `f007a79c8013592d` | `4c2e036223b407c8` | — |
| Stack frame overflows (`diag`) | 0 | 0 | 0 |
| Largest frame (`ok128::upper_le_pow2`) | 3,984 B | 3,984 B | 0 B |
| 2nd frame (`PointWeights::at_table_g`) | 3,312 B | 3,312 B | 0 B |
| `validate::validate_impl` frame | 3,016 B | 2,360 B | -656 B |
| `validate::pos2_degree` frame | 1,400 B | 1,288 B | -112 B |
| `validate::walk_program` frame | — (inlined) | 1,176 B | new |
| `validate::check_tables` frame | — (inlined) | 1,048 B | new |
| Build wall time / peak RSS / swap | 33.27 s / 412,496 KiB / 0 | 4.83 s / 194,060 KiB / 0 | — |

### `REGISTER_AIR` compute units (measured in LiteSVM 0.16.0)

Every description's AIR ID and stored static `VERIFY` ceiling are identical before and after.

| Description | Bytes | Before TX CU (Verifier CU) | After TX CU (Verifier CU) | Delta CU (%) | AIR ID prefix |
|---|---:|---:|---:|---:|---|
| `fib-n10-b13` | 327 | 103,685 (103,629) | 103,215 (103,159) | -470 (-0.45%) | `8cf3434275bf97e6` |
| `fib-n12-b13` | 328 | 105,521 (105,465) | 105,071 (105,015) | -450 (-0.43%) | `ce99a2cdec7c8fea` |
| `chain-n10-b13` | 2,275 | 236,702 (236,646) | 217,477 (217,421) | -19,225 (-8.12%) | `2644f1aaace1e4a7` |
| `masked-fib-prefix` | 327 | 104,209 (104,153) | 103,736 (103,680) | -473 (-0.45%) | `d755afa7c345917d` |
| `masked-chain-prefix` | 2,275 | 237,196 (237,140) | 217,985 (217,929) | -19,211 (-8.10%) | `e477b38be97a779d` |
| `allowlist-default` | 2,367 | 238,576 (238,520) | 218,353 (218,297) | -20,223 (-8.48%) | `4967f2a6461219a3` |
| `allowlist-unmasked` | 3,277 | 322,615 (322,559) | 292,732 (292,676) | -29,883 (-9.26%) | `18c481e48093afe2` |
| `claim-default` | 2,761 | 307,856 (307,800) | 273,127 (273,071) | -34,729 (-11.28%) | `ed69f4d494152170` |
| `claim-unmasked` | 3,666 | 385,426 (385,370) | 341,927 (341,871) | -43,499 (-11.29%) | `32ad1de45588921d` |
| `preimage-default` | 1,443 | 167,010 (166,954) | 156,111 (156,055) | -10,899 (-6.53%) | `fd6f9e7e62f301a7` |
| `range-check-default` | 3,367 | 291,463 (291,407) | 263,826 (263,770) | -27,637 (-9.48%) | `f2cb13f17cc16a34` |
| `fib-129-interval` | 421 | 98,611 (98,555) | 97,167 (97,111) | -1,444 (-1.46%) | `274afe07a3b055d7` |
| `fib-900-interval` | 440 | 112,262 (112,206) | 110,660 (110,604) | -1,602 (-1.43%) | `618192a5e68c372c` |
| `fib-512-runs` | 341 | 101,477 (101,421) | 100,821 (100,765) | -656 (-0.65%) | `fead26fbec4a3805` |
| `payment-v1` | 9,260 | 777,136 (777,080) | 708,522 (708,466) | -68,614 (-8.83%) | `1c386467c2b50964` |
| `payment-v2` | 8,967 | 810,280 (810,224) | 751,544 (751,488) | -58,736 (-7.25%) | `b87c089acef7d705` |

### S12 integration (`PIN-BASE`)

After merging revision `52034eb3246`, rule S12 (`separate_init`, `check_scope_domains`) was added at the end of `validate_impl` in `src/validate.rs` (borrow-free, no closures, matching Lean `s12` in `Checks.lean`):

- **Rust-vs-Lean vector suite** (`examples/lean_agreement.rs --release`, exit `0`): `agreement.tsv` (6,144), `active.tsv` (451), `tests/vectors/s12_domains.tsv` (33: 12 accept, 21 reject; `sha256=eac9ab1c...`), `payment.v1` (`1c386467...`), `payment.v2` (`b87c089a...`), `tests/vectors/b3_public_input_delta.tsv` (7: 2 accept, 5 stricter-Rust `PublicTypes`). Total distinct TSV vectors: **6,628**, **0 disagreements**.
- **Verbatim-oracle differential test** (`tests/validate_diff.rs --release`, exit `0`, 2.00 s): **240,412** inputs (`80,044 Ok`, `160,368 Err`, 28 distinct `Error` variants, all 9 `Located.section` values). Exact agreement on all non-S12 verdicts; **22** S12 diffs (old `Ok`, new `Err(Error::ScopeDomains)` with `section = Some("Protocol")`: 21 from `s12_domains.tsv` + 1 from the 240,379 mutation corpus), **0** other differences.
- **sBPF v3 verifier ELF after S12**: `solmath_stark_verifier.so` **957,432 B** (+2,792 B over `61595b9a909`, SHA-256 `a250409e6641b196...`), `diag = 0`, largest frame `3,984 B` (`ok128::upper_le_pow2`), `validate::validate_impl` `2,432 B` (+72 B), build wall `31.18 s`, peak RSS `412,244 KiB`, swap `0`.
- **`REGISTER_AIR` CU after S12** (LiteSVM 0.16.0, `aspis-stark-program/tests/s12_register_cu.rs`): +255 to +256 CU across all 16 descriptions with unchanged byte lengths and AIR IDs (`fib-n10-b13`: 103,470; `fib-n12-b13`: 105,326; `chain-n10-b13`: 217,732; `masked-fib-prefix`: 103,992; `masked-chain-prefix`: 218,241; `allowlist-default`: 218,608; `allowlist-unmasked`: 292,987; `claim-default`: 273,382; `claim-unmasked`: 342,182; `preimage-default`: 156,366; `range-check-default`: 264,081; `fib-129-interval`: 97,422; `fib-900-interval`: 110,915; `fib-512-runs`: 101,076; `payment-v1`: 708,778; `payment-v2`: 751,800; S12 refusal `0x127`: 14,861 TX CU / 14,805 Verifier CU).

## Charon and Aeneas translation check

Pinned toolchain matching the payment translation (`charon 0.1.315` `57aa2359bb3e...`, `charon-driver` `6a6552bce70d...`, `aeneas 0d21a9ec` `230ee9f0c490...`, `rustc 1.100.0-nightly 2026-09-16`, `RUSTUP_TOOLCHAIN=nightly-2026-09-17`, `--preset aeneas --mir built --sysroot default`, `MemoryMax=8G`, `MemorySwapMax=0`).

| Run | Scope / `--opaque` | Tool | Exit | Wall | Peak RSS | Swap | Result for `validate.rs` |
|---|---|---|---:|---:|---:|---:|---|
| Focused `validate` + `validate_located` | Zero `--opaque` | Charon | 0 | 2.53 s | 257,412 KiB | 0 | Extracted cleanly (was 300 s timeout) |
| Focused `validate` + `validate_located` | Zero `--opaque` | Aeneas (`-diagnose-translation`) | 1 (non-`validate` deps) | 38.17 s | 711,660 KiB | 0 | **0 errors, 0 opaque in `validate.rs`**; 204 `def validate.*` definitions generated |
| Full crate `solmath-stark-air` | Zero `--opaque` | Charon | 0 | 2.93 s | 320,184 KiB | 0 | Full crate extracted cleanly |
| Full crate `solmath-stark-air` | Zero `--opaque` | Aeneas (`-diagnose-translation`) | 124 (180 s timeout) | 180.04 s | 567,248 KiB | 0 | Timed out in `logup::side_sums*` (outside `validate.rs`) |
| Full crate `solmath-stark-air` | Only `logup::side_sums`, `logup::side_sums_runs` opaque (`validate_impl` NOT opaque) | Charon | 0 | 3.06 s | 310,024 KiB | 0 | Full crate extracted cleanly |
| Full crate `solmath-stark-air` | Only `logup::side_sums`, `logup::side_sums_runs` opaque (`validate_impl` NOT opaque) | Aeneas (`-diagnose-translation`) | 1 (other files) | 82.56 s | 848,144 KiB | 0 | **0 opaque in `validate.rs`**; every validation function translated (only `#[derive(Debug)]` `Located::fmt` unimplemented in Aeneas) |

### Remaining opaque or untranslated functions in other files of `solmath-stark-air`

No functions in `src/validate.rs` fail or remain opaque (aside from the standard derived `core::fmt::Debug` for `Located`, which is unused by validation logic). The remaining blockers in `crates/solmath-stark-air` are in files outside this branch's edit scope:

| File | Function(s) | Observed Aeneas status / reason | Suggested refactor (for their own branch) |
|---|---|---|---|
| `src/logup.rs` | `side_sums`, `side_sums_runs` | Marked opaque (Aeneas times out at >180 s on deeply nested 4-level loops mutating `scratch` + `chunks_exact` iterator) | Split each nested level (`side` -> `(side, lo)` group -> `(side, lo, win)` block -> run inner loop) into flat single-loop helpers passing an explicit accumulator struct (`[u64; 5]` sums + `DenseDot`), replace `run.chunks_exact(RUN_ENTRY_BYTES)` with an indexed `while` loop, and move post-side window reduction and challenge dot products into separate flat-loop functions. |
| `src/air.rs` | `view`, `rowset_len`, `Air::active_rows` | `Returns inside of nested loops` (`view`), `Early returns inside of loops` (`rowset_len`), iterator internal error (`active_rows`) | Split `view`'s section-scanning loops into flat helpers; convert `rowset_len` to a boolean error flag or compute loop bounds without trailing ops; replace `intervals()` iterator in `active_rows` with an indexed `while` loop. |
| `src/declared.rs` | `Air::check_declaration` | `Returns inside of nested loops` (`for` / `chunks_exact` loops inside `match`) | Extract each validation sub-pass (group order, block coverage, pairs-mode loop, table-mode loop) into flat indexed `while`-loop helpers. |
| `src/sparse.rs` | `intervals`, `alignment`, `is_active`, `padding_fits`, `gate`, `gate_cost` | `Unreachable` / `Internal error` on `impl Iterator` + closure (`(0..count).map(move |i| ...)`) | Replace `intervals()` iterator with a plain indexed loop or a small fixed array `([(u32, u32); 8], usize)` helper (matching `active_alignment` / `row_is_active` in `validate.rs`). |
| `src/cu.rs` | `instruction`, `instruction_parts`, `instruction_cost` | `Unsupported cast to a dynamic trait` (`&mut dyn FnMut`) and `&Air` shared-loan join in loop | Replace `&mut dyn FnMut` with an explicit `ledger: &mut [[u64; 2]]` (or `Option<&mut [[u64; 2]]>`) parameter and pass `b: &[u8]` + scalar fields into loop helpers. |
| `src/register.rs` | `scope`, `scope_lanes`, `set_contains`, `regs_of` | `Continue to outer loops` / `Returns inside of nested loops`, closures capturing state, `&Air` shared-loan join | Split nested loops into flat helpers, replace closures with top-level functions, and pass borrow-free metadata + `b: &[u8]` to loop helpers. |
| `src/eval.rs` | `check_publics`, `run`, `combine`, `dots`, `do_logup`, `selsum` | `Breaks to outer loops` (`check_publics`); `&Air` shared-loan join in loops (`run`, `combine`, `dots`, `do_logup`, `selsum`) | Split `check_publics` loop; pass `(b: &[u8], meta)` instead of `&Air` into loop helpers. |
| `src/poseidon.rs` | `pos2`, `eval_leading`, `eval_full`, `internal_linear` | `&Air` / borrowed-struct shared-loan join in loops | Pass `b: &[u8]` + `poseidon_at: usize` (or borrow-free constants slice) into loop helpers. |
| `src/interface.rs` | `config_params`, `evaluate_pieces`, `stark_config` | `&Air` shared-loan join, nested borrows, enum-array expansion | Pass borrow-free metadata struct to loops; avoid indexing arrays of multi-variant enums. |
