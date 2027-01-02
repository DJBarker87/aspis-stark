# `solmath-stark` Pin Candidate Summary

## 1. Source Revisions

- Candidate branch: `aspis-stark-pin2`
- Code & translation-recipe commit (verified below): `401d48c3223` (code at `57e5c80ef55`)
- Common base: `4cb17ac2eaf`
- Merged branches (zero textual conflicts):
  - `aspis-stark-pin` (`fc59273c7a5`): recipient binding and registration rules
  - `aspis-stark-cu` (`a32ae2aaf11`): sBPF v3 VERIFY compute savings A1–A12, B1–B2 (merged at `c799d2259fe`)
  - `aspis-stark-unblock` (`47382003fab`): Charon/Aeneas translation unblocking for `solmath-stark-air` and `solmath-stark-prover` (merged at `0c128aedf2b`)
- Additional commits on `aspis-stark-pin2`:
  - `e2193a86e2d`: `solmath-stark` core translation unblocking (`ConfigMeta`, staged `Layout::try_new_meta`, staged `verify_flat`, flattened `ConfigMeta::validate`/`encode_into`/`ok128`/`fold`/`merkle`/`semantic`/`transcript`/`weights`, `interface::stark_config_meta`)
  - `63d3e5e079b`: `solmath-stark-air` (`validate::separate_init` flattened, `builder::decode` split into flat section helpers + 7,101-case differential oracle) and `solmath-stark-prover` (`portable::par_ranges_seq` + `--features serial` twin proved equal by unit and fixed-seed proof tests)
  - `cae6ac10fb0`: reproducible 3-crate extraction script (`proofs/v2/starkgen/translate/emit_all_crates.sh`) and translation record (`proofs/v2/starkgen/translate/PIN-TRANSLATION.md`)
  - `24b968ae5cc`: initial `PIN-CANDIDATE.md`
  - `73f40623421`: per-submission integer registration test `ok128::fits128` / `fits128_ok` replacing `upper128` in `register::config_ok128`, `config::config_meta_ok128`, and `solmath-stark-circuit::params::secure`
  - `57e5c80ef55`: copied reference vector corpus (`crates/solmath-stark-air/tests/data/{fits128-vectors.tsv,fits128_ref.py}`), 14,740-row `fits128_vectors` test, updated `register_diff` oracle, and 128-bit / 3072-bit overflow-guard boundary tests
  - `401d48c3223`: updated `proofs/v2/starkgen/translate/PIN-TRANSLATION.md` for `stark` and `air`

## 2. Tool Versions

| Tool | Version / digest |
|---|---|
| Host `rustc` | `rustc 1.94.1 (e408947bf 2026-03-25)` |
| Host `cargo` | `cargo 1.94.1 (29ea6fb6a 2026-03-24)` |
| `cargo-build-sbf` | `solana-cargo-build-sbf 2.3.0` |
| Solana `platform-tools` | `v1.57` (`rustc 1.95.0-dev (ae660768a 2026-08-17)`, `--arch v3`) |
| `charon` | `0.1.315` (`sha256: 57aa2359bb3e9a84480f7e4802dcdc700ef05709de30ec0eb97581b3f9c5f851`) |
| `charon-driver` | `sha256: 6a6552bce70d59e041fb96a67c08294377ef16d3f77a7876fea7f1250ee37845` |
| `aeneas` | `0d21a9ec7bbbb110110cacc14464a47fd71c8705` (`sha256: 230ee9f0c4902ea3415a01960f6887e2d4c71bc82e8b4e78dfac398da657df91`) |
| Charon rustc toolchain | `nightly-2026-09-17` (`rustc 1.100.0-nightly (923c95cdf 2026-09-16)`) |

## 3. Reproducible sBPF v3 ELF Builds

Built twice from clean on Linux x86_64 from canonical source path `/tmp/aspis-stark-build` into two independent output and target directories using `programs/solmath-stark-verifier/build-sbf.sh` (`--tools-version v1.57 --arch v3 --offline -j 2 -- --locked`, fat LTO, 1 CGU, `opt-level=2`, overflow checks off). Every binary matched bit-for-bit (`cmp -s`) across Build 1 and Build 2:

| Program | Features | Size (B) | Build 1 == Build 2 SHA-256 | Stack overflow diags | Max stack frame (B / 4,096) |
|---|---|---:|---|---:|---:|
| `solmath_stark_verifier.so` | default | **924,288** | `2d070bf83f08f949acda4bb6ff58c10a8abaedb03a8170b0b0c637197d12c1c6` | 0 | 2,864 (`fold::final_message_at_g`) |
| `aspis_upload.so` | default | **22,040** | `5f0829cb2fb8061f344734b614df163c20c457cc82d6d5a62a698fc8ac49507c` | 0 | 104 (`entrypoint::deserialize`) |
| `solmath_stark_example_caller.so` | default (devnet IDs) | **30,576** | `e82b98ce81b9a58236bf7affbb54df2dc5ff458db57cc1a30fd9bf16464c9426` | 0 | 432 (`invoke_verify_with_id`) |
| `solmath_stark_example_caller.so` | `harness-ids` | **30,576** | `1762d5c6dd4e43c83dd0a8e753b228e10aef15d920fc14a5159570a3ca962abf` | 0 | 432 (`invoke_verify_with_id`) |

Verifier ELF size deltas: `+7,480` B vs prior pin candidate `cae6ac10fb0` (`916,808` B), `-33,144` B vs `aspis-stark-pin` (`957,432` B), `-11,568` B vs `aspis-stark-cu` (`935,856` B), `+13,376` B vs current devnet deployment (`910,912` B).

Top 10 stack frames of `solmath_stark_verifier.so` (all `< 4,096` B; splitting `fits128` into dedicated helpers removed `ok128::upper_le_pow2` at `3,984` B from the binary and reduced the worst `ok128` frame to `800` B in `ok128::add_u_o` and `792` B in `ok128::fits128_inner`):

| Frame (B) | Function |
|---:|---|
| 2,864 | `solmath_stark::fold::final_message_at_g` |
| 2,744 | `solmath_stark_air::logup::side_sums_runs` |
| 2,656 | `solmath_stark::weights::accumulate_opening_points` |
| 2,432 | `solmath_stark_air::validate::validate_impl` |
| 2,424 | `solmath_stark_air::logup::side_sums` |
| 1,968 | `solmath_stark_air::logup::logup` |
| 1,936 | `solmath_stark_air::eval::do_pos2` |
| 1,864 | `solmath_stark_verifier::process_verify` |
| 1,784 | `solmath_stark_air::logup::window_values` |
| 1,712 | `solmath_stark::fold::joint_base_g_inner` |

## 4. Final Compute Tables (sBPF v3, LiteSVM)

### 4.1 Fixed-Proof VERIFY Benchmark Table (same pre-F2 inputs as `CU-SAVINGS.md`)

All figures below are verifier instruction CU (top-level `VERIFY` tx CU is verifier CU `+ 56`). `config_ok128` runs only during `REGISTER_AIR` (`process_register` -> `finalise` -> `solmath_stark_air::register`) and is never reached on `VERIFY` (`process_verify` -> `solmath_stark::verify_flat`). Every benchmark case is unchanged (`0` CU delta vs `cae6ac10fb0`). Static ceilings in `crates/solmath-stark-air/src/cu.rs` and `programs/solmath-stark-verifier/src/ceiling.rs` are unchanged and remain strict upper bounds on every measured case.

| Case | Base (`CU-SAVINGS.md` `2c4b8308ed4`) | `cu` branch (`a32ae2aaf11`) | Prior candidate (`cae6ac10fb0`) | Candidate (`57e5c80ef55`) | Delta vs `cae6ac10fb0` | Delta vs Base | Static ceiling | Margin |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| `payment-v2-declared` (`own0`) | 1,090,131 | 991,009 | 988,845 | **988,845** | 0 | -101,286 (-9.29%) | 1,306,362 | +317,517 (+32.1%) |
| `allowlist` (masked, pre-F2) | 919,457 | 800,727 | 800,188 | **800,188** | 0 | -119,269 (-12.97%) | 1,070,128 | +269,940 (+33.7%) |
| `claim` (masked) | 991,548 | 864,639 | 863,823 | **863,823** | 0 | -127,725 (-12.88%) | 1,139,822 | +275,999 (+32.0%) |
| `preimage` (masked, pre-F2) | 898,068 | 781,394 | 780,852 | **780,852** | 0 | -117,216 (-13.05%) | 1,045,087 | +264,235 (+33.8%) |
| `range_check` (masked, pre-F2) | 1,000,267 | 870,213 | 869,514 | **869,514** | 0 | -130,753 (-13.07%) | 1,154,289 | +284,775 (+32.8%) |
| `fib-n10-b13` | 542,474 | 495,954 | 496,849 | **496,849** | 0 | -45,625 (-8.41%) | 610,859 | +114,010 (+22.9%) |
| `chain-n10-b13` | 847,847 | 763,608 | 762,957 | **762,957** | 0 | -84,890 (-10.01%) | 961,824 | +198,867 (+26.1%) |

### 4.2 Post-F2 Template Circuits (`templates.rs`, `bound_len = 9`) and `matrix.rs` / `ownmask.rs`

| Circuit | Desc (B) | Proof (B) | `REGISTER_AIR` tx CU | Verifier CU | CPI caller + tx CU | Static ceiling | Margin |
|---|---:|---:|---:|---:|---:|---:|---:|
| `allowlist` masked (post-F2 `alm`) | 2,376 | 61,548 | 230,366 | 800,548 | 804,415 | 1,070,383 | +269,835 |
| `claim` masked (post-F2 `clm`) | 2,761 | 64,788 | 282,680 | 863,823 | 867,725 | 1,139,822 | +275,999 |
| `preimage` masked (post-F2 `prm`) | 1,452 | 61,548 | 167,902 | 780,069 | 783,933 | 1,045,342 | +265,273 |
| `range_check` masked (post-F2 `rcm`) | 3,376 | 65,184 | 274,606 | 868,081 | 871,970 | 1,154,544 | +286,463 |
| `allowlist` unmasked (`alu`) | 3,286 | 59,728 | 303,402 | 764,906 | 768,769 | 895,975 | +131,069 |
| `claim` unmasked (`clu`) | 3,666 | 61,348 | 351,599 | 804,739 | 808,630 | 941,833 | +137,094 |
| `preimage` unmasked (`pru`) | 1,418 | 51,900 | 151,834 | 632,264 | 636,088 | 734,107 | +101,843 |
| `range_check` unmasked (`rcu`) | 3,340 | 55,212 | 266,157 | 705,815 | 709,664 | 831,720 | +125,905 |
| `fib-n10-b13` (`matrix`) | 327 | 58,796 | 113,168 | 495,248 | 499,069 | 610,859 | +115,611 |
| `chain-n10-b13` (`matrix`) | 2,275 | 72,696 | 226,961 | 758,775 | 762,946 | 961,824 | +203,049 |
| `payment-n10-b13` (`matrix` / `plain`) | 8,967 | 65,372 | 744,561 | 957,189 | 961,874 | 1,183,937 | +226,748 |
| `fib-n12-b13` (`matrix`) | 328 | 71,648 | 115,015 | 677,641 | 681,513 | 764,474 | +86,833 |
| `chain-n10-b14` (`matrix`) | 2,275 | 74,712 | 227,168 | 775,176 | 779,355 | 974,815 | +199,639 |
| `own0`..`own3` (`ownmask`, worst `own1`) | 9,067 | 65,372 | 744,850 | 987,834–992,306 | 992,519–996,991 | 1,306,362 | +314,056 |

### 4.3 `REGISTER_AIR` Table (`s12_register_cu`, tx CU vs 1,400,000 CU limit)

| Circuit | Bytes | Before (`cae6ac10fb0`) | After (`57e5c80ef55`) | Delta | Margin below 1,400,000 | AIR ID prefix |
|---|---:|---:|---:|---:|---:|---|
| `fib-n10-b13` | 327 | 103,585 | **113,168** | +9,583 | 1,286,832 | `8cf3434275bf97e6` |
| `fib-n12-b13` | 328 | 105,429 | **115,015** | +9,586 | 1,284,985 | `ce99a2cdec7c8fea` |
| `chain-n10-b13` | 2,275 | 217,386 | **226,961** | +9,575 | 1,173,039 | `2644f1aaace1e4a7` |
| `masked-fib-prefix` | 327 | 104,205 | **113,781** | +9,576 | 1,286,219 | `d755afa7c345917d` |
| `masked-chain-prefix` | 2,275 | 217,993 | **227,577** | +9,584 | 1,172,423 | `e477b38be97a779d` |
| `allowlist-default` | 2,376 | 220,770 | **230,366** | +9,596 | 1,169,634 | `de5169adf9c2ae1d` |
| `allowlist-unmasked` | 3,286 | 293,820 | **303,402** | +9,582 | 1,096,598 | `7233ba348a630907` |
| `claim-default` | 2,761 | 273,100 | **282,680** | +9,580 | 1,117,320 | `ed69f4d494152170` |
| `claim-unmasked` | 3,666 | 342,025 | **351,599** | +9,574 | 1,048,401 | `32ad1de45588921d` |
| `preimage-default` | 1,452 | 158,309 | **167,902** | +9,593 | 1,232,098 | `30bfb8549032978c` |
| `range-check-default` | 3,376 | 265,018 | **274,606** | +9,588 | 1,125,394 | `3293f6bce22c7058` |
| `fib-129-interval` | 421 | 97,566 | **106,196** | +8,630 | 1,293,804 | `274afe07a3b055d7` |
| `fib-900-interval` | 440 | 111,054 | **120,639** | +9,585 | 1,279,361 | `618192a5e68c372c` |
| `fib-512-runs` | 341 | 101,031 | **110,616** | +9,585 | 1,289,384 | `fead26fbec4a3805` |
| `payment-v1` | 9,260 | 687,938 | **698,473** | +10,535 | 701,527 | `1c386467c2b50964` |
| `payment-v2` | 8,967 | 734,026 | **744,561** | +10,535 | 655,439 | `b87c089acef7d705` |
| `s12-refusal` (`0x127`) | — | 15,235 | **15,235** | 0 | 1,384,765 | — |

## 5. Three-Crate Translation Table (`proofs/v2/starkgen/translate/emit_all_crates.sh`)

Full SHA-256 digests of every generated `.lean` file (not committed) are recorded in `proofs/v2/starkgen/translate/PIN-TRANSLATION.md`. `stark` and `air` were re-extracted at `57e5c80ef55`; `air_builder` and `prover` are unchanged from `63d3e5e079b`.

| Target | Crate / features | Charon (exit / wall / RSS / swap) | Aeneas `-abort-on-error` (exit / wall / RSS / swap) | Lean defs (total / non-loop / loops) | Failing | Local opaque | Timeouts | `sorry` |
|---|---|---:|---:|---:|---:|---:|---:|---:|
| `stark` | `crates/solmath-stark` | `0` / 1.27 s / 308,540 KiB / 0 | `0` / 113.11 s / 1,469,276 KiB / 0 | **405** (193 / 212) | 0 | 0 | 0 | 0 |
| `air` | `crates/solmath-stark-air` (default) | `0` / 1.82 s / 303,656 KiB / 0 | `0` / 116.17 s / 1,997,600 KiB / 0 | **797** (438 / 359) | 0 | 0 | 0 | 0 |
| `air_builder` | `crates/solmath-stark-air --features builder` (`builder::decode`) | `0` / 1.74 s / 306,500 KiB / 0 | `0` / 22.01 s / 1,043,628 KiB / 0 | **159** (77 / 82) | 0 | 0 | 0 | 0 |
| `prover` | `crates/solmath-stark-prover --features serial` | `0` / 1.01 s / 257,156 KiB / 0 | `0` / 63.80 s / 1,904,496 KiB / 0 | **819** (341 / 478) | 0 | 0 | 0 | 0 |

Documented exclusions outside target entry points: derived `core::fmt::Debug` (`Located::fmt`), outer `&[&[u8]]` / `dyn` / `Instant` compatibility wrappers (`verify`, `verify_recording`, `semantic::seed`, `interface::evaluate_pieces`, `prover::air::concat`, `prove_air`, `prove_timed`, etc. — superseded by translated `verify_flat`, `evaluate_flat`, `prove_air_seeded`, `try_prove_air_fresh_typed`), off-chain diagnostics/CLI modules (`verify_explained`, `merkle::walk_tree`, `prover::demo`, `trace::TraceFile::encode`), and the multi-threaded `std::thread::scope` body of `portable::par_ranges` (replaced under `--features serial` by translated `portable::par_ranges_seq`, verified equal by unit test and byte-identical across all 7 fixed-seed proofs).

## 6. Verification Gates on Final Tree (`57e5c80ef55` / `401d48c3223`)

| Gate | Scope / counts | Exit | Wall | Peak RSS | Swap |
|---|---|---:|---:|---:|---:|
| Workspace `--release` (excl. `client`, `program`) | 281 passed, 0 failed (incl. `fits128_vectors` 14,740 rows, 128/3072-bit overflow guards) | 0 | 200.43 s | 2,284,540 KiB | 0 |
| `solmath-stark-air --features builder --release` (6 diff oracles + `fits128_vectors`) | 92 passed, 0 failed (`validate_diff` 240,412; `register_diff` 14,630; `fits128_vectors` 14,740; `air_view_diff` 25,035 + 121,309; `cu_diff` 116,760; `interface_diff` 4,377 / 8,754; `builder_decode_diff` 7,101; 0 disagreements) | 0 | 21.53 s | 229,884 KiB | 0 |
| `lean_agreement` (`--features std --release`) | 6,628 distinct TSV (`agreement.tsv` 6,144 + `active.tsv` 451 + `s12_domains.tsv` 33) + `payment.v1` + `payment.v2` + `b3_public_input_delta.tsv` 7, 0 disagreements | 0 | 2.22 s | 188,876 KiB | 0 |
| `declared_vectors` (`--ignored --release`) | 4 positives + 4,139 rejections, 0 failures | 0 | 71.51 s | 586,616 KiB | 0 |
| `solmath-stark-prover --features serial --test proof_bytes_pin` | 7/7 fixed-seed proofs byte-identical to default prover and pin branch | 0 | 5.71 s | 240,696 KiB | 0 |
| `aspis-stark-program` full suite (sBPF v3, `harness-ids`) | 14 passed, 0 failed (`air_compat`, `ceiling`, `like_for_like`, `masked` 3, `matrix` [55 negative cases], `redirect_resistance` 2, `s12_register_cu` [16 AIR IDs + S12 `0x127`], `sparse` 3, `templates`) | 0 | 76.58 s | 1,156,516 KiB | 0 |
| `aspis-stark-program --test ownmask -- --ignored` | `declaration_checks` + `declared_transactions` passed | 0 | 0.41 s | 103,024 KiB | 0 |
| `solmath-stark-client` full suite (devnet-ID ELFs) | 16 passed, 0 failed (`litesvm` 11 + `review_b_programs` 5) | 0 | 83.17 s | 2,167,368 KiB | 0 |
| `crates/solmath-stark-prover/tests/test_fixed_tape.py` | 2 passed, 0 failed | 0 | 11.93 s | 987,004 KiB | 0 |
| `crates/solmath-stark-wasm/build.sh` | `1,610,183` B raw / `617,341` B gzip (`web` + `node`), 0 path leaks | 0 | 16.75 s | 717,488 KiB | 0 |
| `js/solmath-stark` `build` + `test:unit` + `review_b.test.mjs` | 12 unit + 4 review_b passed, 0 failed | 0 | 18.62 s | < 1 GiB | 0 |
| `js/solmath-stark` `test:e2e` vs `litesvm_rpc` (devnet-ID ELFs) | 12/12 end-to-end flows passed (masked `allowlist` `61,548` B, `806,972` CU) | 0 | 109.21 s | < 2 GiB | 0 |
| `js/solmath-stark` `test:browser` (Playwright headless Chromium vs `litesvm_rpc`) | passed (`ASTKRES1`, `500,329` CU, 1 wallet prompt, full rent refund) | 0 | 10.95 s | < 1 GiB | 0 |

## 7. Devnet In-Place Upgrade Checklist

No deployment was executed on this branch. To upgrade Solana devnet (`EtWTRABZaYq6iMfeYKouRu166VU2xqa1wcaWoxPkrZBG`) in place from the current deployed binaries (`crates/aspis-stark-program/DEVNET.md`):

1. **Extend and upgrade `solmath-stark-verifier` (`JYaNbM9tdQzw4bqKbfzGwu943L3FWRNGmGjhduCLn1x`, ProgramData `FXv2tbXVUJTzmniavy11fpAH51HhLtrDq1t9hTZyGVPR`):**
   - Current ProgramData size: `910,912` B. Required size: at least **`924,288` B** (`+13,376` B extension).
   - Upgrade in place using the reproducible `/tmp/aspis-stark-build` ELF (`924,288` B, SHA-256 `2d070bf83f08f949acda4bb6ff58c10a8abaedb03a8170b0b0c637197d12c1c6`).
   - Dump with `solana program dump` and verify bit-identical SHA-256.
2. **Extend and upgrade `solmath-stark-example-caller` (`5K3Gd8LNFLbBA2jEDhUB79utZPdwXkimE2Sa8375jEK`, ProgramData `5YcapScNHy8nysiDNk4dySmsoyvttmaqFYjAiihfRP39`):**
   - Current ProgramData size: `26,248` B. Required size: at least **`30,576` B** (`+4,328` B extension).
   - Upgrade in place using the reproducible `/tmp/aspis-stark-build` devnet-ID ELF (`30,576` B, SHA-256 `e82b98ce81b9a58236bf7affbb54df2dc5ff458db57cc1a30fd9bf16464c9426`).
   - Dump with `solana program dump` and verify bit-identical SHA-256.
   - **Record account migration:** resize or recreate existing `73`-byte `aspis-stark-record` accounts to `RECORD_BYTES = 105` B (32-byte single-use `delegate` slot) anchored at `create_with_seed(authority, "aspis-stark-record", caller)`.
3. **`aspis-upload` (`6PYiup2nQ8CoYtRSYwzev4YX2t1n9ZY3wXEC7VYZx7Kk`):**
   - Unchanged (`22,040` B, SHA-256 `5f0829cb2fb8061f344734b614df163c20c457cc82d6d5a62a698fc8ac49507c`; deployed `19,512` B binary remains wire-compatible). No upgrade required.
4. **AIR IDs to register (and AIR IDs unchanged):**
   - **Must register** the four updated default masked interval (`A = 922`, F2 `bound_len = 9`, C1 `slot_nodes[2] += 2`) template AIRs:
     - `allowlist` (`depth=20`, `2,376` B): `de5169adf9c2ae1d220297b973cb49bd553b19e3692d81d6cb1d4a617f05a068`
     - `claim` (`depth=20`, `2,761` B): `ed69f4d49415217028b7ecd8d8d30d3e77f4733701cf0ec396cc3efa48ceaf5c`
     - `preimage` (`len=10`, `1,452` B): `30bfb8549032978cffb115d99af93a7f493b385414b55d0a584d5b102569b06e`
     - `range_check` (`30-bit`, `3,376` B): `3293f6bce22c705807b6b9e732a48bedd0bd83a9579981303105dfe951fb1390`
   - **Unchanged (no re-registration needed):** all 11 pre-upgrade devnet AIR accounts and all 16 `s12_register_cu` fixture AIR IDs (`fib-n10-b13` `8cf34342...`, `fib-n12-b13` `ce99a2cd...`, `chain-n10-b13` `2644f1aa...`, `masked-fib-prefix` `d755afa7...`, `masked-chain-prefix` `e477b38b...`, `payment-v1` `1c386467...`, `payment-v2` `b87c089a...`, `payment-v2-declared` `01742ba4...`, etc.).
5. **Post-upgrade checks:**
   - Verify `solana program dump` SHA-256 parity for `solmath-stark-verifier` and `solmath-stark-example-caller`.
   - Re-verify existing pre-upgrade AIR accounts and all four new default template AIR accounts via `solmath-stark-example-caller` (testing both `SOURCE_BOUND_INLINE` and `SOURCE_BOUND_ACCOUNT`).
   - Confirm on-chain refusals: S12 `ScopeDomains` (`0x127`), B1 unauthorized record overwrite, B3 `> 10,239`-byte public input (`Error::PublicTypes`, `0x108`), F3 `WrongBound` (`0x53544b07`), tampered-bound verifier rejection (`0x201`), and `Error::Security` (`0x118`) on descriptions failing `fits128`.
   - Update `crates/aspis-stark-program/DEVNET.md` with new upgrade slots/signatures/hashes and run `npm run sync-devnet` in `js/solmath-stark`.

## 8. Registration test

- Specification commit: `8cea0068b0ae295a46667c3e29cd1f8dc2c4a1a1` (`proofs/v2/starkgen/StarkGen/FiatShamir/Discharge/{FITS128-SPEC.md,FitsInteger.lean,fits128_ref.py,fits128-vectors.tsv}`).
- Copied reference artifacts:
  - `crates/solmath-stark-air/tests/data/fits128-vectors.tsv` (SHA-256 `3ed44e5bc2c630d72884a0aa2228f7d05f018a476b4d5eb10a5caf69afe92e8a`, 14,740 rows)
  - `crates/solmath-stark-air/tests/data/fits128_ref.py` (SHA-256 `bf7a0353322a304d987a69121ab681eaf74715e21e4513e19d4f29d16dc99253`)
- Implementation: `ok128::fits128` and `ok128::fits128_ok` in `crates/solmath-stark/src/ok128.rs` decide `(2^92 + 1) * U + j * (W >> 164) <= W >> 36` in checked `u128` and 48-limb (3,072-bit) arithmetic, retaining `derive`, `config_wf`, and `ok128::side` (all three query comparisons). Called from `crates/solmath-stark-air/src/register.rs::config_ok128` (returning `Error::Security` on failure), `crates/solmath-stark/src/config.rs::config_meta_ok128` / `config_ok128`, and `crates/solmath-stark-circuit/src/params.rs::secure`. `ok128::upper_le_pow2` and `ok128::bits` remain as off-chain diagnostics for `solmath-stark-explain` and `solmath-stark-circuit`.
- Vector verification (`crates/solmath-stark-air/tests/fits128_vectors.rs`): 14,740 rows checked through `solmath_stark_air::register` (and 7,495 validated rows cross-checked against `solmath_stark::config_ok128`), 0 disagreements:
  - 5,570 stay accepted (including all 8 shipped descriptions: `fibonacci`, `chain`, `payment.v1`, `payment.v2`, `preimage`, `range_check`, `claim`, `allowlist`)
  - 42 accepted -> rejected with `Error::Security` (`small`, `maximum`, 24 `boundary/degree-XX-53` rows, and 16 `boundary/wire-*` rows)
  - 9,128 stay rejected
  - 0 rejected -> accepted
- On-chain placement: `config_ok128` runs only at `REGISTER_AIR` and is not called on `VERIFY`. All AIR IDs are unchanged.
