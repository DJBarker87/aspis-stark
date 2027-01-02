# Instruction-level `VERIFY` compute-unit profile (sBPF v3)

Baseline measurement of `solmath_stark_verifier.so` `VERIFY` across seven circuits before any verification-path optimisation.
Every CU and instruction figure in the measurement sections is **measured**; every candidate saving is **estimated** from the measured profile and sBPF disassembly.

## Build and measurement setup

- **Source revision**: `bdc6f40210f`.
- **Build recipe** (`programs/solmath-stark-verifier/build-sbf.sh`, matching `crates/aspis-stark-program/DEVNET.md`): Solana platform-tools `v1.57`, `cargo-build-sbf --arch v3 --offline -j 2 -- --locked`, `LTO=fat`, `codegen-units=1`, `opt-level=2`, `overflow-checks=false`.
- **Built `solmath_stark_verifier.so`**: `954,640` bytes, SHA-256 prefix `fdc7822c22e7844c` (Linux x86_64, `40.12 s` wall, `412,568 KiB` peak RSS, `0` swaps), `0` stack-frame overflow diagnostics, largest frame `3,984` / `4,096` bytes (`solmath_stark::ok128::upper_le_pow2`).
- **Execution harness**: LiteSVM `0.16.0` (Agave `4.2.1` runtime, `256 KiB` heap frame, `1,400,000` CU transaction limit) with sBPF register tracing (`SBF_TRACE_FILTER="program_id == VERIFIER"`). `payment-v2-declared` (`1,216`-byte public input) is invoked via CPI from `solmath_stark_example_caller.so` with public inputs staged in an `aspis_upload` account, recording the inner `VERIFIER` CU and register trace; the other six circuits are invoked via direct top-level `VERIFY`.
- **Accounting**: Every executed sBPF instruction in the register trace costs `1` CU (`INSNS`). Syscall CU equals `TOTAL_CU - INSNS`, split into known non-hash syscalls (`sol_create_program_address` = `1,500`, `sol_set_return_data` = `101`, `sol_memcpy_` / `sol_memset_` = `max(10, len / 250)`) and `sol_sha256` (`SYSCALL_CU - OTHER_SYSCALL_CU`). Function symbols come from the unstripped target-directory ELF (`llvm-readelf -s -S -W --demangle`).

## Summary across all seven cases

| Circuit | Desc (B) | Proof (B) | Pub (B) | AIR ID prefix | Static ceiling | Measured VERIFY CU | Margin (%) | Interpreted insns (% CU) | SHA-256 CU (% CU, calls) | Other syscall CU |
|---|---:|---:|---:|---|---:|---:|---:|---:|---:|---:|
| `payment-v2-declared` | 9,067 | 65,372 | 1,216 | `01742ba47002e98d` | 1,306,362 | 1,090,131 | 16.55% | 926,886 (85.03%) | 160,914 (14.76%, 1,252) | 2,331 |
| `allowlist` | 2,367 | 61,548 | 40 | `4967f2a6461219a3` | 1,070,128 | 919,457 | 14.08% | 762,713 (82.95%) | 154,543 (16.81%, 1,219) | 2,201 |
| `claim` | 2,761 | 64,788 | 116 | `ed69f4d494152170` | 1,139,822 | 991,548 | 13.01% | 830,810 (83.79%) | 158,417 (15.98%, 1,238) | 2,321 |
| `preimage` | 1,443 | 61,548 | 40 | `fd6f9e7e62f301a7` | 1,045,087 | 898,068 | 14.07% | 739,918 (82.39%) | 155,959 (17.37%, 1,231) | 2,191 |
| `range_check` | 3,367 | 65,184 | 48 | `f2cb13f17cc16a34` | 1,154,289 | 1,000,267 | 13.34% | 838,081 (83.79%) | 159,975 (15.99%, 1,252) | 2,211 |
| `fib-n10-b13` | 327 | 58,796 | 12 | `8cf3434275bf97e6` | 610,859 | 543,119 | 11.09% | 392,553 (72.28%) | 148,675 (27.37%, 1,223) | 1,891 |
| `chain-n10-b13` | 2,275 | 72,696 | 192 | `2644f1aaace1e4a7` | 961,824 | 847,796 | 11.86% | 684,718 (80.76%) | 160,897 (18.98%, 1,273) | 2,181 |

### Instruction-class mix (interpreted instructions)

| Circuit | `alu` | `load` | `mov` | `store` | `mul` | `mod` | `branch` | `lddw`+`jump`+`call`+`exit` |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| `payment-v2-declared` | 243,220 (26.2%) | 236,474 (25.5%) | 131,281 (14.2%) | 108,085 (11.7%) | 102,935 (11.1%) | 47,264 (5.1%) | 49,954 (5.4%) | 7,673 (0.8%) |
| `allowlist` | 203,267 (26.7%) | 188,109 (24.7%) | 112,430 (14.7%) | 84,824 (11.1%) | 93,540 (12.3%) | 40,894 (5.4%) | 32,954 (4.3%) | 6,695 (0.9%) |
| `claim` | 220,282 (26.5%) | 206,298 (24.8%) | 121,761 (14.7%) | 93,509 (11.3%) | 100,724 (12.1%) | 44,299 (5.3%) | 36,677 (4.4%) | 7,260 (0.9%) |
| `preimage` | 197,458 (26.7%) | 182,535 (24.7%) | 110,182 (14.9%) | 82,322 (11.1%) | 90,981 (12.3%) | 39,587 (5.4%) | 30,487 (4.1%) | 6,366 (0.9%) |
| `range_check` | 222,699 (26.6%) | 207,767 (24.8%) | 123,673 (14.8%) | 91,828 (11.0%) | 103,527 (12.4%) | 44,426 (5.3%) | 36,921 (4.4%) | 7,240 (0.9%) |
| `fib-n10-b13` | 102,413 (26.1%) | 100,437 (25.6%) | 54,708 (13.9%) | 49,166 (12.5%) | 37,760 (9.6%) | 17,634 (4.5%) | 25,738 (6.6%) | 4,697 (1.2%) |
| `chain-n10-b13` | 184,763 (27.0%) | 174,823 (25.5%) | 96,161 (14.0%) | 77,380 (11.3%) | 73,690 (10.8%) | 34,262 (5.0%) | 37,152 (5.4%) | 6,487 (0.9%) |

### Measured dynamic stack-spill rates in hot functions

Counting executed `[r10 - offset]` loads and stores in the `payment-v2-declared` trace (plus `allowlist` for prefix masking and `fib-n10-b13` for Merkle padding) isolates where sBPF's 10-register limit drives the interpreted instruction count:

| Function | Case | Excl insns | Stack loads | Stack stores | Stack-op % | Primary driver |
|---|---|---:|---:|---:|---:|---|
| `solmath_stark::fold::lane_vals` | `payment-v2-declared` | 164,010 | 23,184 | 10,962 | 20.8% | Unrolled 4-query `mac4` interleaving + per-query butterfly bounds checks |
| `solmath_stark_air::logup::side_sums_runs` | `payment-v2-declared` | 75,467 | 16,728 | 11,265 | 37.1% | 1,661-insn 4-level nested loop with 10 live `u64` accumulators (`r0..r4`, `d0..d4`) |
| `solmath_stark::fold::line_sums_half_g` | `payment-v2-declared` | 52,331 | 8,630 | 5,720 | 27.4% | 5 inlined `DenseDot` loops (~183 insns/`push`) + butterfly loop in one function |
| `solmath_stark::semantic::round_eval` | `payment-v2-declared` | 49,443 | 8,750 | 2,940 | 23.6% | Two passes over round coefficients + per-coeff bounds checks + `Prepared::mul_add` spills |
| `solmath_stark_air::eval::run` | `payment-v2-declared` | 48,446 | 7,025 | 3,768 | 22.3% | 2,892-insn `match op` with inlined `OP_PMA`/`OP_SQSUB`/`OP_MUL`/`OP_PACK4` |
| `solmath_stark::merkle::verify_parents_pair_prefixed` | `payment-v2-declared` | 38,796 | 9,253 | 4,994 | 36.7% | `#[inline(always)]` `parent_pair_level` inlined on both parity branches (891 insns) |
| `solmath_stark::merkle::verify_parents_pair_prefixed` | `fib-n10-b13` | 54,221 | 11,896 | 5,106 | 31.4% | Above + `padding_pair_check` emitting 8x `ldxb` + 10 bounds checks per 8 bytes (17,976 insns) |
| `solmath_stark::verify::batch_claim` | `payment-v2-declared` | 35,538 | 7,696 | 2,423 | 28.5% | 1,217-insn function inlining `Prepared::mul_add` twice + two `DenseDot` loops |
| `solmath_stark::fold::joint_base_g` | `payment-v2-declared` | 35,100 | 7,231 | 1,317 | 24.4% | 1,220-insn function with 3 duplicated 4-lane `DenseDot` push loops |
| `PointWeights::at_table_g` | `payment-v2-declared` | 34,678 | 8,061 | 4,857 | 37.3% | 14,855-insn unrolled code body (3,312 B stack frame) |
| `solmath_stark::masking::paired` | `payment-v2-declared` | 33,784 | 5,898 | 2,232 | 24.1% | 140 full `F::mul` (no `Prepared`, 10 dead final muls) + 140 `F::add` into `m` |
| `solmath_stark::merkle::verify_parents_prefixed` | `payment-v2-declared` | 22,678 | 4,620 | 2,674 | 32.2% | `#[inline(always)]` `parent_level` inlined twice + `padding_check` |
| `solmath_stark::fold::final_message_at_g` | `payment-v2-declared` | 21,505 | 4,424 | 3,095 | 35.0% | 128 inlined `DenseDot::push` calls (~168 insns each) + per-elem byte bounds checks |
| `AirWeights::accumulate` (prefix) | `allowlist` | 84,960 | 14,583 | 5,591 | 23.7% | 580 full `F::mul`/`F::mul_add` ignoring 16-slot constant `eq[j >> 4]` blocks |
| `solmath_stark::heap::filled` (all `T`) | `payment-v2-declared` | ~13,500 | 1,617+ | 861+ | ~19% | `while i < n { out.push(v); }` capacity check + stack reload per element vs `resize` |

## Top 25 functions per case (exclusive instruction order)

### `payment-v2-declared`

Payment V2 (`FLAG_DECLARED = 32`, `(n=10, b=13, q=21)`, `294` bytecode instructions, `136` LogUp runs, `278` entries, transfer witness `own0`).
Total CU: **1,090,131** (ceiling `1,306,362`, margin `216,231` / `16.55%`). Interpreted instructions: **926,886** (`85.03%`); SHA-256 syscalls: **160,914** (`14.76%`, `1,252` calls); other syscalls: **2,331** (`sol_create_program_address` `1,500`, `sol_memcpy_` `370`, `sol_memset_` `360`, `sol_set_return_data` `101`).

| Rank | Function | Exclusive | % insns | % CU | Inclusive | Calls |
|---:|---|---:|---:|---:|---:|---:|
| 1 | `solmath_stark::fold::lane_vals` | 164,010 | 17.69% | 15.04% | 164,010 | 42 |
| 2 | `solmath_stark_air::logup::side_sums_runs` | 75,467 | 8.14% | 6.92% | 75,476 | 1 |
| 3 | `solmath_stark::fold::line_sums_half_g` | 52,331 | 5.65% | 4.80% | 52,331 | 2 |
| 4 | `solmath_stark::semantic::round_eval` | 49,443 | 5.33% | 4.54% | 49,443 | 10 |
| 5 | `solmath_stark_air::eval::run` | 48,446 | 5.23% | 4.44% | 267,571 | 1 |
| 6 | `solmath_stark::merkle::verify_parents_pair_prefixed` | 38,796 | 4.19% | 3.56% | 39,946 | 1 |
| 7 | `solmath_stark::verify::batch_claim` | 35,538 | 3.83% | 3.26% | 36,197 | 1 |
| 8 | `solmath_stark::fold::joint_base_g` | 35,100 | 3.79% | 3.22% | 201,240 | 1 |
| 9 | `at_table_g` | 34,678 | 3.74% | 3.18% | 79,842 | 1 |
| 10 | `solmath_stark::masking::paired` | 33,784 | 3.64% | 3.10% | 33,784 | 1 |
| 11 | `solmath_stark_air::eval::dots` | 23,416 | 2.53% | 2.15% | 23,431 | 3 |
| 12 | `solmath_stark::merkle::verify_parents_prefixed` | 22,678 | 2.45% | 2.08% | 23,253 | 1 |
| 13 | `solmath_stark::fold::final_message_at_g` | 21,505 | 2.32% | 1.97% | 21,505 | 1 |
| 14 | `solmath_stark::verify::parse_and_scan` | 20,722 | 2.24% | 1.90% | 20,722 | 1 |
| 15 | `solmath_stark_air::poseidon::eval_full` | 20,406 | 2.20% | 1.87% | 25,970 | 1 |
| 16 | `solmath_stark_air::logup::window_values` | 17,718 | 1.91% | 1.63% | 17,718 | 2 |
| 17 | `solmath_stark::fold::query_weight_mle_pairs` | 16,815 | 1.81% | 1.54% | 16,815 | 1 |
| 18 | `solmath_stark_air::poseidon::eval_leading` | 15,443 | 1.67% | 1.42% | 23,549 | 1 |
| 19 | `solmath_stark_air::eval::selprod` | 13,362 | 1.44% | 1.23% | 13,362 | 2 |
| 20 | `solmath_stark_air::poseidon::external_linear` | 12,660 | 1.37% | 1.16% | 12,710 | 5 |
| 21 | `solmath_stark::fold::equality_tables` | 10,257 | 1.11% | 0.94% | 11,700 | 1 |
| 22 | `sample_affine_g` | 9,683 | 1.04% | 0.89% | 10,447 | 1 |
| 23 | `solmath_stark::heap::filled` | 9,244 | 1.00% | 0.85% | 10,553 | 11 |
| 24 | `solmath_stark::fold::finish_relation_round_g` | 8,700 | 0.94% | 0.80% | 8,700 | 2 |
| 25 | `solmath_stark::semantic::read_semantic` | 8,407 | 0.91% | 0.77% | 343,111 | 1 |

### `allowlist`

Default `allowlist` template (`depth=20, secret_len=10, masked=true`, active interval `[0, 922)`, `(n=10, b=14, q=19)`).
Total CU: **919,457** (ceiling `1,070,128`, margin `150,671` / `14.08%`). Interpreted instructions: **762,713** (`82.95%`); SHA-256 syscalls: **154,543** (`16.81%`, `1,219` calls); other syscalls: **2,201** (`sol_create_program_address` `1,500`, `sol_memcpy_` `330`, `sol_memset_` `270`, `sol_set_return_data` `101`).

| Rank | Function | Exclusive | % insns | % CU | Inclusive | Calls |
|---:|---|---:|---:|---:|---:|---:|
| 1 | `solmath_stark::fold::lane_vals` | 152,586 | 20.01% | 16.60% | 152,586 | 42 |
| 2 | `accumulate` | 84,960 | 11.14% | 9.24% | 84,960 | 1 |
| 3 | `solmath_stark::semantic::round_eval` | 51,231 | 6.72% | 5.57% | 51,231 | 10 |
| 4 | `solmath_stark::fold::line_sums_half_g` | 47,374 | 6.21% | 5.15% | 47,374 | 2 |
| 5 | `solmath_stark::merkle::verify_parents_pair_prefixed` | 37,324 | 4.89% | 4.06% | 38,390 | 1 |
| 6 | `solmath_stark::fold::joint_base_g` | 35,100 | 4.60% | 3.82% | 189,816 | 1 |
| 7 | `at_table_g` | 29,094 | 3.81% | 3.16% | 117,546 | 1 |
| 8 | `solmath_stark::verify::batch_claim` | 27,558 | 3.61% | 3.00% | 28,217 | 1 |
| 9 | `solmath_stark::merkle::verify_parents_prefixed` | 22,201 | 2.91% | 2.41% | 22,734 | 1 |
| 10 | `solmath_stark::fold::final_message_at_g` | 21,505 | 2.82% | 2.34% | 21,505 | 1 |
| 11 | `solmath_stark_air::poseidon::eval_full` | 20,406 | 2.68% | 2.22% | 25,970 | 1 |
| 12 | `solmath_stark_air::eval::run` | 20,365 | 2.67% | 2.21% | 103,776 | 1 |
| 13 | `solmath_stark::verify::parse_and_scan` | 18,673 | 2.45% | 2.03% | 18,673 | 1 |
| 14 | `solmath_stark::fold::query_weight_mle_pairs` | 15,216 | 1.99% | 1.65% | 15,216 | 1 |
| 15 | `solmath_stark_air::poseidon::eval_leading` | 14,949 | 1.96% | 1.63% | 23,055 | 1 |
| 16 | `solmath_stark_air::poseidon::external_linear` | 12,660 | 1.66% | 1.38% | 12,710 | 5 |
| 17 | `solmath_stark_air::eval::rowsel` | 10,263 | 1.35% | 1.12% | 10,263 | 6 |
| 18 | `solmath_stark::fold::equality_tables` | 10,257 | 1.34% | 1.12% | 11,700 | 1 |
| 19 | `sample_affine_g` | 9,683 | 1.27% | 1.05% | 10,447 | 1 |
| 20 | `solmath_stark::fold::finish_relation_round_g` | 8,700 | 1.14% | 0.95% | 8,700 | 2 |
| 21 | `solmath_stark::semantic::read_semantic` | 8,407 | 1.10% | 0.91% | 178,606 | 1 |
| 22 | `solmath_stark::heap::filled` | 8,020 | 1.05% | 0.87% | 9,329 | 11 |
| 23 | `solmath_stark_air::poseidon::internal_linear` | 7,734 | 1.01% | 0.84% | 7,734 | 6 |
| 24 | `solmath_stark_air::poseidon::pos2` | 6,365 | 0.83% | 0.69% | 67,569 | 1 |
| 25 | `solmath_stark::fold::checked_geometry` | 6,266 | 0.82% | 0.68% | 8,658 | 1 |

### `claim`

Default `claim` template (`depth=20, secret_len=10, app_id=1, bound_len=9, masked=true`, active interval `[0, 922)`, `(n=10, b=14, q=19)`).
Total CU: **991,548** (ceiling `1,139,822`, margin `148,274` / `13.01%`). Interpreted instructions: **830,810** (`83.79%`); SHA-256 syscalls: **158,417** (`15.98%`, `1,238` calls); other syscalls: **2,321** (`sol_create_program_address` `1,500`, `sol_memcpy_` `380`, `sol_memset_` `340`, `sol_set_return_data` `101`).

| Rank | Function | Exclusive | % insns | % CU | Inclusive | Calls |
|---:|---|---:|---:|---:|---:|---:|
| 1 | `solmath_stark::fold::lane_vals` | 188,916 | 22.74% | 19.05% | 188,916 | 52 |
| 2 | `accumulate` | 84,960 | 10.23% | 8.57% | 84,960 | 1 |
| 3 | `solmath_stark::semantic::round_eval` | 51,226 | 6.17% | 5.17% | 51,226 | 10 |
| 4 | `solmath_stark::fold::line_sums_half_g` | 47,318 | 5.70% | 4.77% | 47,318 | 2 |
| 5 | `solmath_stark::fold::joint_base_g` | 37,518 | 4.52% | 3.78% | 229,968 | 1 |
| 6 | `solmath_stark::merkle::verify_parents_pair_prefixed` | 37,040 | 4.46% | 3.74% | 38,106 | 1 |
| 7 | `solmath_stark::verify::batch_claim` | 29,382 | 3.54% | 2.96% | 30,075 | 1 |
| 8 | `at_table_g` | 29,094 | 3.50% | 2.93% | 117,546 | 1 |
| 9 | `solmath_stark_air::eval::run` | 27,977 | 3.37% | 2.82% | 125,736 | 1 |
| 10 | `solmath_stark::merkle::verify_parents_prefixed` | 22,424 | 2.70% | 2.26% | 22,957 | 1 |
| 11 | `solmath_stark::fold::final_message_at_g` | 21,505 | 2.59% | 2.17% | 21,505 | 1 |
| 12 | `solmath_stark::verify::parse_and_scan` | 21,110 | 2.54% | 2.13% | 21,110 | 1 |
| 13 | `solmath_stark_air::poseidon::eval_full` | 20,406 | 2.46% | 2.06% | 25,970 | 1 |
| 14 | `solmath_stark::fold::query_weight_mle_pairs` | 15,208 | 1.83% | 1.53% | 15,208 | 1 |
| 15 | `solmath_stark_air::poseidon::eval_leading` | 14,949 | 1.80% | 1.51% | 23,055 | 1 |
| 16 | `solmath_stark_air::eval::selprod` | 14,781 | 1.78% | 1.49% | 14,781 | 8 |
| 17 | `solmath_stark_air::poseidon::external_linear` | 12,660 | 1.52% | 1.28% | 12,710 | 5 |
| 18 | `sample_affine_g` | 10,343 | 1.24% | 1.04% | 11,149 | 1 |
| 19 | `solmath_stark::fold::equality_tables` | 10,257 | 1.23% | 1.03% | 11,700 | 1 |
| 20 | `solmath_stark::fold::finish_relation_round_g` | 8,700 | 1.05% | 0.88% | 8,700 | 2 |
| 21 | `solmath_stark::semantic::read_semantic` | 8,407 | 1.01% | 0.85% | 201,271 | 1 |
| 22 | `solmath_stark::heap::filled` | 8,156 | 0.98% | 0.82% | 9,465 | 11 |
| 23 | `solmath_stark_air::poseidon::internal_linear` | 7,734 | 0.93% | 0.78% | 7,734 | 6 |
| 24 | `solmath_stark_air::logup::window_values` | 6,550 | 0.79% | 0.66% | 6,550 | 2 |
| 25 | `solmath_stark_air::poseidon::pos2` | 6,365 | 0.77% | 0.64% | 67,569 | 1 |

### `preimage`

Default `preimage` template (`len=10, masked=true`, `(n=10, b=14, q=19)`).
Total CU: **898,068** (ceiling `1,045,087`, margin `147,019` / `14.07%`). Interpreted instructions: **739,918** (`82.39%`); SHA-256 syscalls: **155,959** (`17.37%`, `1,231` calls); other syscalls: **2,191** (`sol_create_program_address` `1,500`, `sol_memcpy_` `320`, `sol_memset_` `270`, `sol_set_return_data` `101`).

| Rank | Function | Exclusive | % insns | % CU | Inclusive | Calls |
|---:|---|---:|---:|---:|---:|---:|
| 1 | `solmath_stark::fold::lane_vals` | 152,586 | 20.62% | 16.99% | 152,586 | 42 |
| 2 | `accumulate` | 84,960 | 11.48% | 9.46% | 84,960 | 1 |
| 3 | `solmath_stark::semantic::round_eval` | 51,220 | 6.92% | 5.70% | 51,220 | 10 |
| 4 | `solmath_stark::fold::line_sums_half_g` | 47,375 | 6.40% | 5.28% | 47,375 | 2 |
| 5 | `solmath_stark::merkle::verify_parents_pair_prefixed` | 37,085 | 5.01% | 4.13% | 38,151 | 1 |
| 6 | `solmath_stark::fold::joint_base_g` | 35,100 | 4.74% | 3.91% | 189,816 | 1 |
| 7 | `at_table_g` | 29,094 | 3.93% | 3.24% | 117,546 | 1 |
| 8 | `solmath_stark::verify::batch_claim` | 27,558 | 3.72% | 3.07% | 28,217 | 1 |
| 9 | `solmath_stark::merkle::verify_parents_prefixed` | 22,418 | 3.03% | 2.50% | 22,951 | 1 |
| 10 | `solmath_stark::fold::final_message_at_g` | 21,505 | 2.91% | 2.39% | 21,505 | 1 |
| 11 | `solmath_stark_air::poseidon::eval_full` | 20,406 | 2.76% | 2.27% | 25,970 | 1 |
| 12 | `solmath_stark::verify::parse_and_scan` | 18,673 | 2.52% | 2.08% | 18,673 | 1 |
| 13 | `solmath_stark::fold::query_weight_mle_pairs` | 15,227 | 2.06% | 1.70% | 15,227 | 1 |
| 14 | `solmath_stark_air::poseidon::eval_leading` | 14,949 | 2.02% | 1.66% | 23,055 | 1 |
| 15 | `solmath_stark_air::poseidon::external_linear` | 12,660 | 1.71% | 1.41% | 12,710 | 5 |
| 16 | `solmath_stark::fold::equality_tables` | 10,257 | 1.39% | 1.14% | 11,700 | 1 |
| 17 | `sample_affine_g` | 9,683 | 1.31% | 1.08% | 10,447 | 1 |
| 18 | `solmath_stark::fold::finish_relation_round_g` | 8,700 | 1.18% | 0.97% | 8,700 | 2 |
| 19 | `solmath_stark::semantic::read_semantic` | 8,407 | 1.14% | 0.94% | 156,256 | 1 |
| 20 | `solmath_stark::heap::filled` | 8,020 | 1.08% | 0.89% | 9,329 | 11 |
| 21 | `solmath_stark_air::poseidon::internal_linear` | 7,734 | 1.05% | 0.86% | 7,734 | 6 |
| 22 | `solmath_stark_air::poseidon::pos2` | 6,365 | 0.86% | 0.71% | 67,569 | 1 |
| 23 | `solmath_stark_air::eval::run` | 6,299 | 0.85% | 0.70% | 81,679 | 1 |
| 24 | `solmath_stark::fold::checked_geometry` | 5,981 | 0.81% | 0.67% | 8,373 | 1 |
| 25 | `solmath_stark::fold::final_rounds_g` | 5,345 | 0.72% | 0.60% | 6,545 | 1 |

### `range_check`

Default `range_check` template (`bits=30, blinding_len=10, masked=true`, `(n=10, b=14, q=19)`).
Total CU: **1,000,267** (ceiling `1,154,289`, margin `154,022` / `13.34%`). Interpreted instructions: **838,081** (`83.79%`); SHA-256 syscalls: **159,975** (`15.99%`, `1,252` calls); other syscalls: **2,211** (`sol_create_program_address` `1,500`, `sol_memcpy_` `340`, `sol_memset_` `270`, `sol_set_return_data` `101`).

| Rank | Function | Exclusive | % insns | % CU | Inclusive | Calls |
|---:|---|---:|---:|---:|---:|---:|
| 1 | `solmath_stark::fold::lane_vals` | 185,283 | 22.11% | 18.52% | 185,283 | 51 |
| 2 | `accumulate` | 84,960 | 10.14% | 8.49% | 84,960 | 1 |
| 3 | `solmath_stark::semantic::round_eval` | 51,231 | 6.11% | 5.12% | 51,231 | 10 |
| 4 | `solmath_stark::fold::line_sums_half_g` | 47,389 | 5.65% | 4.74% | 47,389 | 2 |
| 5 | `solmath_stark::fold::joint_base_g` | 45,864 | 5.47% | 4.59% | 233,277 | 1 |
| 6 | `solmath_stark::merkle::verify_parents_pair_prefixed` | 37,151 | 4.43% | 3.71% | 38,217 | 1 |
| 7 | `solmath_stark_air::eval::run` | 36,475 | 4.35% | 3.65% | 119,400 | 1 |
| 8 | `solmath_stark::verify::batch_claim` | 35,766 | 4.27% | 3.58% | 36,578 | 1 |
| 9 | `at_table_g` | 29,094 | 3.47% | 2.91% | 117,546 | 1 |
| 10 | `solmath_stark::merkle::verify_parents_prefixed` | 22,496 | 2.68% | 2.25% | 23,029 | 1 |
| 11 | `solmath_stark::fold::final_message_at_g` | 21,505 | 2.57% | 2.15% | 21,505 | 1 |
| 12 | `solmath_stark::verify::parse_and_scan` | 21,138 | 2.52% | 2.11% | 21,138 | 1 |
| 13 | `solmath_stark_air::poseidon::eval_full` | 20,406 | 2.43% | 2.04% | 25,970 | 1 |
| 14 | `solmath_stark::fold::query_weight_mle_pairs` | 15,223 | 1.82% | 1.52% | 15,223 | 1 |
| 15 | `solmath_stark_air::poseidon::eval_leading` | 14,949 | 1.78% | 1.49% | 23,055 | 1 |
| 16 | `solmath_stark_air::poseidon::external_linear` | 12,660 | 1.51% | 1.27% | 12,710 | 5 |
| 17 | `sample_affine_g` | 12,653 | 1.51% | 1.26% | 13,606 | 1 |
| 18 | `solmath_stark_air::eval::rowsel` | 10,518 | 1.26% | 1.05% | 10,518 | 6 |
| 19 | `solmath_stark::fold::equality_tables` | 10,257 | 1.22% | 1.03% | 11,700 | 1 |
| 20 | `solmath_stark::fold::finish_relation_round_g` | 8,700 | 1.04% | 0.87% | 8,700 | 2 |
| 21 | `solmath_stark::heap::filled` | 8,632 | 1.03% | 0.86% | 9,941 | 11 |
| 22 | `solmath_stark::semantic::read_semantic` | 8,407 | 1.00% | 0.84% | 196,295 | 1 |
| 23 | `solmath_stark_air::poseidon::internal_linear` | 7,734 | 0.92% | 0.77% | 7,734 | 6 |
| 24 | `solmath_stark::semantic::decode_f_slice` | 6,483 | 0.77% | 0.65% | 8,620 | 1 |
| 25 | `solmath_stark::fold::checked_geometry` | 6,441 | 0.77% | 0.64% | 8,833 | 1 |

### `fib-n10-b13`

Unmasked Fibonacci (`n=10, b=13, q=21`).
Total CU: **543,119** (ceiling `610,859`, margin `67,740` / `11.09%`). Interpreted instructions: **392,553** (`72.28%`); SHA-256 syscalls: **148,675** (`27.37%`, `1,223` calls); other syscalls: **1,891** (`sol_create_program_address` `1,500`, `sol_memcpy_` `150`, `sol_memset_` `140`, `sol_set_return_data` `101`).

| Rank | Function | Exclusive | % insns | % CU | Inclusive | Calls |
|---:|---|---:|---:|---:|---:|---:|
| 1 | `solmath_stark::merkle::verify_parents_pair_prefixed` | 54,221 | 13.81% | 9.98% | 55,371 | 1 |
| 2 | `solmath_stark::fold::line_sums_half_g` | 52,300 | 13.32% | 9.63% | 52,300 | 2 |
| 3 | `solmath_stark::fold::lane_vals` | 46,860 | 11.94% | 8.63% | 46,860 | 12 |
| 4 | `at_table_g` | 29,094 | 7.41% | 5.36% | 32,592 | 1 |
| 5 | `solmath_stark::merkle::verify_parents_prefixed` | 26,813 | 6.83% | 4.94% | 27,388 | 1 |
| 6 | `solmath_stark::semantic::round_eval` | 22,743 | 5.79% | 4.19% | 22,743 | 10 |
| 7 | `solmath_stark::fold::final_message_at_g` | 21,505 | 5.48% | 3.96% | 21,505 | 1 |
| 8 | `solmath_stark::fold::query_weight_mle_pairs` | 16,819 | 4.28% | 3.10% | 16,819 | 1 |
| 9 | `solmath_stark::verify::parse_and_scan` | 11,679 | 2.98% | 2.15% | 11,679 | 1 |
| 10 | `solmath_stark::fold::equality_tables` | 10,257 | 2.61% | 1.89% | 11,700 | 1 |
| 11 | `solmath_stark::fold::finish_relation_round_g` | 8,700 | 2.22% | 1.60% | 8,700 | 2 |
| 12 | `solmath_stark::semantic::read_semantic` | 8,407 | 2.14% | 1.55% | 44,116 | 1 |
| 13 | `solmath_stark::heap::filled` | 6,592 | 1.68% | 1.21% | 7,901 | 11 |
| 14 | `solmath_stark::fold::final_rounds_g` | 5,345 | 1.36% | 0.98% | 6,545 | 1 |
| 15 | `solmath_stark::fold::checked_geometry` | 4,926 | 1.25% | 0.91% | 5,838 | 1 |
| 16 | `solmath_stark::fold::joint_base_g` | 3,991 | 1.02% | 0.73% | 52,279 | 1 |
| 17 | `solmath_stark::fold::line_sums_and_cubic_g` | 3,877 | 0.99% | 0.71% | 58,111 | 1 |
| 18 | `solmath_stark::verify::batch_claim` | 3,846 | 0.98% | 0.71% | 4,063 | 1 |
| 19 | `new` | 3,734 | 0.95% | 0.69% | 4,562 | 1 |
| 20 | `solmath_stark_air::field::eq_poly` | 3,606 | 0.92% | 0.66% | 3,606 | 1 |
| 21 | `solmath_stark::fold::projected` | 3,496 | 0.89% | 0.64% | 5,661 | 1 |
| 22 | `solmath_stark::weights::powers_f` | 3,479 | 0.89% | 0.64% | 4,234 | 2 |
| 23 | `solmath_stark_air::eval::rowsel` | 3,396 | 0.87% | 0.63% | 3,396 | 2 |
| 24 | `solmath_stark::merkle::merged_tree_pair` | 2,928 | 0.75% | 0.54% | 59,849 | 1 |
| 25 | `solmath_stark::heap::filled` | 2,814 | 0.72% | 0.52% | 3,450 | 6 |

### `chain-n10-b13`

Unmasked Poseidon2-24 chain (`n=10, b=13, q=21`).
Total CU: **847,796** (ceiling `961,824`, margin `114,028` / `11.86%`). Interpreted instructions: **684,718** (`80.76%`); SHA-256 syscalls: **160,897** (`18.98%`, `1,273` calls); other syscalls: **2,181** (`sol_create_program_address` `1,500`, `sol_memcpy_` `320`, `sol_memset_` `260`, `sol_set_return_data` `101`).

| Rank | Function | Exclusive | % insns | % CU | Inclusive | Calls |
|---:|---|---:|---:|---:|---:|---:|
| 1 | `solmath_stark::fold::lane_vals` | 144,485 | 21.10% | 17.04% | 144,485 | 37 |
| 2 | `solmath_stark::merkle::verify_parents_pair_prefixed` | 54,112 | 7.90% | 6.38% | 55,262 | 1 |
| 3 | `solmath_stark::fold::line_sums_half_g` | 52,334 | 7.64% | 6.17% | 52,334 | 2 |
| 4 | `solmath_stark::semantic::round_eval` | 49,449 | 7.22% | 5.83% | 49,449 | 10 |
| 5 | `solmath_stark::fold::joint_base_g` | 33,891 | 4.95% | 4.00% | 179,804 | 1 |
| 6 | `at_table_g` | 29,094 | 4.25% | 3.43% | 32,592 | 1 |
| 7 | `solmath_stark::merkle::verify_parents_prefixed` | 26,804 | 3.91% | 3.16% | 27,379 | 1 |
| 8 | `solmath_stark::verify::batch_claim` | 26,646 | 3.89% | 3.14% | 27,288 | 1 |
| 9 | `solmath_stark::fold::final_message_at_g` | 21,505 | 3.14% | 2.54% | 21,505 | 1 |
| 10 | `solmath_stark_air::poseidon::eval_full` | 20,406 | 2.98% | 2.41% | 25,970 | 1 |
| 11 | `solmath_stark_air::eval::run` | 19,961 | 2.92% | 2.35% | 96,734 | 1 |
| 12 | `solmath_stark::verify::parse_and_scan` | 19,023 | 2.78% | 2.24% | 19,023 | 1 |
| 13 | `solmath_stark::fold::query_weight_mle_pairs` | 16,808 | 2.45% | 1.98% | 16,808 | 1 |
| 14 | `solmath_stark_air::poseidon::eval_leading` | 14,949 | 2.18% | 1.76% | 23,055 | 1 |
| 15 | `solmath_stark_air::poseidon::external_linear` | 12,660 | 1.85% | 1.49% | 12,710 | 5 |
| 16 | `solmath_stark::fold::equality_tables` | 10,257 | 1.50% | 1.21% | 11,700 | 1 |
| 17 | `sample_affine_g` | 9,353 | 1.37% | 1.10% | 10,096 | 1 |
| 18 | `solmath_stark::fold::finish_relation_round_g` | 8,700 | 1.27% | 1.03% | 8,700 | 2 |
| 19 | `solmath_stark::semantic::read_semantic` | 8,407 | 1.23% | 0.99% | 168,900 | 1 |
| 20 | `solmath_stark::heap::filled` | 8,292 | 1.21% | 0.98% | 9,601 | 11 |
| 21 | `solmath_stark_air::poseidon::internal_linear` | 7,734 | 1.13% | 0.91% | 7,734 | 6 |
| 22 | `solmath_stark_air::poseidon::pos2` | 6,365 | 0.93% | 0.75% | 67,569 | 1 |
| 23 | `solmath_stark::fold::final_rounds_g` | 5,345 | 0.78% | 0.63% | 6,545 | 1 |
| 24 | `solmath_stark_air::eval::rowsel` | 5,034 | 0.74% | 0.59% | 5,034 | 3 |
| 25 | `solmath_stark::fold::checked_geometry` | 4,918 | 0.72% | 0.58% | 5,830 | 1 |

## Candidate savings

Implementation threshold for Rounds 2+: stop taking Class A/B items when the next item is estimated below `0.3%` of `payment-v2-declared` `VERIFY` (`~3,270` CU) or requires more than ~60 changed lines. All Class A/B code shapes must remain safe Rust (`#![forbid(unsafe_code)]`) and Charon/Aeneas-friendly (plain loops, no closures capturing mutable state, no trait objects).

### Class B comparison: ports from Aspis V2-PIN-10 (`docs/v2-128/V2-PIN-10.md`)

| V2-PIN-10 item | Source in V2-PIN-10 | Status in `solmath-stark` | Estimated saving if ported |
|---|---|---|---|
| Single-instruction `mod64` reduction (`fold_m31`, `red1`, `red_u64`, `M31::reduce`) | `docs/v2-128/foldpin/overlay_foldpin.py` (A, C) | **Already present** via `solmath-fields = "=0.1.0"` and `crates/solmath-stark/src/domain.rs` | `0` |
| Published `solmath-fields = "=0.1.0"` field types (`M31`, `Quintic`, `Decic`, `Prepared`, `DenseDot`, `DenseDotGF`, `pack_base4`, samplers) | `docs/v2-128/vercrate/VERCRATE-FULL.md` | **Already present** in both `solmath-stark` and `solmath-stark-air` | `0` |
| Lazy reduction in `Quintic::{mul, mul_add, square}` and `Prepared::{mul, mul_add}` | `docs/v2-128/foldpin/overlay_foldpin.py` (B) | **Already present** via `solmath-fields = "=0.1.0"` | `0` |
| 4-query delayed-reduction grouping in `lane_vals` | `docs/v2-128/foldpin/overlay_foldpin.py` (`lane_vals_f`) | **Already present** in `crates/solmath-stark/src/fold.rs` (`mac4`) | `0` (spill/bounds-check cleanup is Class A below) |
| **B1**: `heap::filled` using `Vec::resize` after `try_reserve_exact` | `crates/aspis-core/src/r0/heap.rs:5-10` | **Missing** (`crates/solmath-stark/src/heap.rs:13-16` uses `while i < n { out.push(v); }`) | **11,500–13,000 CU** on payment (`1.1%`), **10,000–12,500 CU** on all other 6 cases (~3 lines) |
| **B2**: `query_weight_mle_pairs` pre-hoisted `pairs` + single-`mod64` `doublem` | `crates/aspis-r1-cost-probe/src/f5w24_one_tx.rs:444-451` | **Missing** (`fold.rs:494-528` reloads `r`/`digits` inside query loop; `domain::doublem` uses 3 `mod64`s instead of 1) | **3,500–4,500 CU** across all 7 cases (`0.35%` payment, `0.7%` fib, ~25 lines) |

### Ranked Class A and Class B candidates

Ranked in descending order of estimated CU saving (noting both `payment-v2-declared` impact and template/`fib`/`chain` impact). Estimates come directly from the measured instruction counts and disassembly spill/bounds-check counts above.

| Rank | ID | Class | Target function(s) & change | Est. saving: `payment-v2-declared` | Est. saving: templates (`allowlist`/`claim`/`preimage`/`range_check`) | Est. saving: `fib` / `chain` | Est. lines |
|---:|---|---|---|---|---|---|---:|
| 1 | A1 | A | `solmath_stark::masking::AirWeights::accumulate` (prefix): factor block-constant `eq[j >> 4]` out of 16-slot runs, use `Prepared::new(x)`, skip dead final `power * x`, accumulate `m` in raw `[[u64; 5]; 16]` limbs | 0 (uses `Declared`) | **45,000–55,000** (`5.0%–6.1%`) | 0 / 0 (unmasked) | ~40 |
| 2 | A2 | A | `solmath_stark::fold::lane_vals`: hoist slice bounds check out of butterfly loop (~9k CU); restructure `mac4` accumulation to eliminate 20+ stack spills and 20 wasted `mov64`s per 4-query group | **25,000–40,000** (`2.3%–3.7%`) | **25,000–45,000** (`2.7%–4.5%`) | **8,000–12,000** / **22,000–35,000** | ~45 |
| 3 | A3 | A | `solmath_stark_air::logup::side_sums_runs`: split 1,661-insn 4-level nested loop (37.1% spills) into flat single-loop helpers and relieve the 10-accumulator register bottleneck (`r0..r4`, `d0..d4`) | **12,000–20,000** (`1.1%–1.8%`) | 0–2,000 (`claim` small LogUp) | 0 / 0 | ~55 |
| 4 | A4 | A | `solmath_stark::masking::{paired, declared}`: use `Prepared::new(x)`, skip dead final `p.mul(x)`, accumulate boundary sums and `paired` slots in raw `[[u64; 5]; 16]` limbs | **13,000–17,000** (`1.2%–1.6%`) | 0 (uses `Prefix`) | 0 / 0 | ~45 |
| 5 | B1 | B | `solmath_stark::heap::filled`: replace `while i < n { out.push(v); }` with `out.resize(n, v)` after `try_reserve_exact` (port from V2-PIN-10 `aspis-core/src/r0/heap.rs`) | **11,500–13,000** (`1.1%`) | **10,000–12,500** (`1.1%–1.3%`) | **10,000–11,500** / **10,500–12,000** | ~3 |
| 6 | A5 | A | `solmath_stark::merkle::{padding_pair_check, padding_check, parent_pair_level, parent_level}`: check 32-byte `chunks_exact` in padding (fixes 8x `ldxb` + 10 bounds checks/qword in `padding_pair_check`); mark `parent_pair_level` and `parent_level` `#[inline(never)]` to eliminate double inlining and cut 32–37% spills | **6,000–10,000** (`0.6%–0.9%`) | **6,000–10,000** (`0.6%–1.1%`) | **22,000–28,000** (`4.1%–5.2%`) / **22,000–28,000** (`2.6%–3.3%`) | ~45 |
| 7 | A6 | A | `solmath_stark::fold::{line_sums_half_g, joint_base_g, final_message_at_g}`: extract shared `#[inline(never)]` `DenseDot` slice/push helpers and store `Projected::line` as contiguous `line0`/`line1` to cut 183-insn `DenseDot::push` bloat and 24–35% spills | **10,000–15,000** (`0.9%–1.4%`) | **8,000–14,000** (`0.9%–1.4%`) | **8,000–12,000** / **9,000–13,000** | ~45 |
| 8 | A7 | A | `solmath_stark::verify::batch_claim`: eliminate `h: Vec<F>` heap buffer (stream directly into `DenseDot` or split Horner helper from dot-product helper) to cut 1,217-insn bloat and 28.5% spills | **6,000–9,000** (`0.6%–0.8%`) | **4,500–8,000** (`0.5%–0.8%`) | **500–1,000** / **4,500–7,000** | ~40 |
| 9 | A8 | A | `solmath_stark::semantic::round_eval`: fuse canonicality check, coefficient sum, and Horner pass into a single reverse pass over `chunks_exact(20)` (eliminating second load pass and per-element bounds checks) | **5,000–8,000** (`0.5%–0.8%`) | **5,000–8,500** (`0.5%–0.9%`) | **2,500–4,000** / **5,000–8,000** | ~35 |
| 10 | A9 | A | `solmath_stark_air::eval::dots`: replace indexed `rd_u32(blk, 4 * i)` and `acc[i]` inside the inner `k`-loop (57 insns/iter) with `blk[..4*k].chunks_exact(4)` + `&mut acc[..k]` | **5,000–7,000** (`0.5%–0.6%`) | 0–1,000 | 0 / 0 | ~25 |
| 11 | A10 | A | `solmath_stark::weights::PointWeights::at_table_g`: split 14,855-insn function (3,312 B frame, 37.3% spills) into 3 `#[inline(never)]` helpers (OOD accumulation, bilinear `M` contraction, opening-point weights) | **4,000–7,000** (`0.4%–0.6%`) | **3,500–6,000** (`0.4%–0.6%`) | **3,500–6,000** / **3,500–6,000** | ~50 |
| 12 | A11 | A | `solmath_stark_air::eval::run`: outline heavy arithmetic arms (`OP_PMA`, `OP_SQSUB`, `OP_MUL`, `OP_PACK4`) from the 2,892-insn dispatch `match` to reduce 22.3% spills and avoid copying `[F; 4]` temporaries in `OP_PMA` | **4,000–7,000** (`0.4%–0.6%`) | **2,000–5,000** | 0–500 / **1,500–3,000** | ~50 |
| 13 | B2 | B | `solmath_stark::fold::query_weight_mle_pairs` + `domain::doublem`: hoist `r`/`digits` limb table outside query loop (port from V2-PIN-10 `f5w24_one_tx.rs:444-451`) and reduce `doublem` from 3 `mod64`s to 1 `mod64` | **3,500–4,500** (`0.3%–0.4%`) | **3,200–4,200** (`0.3%–0.4%`) | **3,500–4,500** / **3,500–4,500** | ~25 |
| 14 | A12 | A | `solmath_stark_air::poseidon::{external_linear, internal_linear}`: eliminate 960 B stack `raw` buffer write/read pass and hoist `pp.shift` slice bounds (borderline vs `0.3%` cutoff) | **2,500–4,000** (`0.2%–0.4%`) | **2,500–4,000** (`0.3%–0.4%`) | 0 / **2,500–4,000** | ~45 |

Note on `solmath_stark::verify::parse_and_scan` (`20,722` CU on payment): its inner loop already processes `32` bytes per iteration in `23` instructions (`0.72` insns/byte, `2.5%` spills); further unrolling (`64` B) is estimated under `~800` CU (`< 0.1%`) and is below the cutoff.

### Class C candidates (format / AIR-ID / account-layout changes — estimate only, do not implement)

| ID | Idea | Format / AIR-ID impact | Estimated saving (from profile) |
|---|---|---|---|
| **C1** | Fused `SQSUBD d a b = (a - b)^2 - (a - b)` (`crates/solmath-stark-air/CU.md`) | Adds new bytecode opcode; changes payment AIR bytes & AIR ID | **2,500–4,000 CU** on `payment-v2-declared` (eliminates ~40–44 `OP_SUB` instructions + dispatch from the 294-insn program; 500–2,000 CU on `claim`/`range_check`) |
| **C2** | Block `PMAB` over packed digest lanes (`crates/solmath-stark-air/CU.md`) | Adds new bytecode opcode; changes payment AIR bytes & AIR ID | **5,500–7,500 CU** on `payment-v2-declared` (collapses 39 `OP_PMA` = 10,959 excl + 624 dispatch into ~4 block ops sharing `Prepared::new(s)` and register loads) |
| **C3** | Separate ungated vs run-gated `DOTS` opcodes | Changes bytecode format & AIR ID | **3,000–5,000 CU** on `payment-v2-declared` (avoids per-term gate check across the 3 `DOTS` = 23,416 CU) |
| **C4** | Pre-parsed `Air` / `Config` metadata stored in the registered AIR account header | Changes on-chain AIR account layout | **~5,000–5,500 CU** on `payment-v2-declared` (`air::view` = 5,267 excl / 5,553 incl; smaller ~1,500–2,500 CU on templates/`fib`/`chain`) |
| **C5** | Built-in standard Plonky3 Poseidon2-24 parameter preset flag (avoiding `air.bytes` reads in `POS2`) | Changes AIR Poseidon2 section flag & AIR ID | **2,500–3,500 CU** on 6 of 7 cases (removes ~260 bounds-checked `rd_u32`/`rd_u8` constant reads in `eval_full`/`eval_leading`/`eval_quad`/`eval_double`/`internal_linear`) |
| **C6** | 4-ary Merkle multiproofs (halving parent-level `sol_sha256` calls) | Changes proof wire format, proof size, and transcript/AIR parameters | **40,000–55,000 CU** across all 7 cases (`sol_sha256` Merkle parent syscalls are ~100k CU + 61–81k Merkle loop insns; trades CU for larger sibling proofs) |

## Charon + Aeneas translation counts (before and after Class A/B changes)

Pinned translator toolchain: `charon 0.1.315`, `aeneas 0d21a9ec`, `RUSTUP_TOOLCHAIN=nightly-2026-09-17`, invoked with `charon cargo --preset aeneas --mir built --sysroot default -- --lib` followed by `aeneas -backend lean` inside a capped scope (`MemoryHigh=6G`, `MemoryMax=8G`, `MemorySwapMax=0`). Base is the `PIN-BASE:` merge `2c4b8308ed4`; final code revision is `acbdf1f160d` (after A1–A9, A11, B1, B2, A12; A10 measured and reverted).

### `solmath-stark`

| Revision | `--opaque` flags | Local funs (transparent / opaque) | Lean `def`s | External `axiom`s | Failing function bodies (`sorry`) |
|---|---|---:|---:|---:|---:|
| Base (`2c4b8308ed4`) | `TABLE_A`, `TABLE_B`, `TABLE_C`, `fold::line_sums_half_g`, `layout::_::try_new`, `verify::verify_inner` | 245 (239 / 6) | 462 | 87 | 12 |
| Final (`acbdf1f160d`) | `TABLE_A`, `TABLE_B`, `TABLE_C`, `layout::_::try_new`, `verify::verify_inner` | 266 (261 / 5) | 549 | 85 | 9 |
| Delta | `fold::line_sums_half_g` unblocked (`-1` opaque) | +21 (+22 / **-1**) | +87 | -2 | **-3** |

Functions unblocked in `solmath-stark`: `fold::line_sums_half_g` (no longer opaque), `fold::lane_vals`, `fold::joint_base_g`, and `verify::batch_claim` (all now translate cleanly). Zero new failures or opaque items were introduced. Every rewritten function in `domain.rs`, `fold.rs`, `heap.rs`, `masking.rs`, `merkle.rs`, `semantic.rs`, and `verify.rs` translates cleanly (the pre-existing `AirWeights::accumulate` enum-match wrapper error from `2c4b8308ed4` remains unchanged while all extracted helpers `prefix_accumulate`, `declared`, `paired`, `run_block`, `pow_small` translate cleanly).

### `solmath-stark-air`

| Revision | `--opaque` flags | Local funs (transparent / opaque) | Lean `def`s | External `axiom`s | Failing function bodies (`sorry`) |
|---|---|---:|---:|---:|---:|
| Base (`2c4b8308ed4`) | `logup::side_sums`, `logup::side_sums_runs` | 509 (507 / 2) | 552 | 84 | 25 |
| Final (`acbdf1f160d`) | *(none)* | 537 (537 / 0) | 653 | 82 | 16 |
| Delta | Both `logup::side_sums*` unblocked (`-2` opaque) | +28 (+30 / **-2**) | +101 | -2 | **-9** |

Functions unblocked in `solmath-stark-air`: `logup::side_sums` and `logup::side_sums_runs` (no longer opaque), `eval::selsum`, `eval::dots`, `eval::do_logup`, `eval::run`, `eval::combine`, `poseidon::internal_linear`, `poseidon::eval_leading`, `poseidon::eval_full`, and `poseidon::pos2`. Zero failures and zero opaque items remain in `logup.rs`, `eval.rs`, or `poseidon.rs`; the 16 remaining failures at that commit were pre-existing in other modules (`air.rs`, `cu.rs`, `interface.rs`, `register.rs`, `sparse.rs`, `validate.rs`).

See `crates/solmath-stark/CU-SAVINGS.md` for the complete per-commit CU ledger, final before/after table, verifier ELF size and stack frames, and static ceiling verification.


