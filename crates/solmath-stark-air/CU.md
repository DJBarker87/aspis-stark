# Compute units of the AIR interpreter on sBPF v3

All figures are measured unless marked estimated. Harness: `aspis-stark-air-payment-tests/bench` (`run.sh`; source repository, not included here), program built with Anza platform-tools v1.57 for `sbpfv3-solana-solana` with the verifier profile (fat LTO, one codegen unit, `opt-level = 2`, `panic = abort`), run in Mollusk 0.17.1 (loader v3, 256 KiB heap frame). Inputs: `BENCH_OUT=DIR cargo test --release --test payment_diff write_bench_inputs` and `--test ceiling_bench` in `aspis-stark-air-payment-tests`. Each per-call figure is a difference of runs with different call counts, so decoding and setup cancel; `op 4` checks that the interpreter result equals `terminal_f5w24` before any timing.

| Build | ELF SHA-256 prefix | ELF bytes |
|---|---|---:|
| overflow checks off | `17f275fb0293342d` | 807,712 |
| overflow checks on | `5b1edc20756a830f` | 950,984 |

The verifier program builds without overflow checks, so the first column is the deployed setting.

## Whole payment AIR

Descriptions: `payment_air_v1()` (version 1, 9,260 bytes, SHA-256 prefix `1c386467c2b50964`, 295 instructions) and `payment_air()` (version 2 with `FLAG_LANES | FLAG_RUNS`, 8,967 bytes, 294 instructions, 136 runs for 278 table entries).

| Per call | overflow checks off | overflow checks on |
|---|---:|---:|
| `terminal_f5w24` (hand-written) | 258,065 | 368,416 |
| interpreter, version 1 | 294,315 | 380,547 |
| interpreter, version 2 | 276,471 | 339,017 |
| ratio version 2 / hand-written | 1.071 | 0.920 |
| `validate`, version 1 / version 2 | 417,832 / 434,789 | 434,505 / 463,223 |
| `register`, version 1 / version 2 | 740,574 / 772,411 | 768,868 / 816,020 |
| static ceiling, version 1 / version 2 | 399,937 / 359,938 | same |

The worst measured evaluation over the four input sets of `ceiling_bench` (two random, two with every limb and base input at `P - 1` and every bit 1 or 0) is 380,681 (version 1) and 339,111 (version 2), both with overflow checks on. The prefix-masked embedding `prefix_payment()` (2^12 rows, all three flags) measures 309,908 / 373,975 against a ceiling of 395,132.

`register` includes `validate`, S1 to S11 and `config_ok128`. Against the earlier build (`validate` 862,132 and `register` 1,370,397 for version 2) the degree vectors are now packed into four words with bytewise maximum and saturating sum, the S10 entry-row check scans the row set once per distinct `lo` instead of once per entry, and `register` is split into functions whose sBPF frames stay under 4,096 bytes (the earlier `register` frame was 4,864 bytes, a build diagnostic). In the verifier program (LiteSVM, program matrix) the version-2 payment registers in 808,341 CU including account creation and hashing.

The interpreter receives the public-input buffer of section 3.4 already encoded; producing it from the payment statement on chain is not part of the interpreted figure.

## Where the compiled copy schedule is computed

| Option | Cost |
|---|---|
| (a) at registration, stored beside the description | `table_entries` + `compile_runs` of the payment table: 105,644 CU once, plus an account layout that carries a second representation of the link set |
| (b) the description carries the runs, the validator checks canonicality | 0 extra at verification; `check_runs` is part of `validate` (about 40,000 instructions in the profile of the earlier build) |
| (c) compiled per verification | 105,644 CU added to every verification |

Option (b) is the format: the run list is the canonical encoding of the declared link set itself (section 3.8.1), so the soundness-relevant object stays the declared link set and a tampered schedule is either non-canonical (rejected) or a different link set with a different AIR id (`tests/register.rs`, `v2_tampered_schedule`).

## Instruction-level profile of the version-2 interpreter (overflow checks off)

276,031 instructions per call. Grouped against the hand-written terminal (257,614):

| Work | Interpreter | Terminal | Difference |
|---|---:|---:|---:|
| LogUp copy check (`side_sums_runs` 76,170, `window_values` 17,702, `logup` 5,394, dispatch 288; terminal `evaluate_pair_with_selectors_24`, `pattern_values_windowed_24`, `copy_residual_24`) | 99,554 | 95,759 | +3,795 |
| Poseidon2 rounds (`POS2` and its round functions) | 68,073 | 74,757 | -6,684 |
| Lanes, selectors and combination (`run` 52,388, `DOTS` 23,300, `SELPROD` 13,362, `evaluate` 7,988, `LANES` 6,270, `SELSUM` 4,180) | 107,488 | 87,098 | +20,390 |

The remaining 18,400 instructions are the dispatch loop and the short arithmetic instructions: the version-2 program still has 294 instructions (42 `MUL`, 46 `SQSUB`, 44 `SUB`, 39 `PMA`, 19 `PACK4`), each paying operand decoding and register bounds checks in `run`, and the three `DOTS` pay per-term gate tests. `LANES` replaced the `LINC` and `SUM` chains but the payment's value, schedule and path lanes are built mostly from `SUB`/`SQSUB`/`MUL` chains that `LANES` does not cover. Forms that would remove most of the rest: a fused difference-square `SQSUBD d a b = (a - b)^2 - (a - b)` for the 20 column-difference booleanity checks (44 `SUB` + 46 `SQSUB` into 46 instructions), and a block form of `PMA` over the packed digest lanes (39 instructions into 4). The target of 1.03 times the hand-written cost (265,807) is not reached: version 2 is at 1.071.

## Static ceiling coefficients

Each coefficient is the largest cost measured over both overflow settings and the four input sets, plus 3 per cent, rounded up to a multiple of 5 (`src/cu.rs`). "Calibrated" means fitted to these measurements; "derived" means computed from the code path. Measured maxima are per instance (the increment of `r` appended copies over the base description, divided by `r`).

| Kind | Coefficient | Basis | Measured max (off / on) |
|---|---|---|---|
| ADD, SUB | 100, 105 | calibrated | 96 / 88, 101 / 93 |
| MUL, FMA | 205, 205 | calibrated | 196 / 185, 197 / 192 |
| SQR, SQSUB | 125, 160 | calibrated | 118 / 119, 155 / 149 |
| MULC, ADDC, MULP | 85, 75, 115 | calibrated | 82 / 79, 71 / 71, 111 / 111 |
| PACK4, PMA | 145, 315 | calibrated | 136 / 134, 301 / 301 |
| SEL | 95 | calibrated | 89 / 87 |
| LDCOL, LDCH, LDK | 55, 50, 50 | calibrated | 49 / 53, 44 / 48, 48 / 48 |
| LDPUB base or bit, extension | 95, 250 | calibrated | 79 / 92, 233 / 239 |
| LDCOLS, LDCHS | 80 + 1 m | base calibrated; per register derived (one `sol_memcpy_` of 20 m bytes, charge `max(10, 20 m / 250)`) | 77 / 76 at m = 200, 66 / 66 at m = 17 |
| EMIT, EMITSUM (with their share of the combination) | 200, 90 | calibrated | 190 / 192, 83 / 86 |
| SUM | 70 + 76 m | calibrated (linear fit m = 1 to 255) | 6,693 / 18,681 at m = 255 |
| LINC | 75 + 118 per constant term, 159 per public term | calibrated | 22,893 / 29,266 and 31,308 / 39,211 at m = 255 |
| LANES | 105 + 86 per constant term, 120 per public term; gated: 57 + 112 if open | calibrated | 22,527 / 29,675 (public), 34,767 / 41,915 (gated, open) at m = 255; 307 / 427 at 4 constant terms |
| DOTS | 145 + 23 k + per term (230 + 94 k) open, 113 closed | calibrated (corners m = 1, 255, k = 1, 4, 16, and public scalars k = 10) | 298,497 / 428,355 at m = 255, k = 16 |
| SELPROD | 195 + 177 · 2^len | calibrated (len 1 to 9) | 83,452 / 87,536 at len 9 |
| ROWSEL | 190 n | calibrated | 1,684 / 1,704 (n = 10), 3,559 / 3,599 (n = 20) |
| SELSUM | 330 + 450 per group + 68 per list item | calibrated (payment row set; 64 groups, 6,240 items) | 4,236 / 8,034; 176,428 / 439,857 |
| POS2 | 92,225 | calibrated (rate 0, 14, 24) | 68,960 / 89,538 |
| LOGUP, per challenge triple | 120 per window + 52 per direct-window lane + 4,480 + per side (100 per window + 360) | calibrated on the payment table (k = 1, 2, 4) | |
| LOGUP, version 1 table | 1,800 + 60 per entry + per (side, lo) group (320 + 160 per window) + 1,650 per side | calibrated on the payment table | 114,697 / 159,251 at k = 2 |
| LOGUP, run-encoded table | 3,750 + 75 per entry + 100 per run + 500 per (side, lo, window) + 750 per (side, lo) + 1,875 per side | calibrated on the payment table | 100,201 / 121,314 at k = 2 |
| setup and epilogue | 5,950 + 355 n + 20 per base or bit input + 40 per extension input; prefix gate 500 (estimated) | calibrated on the base descriptions at n = 10, 16, 20 | |

Gated `DOTS` and `LANES` terms are charged closed in their instruction and open in the gate ledger; the ceiling adds, for each bit input, the larger of its two totals (section 7 of `AIR-FORMAT.md`). In the payment the two 20-term `DOTS` are gated by the same 20 bits with opposite gates, so the ledger charges one of them open.

Every one of the 97 bench descriptions (the payment in both versions and masked, the bases at n = 10, 16 and 20, and every kind and operand shape above) measures at most its static ceiling in both settings; the smallest margins are 1.9 per cent (`LOGUP` on a version-1 table, k = 1) and 2.9 per cent (the n = 20 base).

## Ceilings of the registered AIRs

| AIR | Version | Interpreter ceiling | Measured |
|---|---|---:|---:|
| payment | 1 | 399,937 | 380,681 (worst of the bench sets) |
| payment | 2 | 359,938 | 339,111 |
| program matrix Fibonacci (`fib-n10-b13`) | 1 | 16,620 | |
| program matrix Poseidon2 chain (`chain-n10-b13`) | 1 | 135,048 | |

The Fibonacci and chain AIRs have no `SUM`, `LINC` or table to convert; `Desc::to_v2` returns them unchanged in version 1. In the program matrix the version-2 payment registers (verify ceiling 1,183,937 against the maximum 1,390,000) and verifies in 1,049,758 CU; the Fibonacci and chain AIRs verify in 541,124 and 845,407 CU against verify ceilings of 610,859 and 961,824.
