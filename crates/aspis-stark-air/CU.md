# Compute units of the AIR interpreter on sBPF v3

All figures below are measured unless marked estimated. Harness: `crates/aspis-stark-air-payment-tests/bench` (`run.sh`), program built with Anza platform-tools v1.57 for `sbpfv3-solana-solana` with the verifier profile (fat LTO, one codegen unit, `opt-level = 2`, `panic = abort`), run in Mollusk 0.17.1 (loader v3, 256 KiB heap frame). Source: aspis-stark-air `97e803c8ba9` (interpreter) with the harness of `c551c909b8b`. Inputs: the payment AIR description (`payment_air()`, 9,260 bytes, SHA-256 prefix `1c386467c2b50964`, 295 instructions, 452 registers) and one random valid transfer statement with random claims, point and challenges; `op 4` checks that the interpreter result equals `terminal_f5w24` on these inputs before any timing. Each per-call figure is the difference between runs with 3 and 1 calls, halved, so decoding and setup cancel.

| Build | ELF SHA-256 prefix | ELF bytes |
|---|---|---:|
| overflow checks off | `47713f9398639ff2` | 675,768 |
| overflow checks on | `18e73c3653cd120b` | 816,176 |

## Whole payment AIR

| Per call | overflow checks off | overflow checks on |
|---|---:|---:|
| `terminal_f5w24` (hand-written) | 258,065 | 368,417 |
| `aspis_stark_air::evaluate` (interpreted) | 294,455 | 381,093 |
| ratio | 1.141 | 1.034 |
| `validate` of the description | 811,873 | 824,764 |
| `register` (validate, S1 to S7, `config_ok128`) | 979,835 | 1,003,702 |
| static ceiling `cu_ceiling` | 586,918 | 586,918 |

The verifier program builds without overflow checks, so the first column is the deployed setting. The scoping study's figure of about 294,000 CU for `terminal_f5w24` was taken on an older pin; on the current sources the same function costs 258,065 CU.

The interpreter receives the public-input buffer of section 3.4 already encoded. The hand-written terminal takes the structured payment statement and includes its own transition checks (`validate_transition_24`, 2,350 instructions in the profile) and packing; the cost of producing the buffer from the statement on chain is not part of the interpreted figure and has not been measured.

An earlier build of the same harness (`c551c909b8b`, before the `DOTS` change of `97e803c8ba9`) measured 299,066 CU for the interpreter, ratio 1.159.

## Instruction-level profile (overflow checks off, sBPF instructions per call)

Interpreter, 294,015 instructions; hand-written terminal, 257,614. Grouped by the work they do:

| Work | Interpreter | Terminal | Difference |
|---|---:|---:|---:|
| LogUp copy check (`side_sums` 91,061, `window_values` 17,702, `logup` 5,392, dispatch 286; terminal `evaluate_pair_with_selectors_24` 75,315, `pattern_values_windowed_24` 15,888, `copy_residual_24` 4,556) | 114,441 | 95,759 | +18,682 |
| Poseidon2 rounds (`POS2`; terminal `evaluate_poseidon24_quad_f` and its round functions) | 68,073 | 74,757 | -6,684 |
| Lanes, selectors and combination (`run` 61,475, `DOTS` 23,300, `SELPROD` 13,472, `SELSUM` 4,180, combination 7,885; terminal `terminal_f5w24` body and its `add_*_lanes`, `equality_value_24`, `Selectors24::active`, transition checks) | 110,312 | 86,849 | +23,463 |

The copy check loses most of its difference in `side_sums`: 2,485 `mod` instructions and 7,168 branches against 740 and 1,634 in the hand-written copy, from the per-entry read of `hi[block]` into three lazy accumulators, the per-entry condition test (a public-bit read for gated entries) and the per-group window bookkeeping. The lane section loses it in the dispatch loop of `run` (8,870 branches) and in short arithmetic instructions that each reduce their result, where the hand-written `add_*_lanes` functions accumulate a whole lane list unreduced and reduce once.

Two fused forms would remove most of the remaining overhead:

1. A compiled copy table: at registration, split each `(side, lo)` group into unconditional and per-condition runs and store, per run and window, the block list, so that the LogUp inner loop is a branch-free sum of `hi[block]` over a list, with one condition test per run. This is the schedule that `evaluate_pair_with_selectors_24` hard-codes.
2. A weighted lane instruction `LANES d, m, (r_t, sr_t, gate_t)`: `d = sum_t [gate_t] sr_t r_t` over registers with M31 or public scalar weights, accumulated in unreduced 64-bit limbs and reduced once, replacing the chains of `MUL`, `FMA`, `LINC` and `SUM` that build the payment's value, schedule and path lanes.

## Per instruction kind

Cost of one more instance of each kind appended to the payment program (`r` copies, increment over the payment run divided by `r`), and the static ceiling of the same instance. The forms with a suffix are the operand counts that occur in the payment program (`sum57` is a `SUM` of 57 registers, `dots20` a `DOTS` of 20 terms with `k = 10`, `selprod6` a `SELPROD` of length 6).

| Kind | r | overflow off | overflow on | ceiling |
|---|---:|---:|---:|---:|
| add | 16 | 95 | 93 | 120 |
| sub | 16 | 100 | 99 | 120 |
| mul | 16 | 195 | 193 | 230 |
| sqr | 16 | 120 | 119 | 180 |
| sqsub | 16 | 154 | 155 | 180 |
| mulc | 16 | 81 | 79 | 140 |
| addc | 16 | 69 | 70 | 140 |
| fma | 16 | 199 | 197 | 240 |
| pack4 | 16 | 133 | 137 | 180 |
| pma | 16 | 304 | 306 | 390 |
| sum3 | 16 | 144 | 273 | 370 |
| sum4 | 16 | 171 | 342 | 460 |
| sum6 | 16 | 225 | 480 | 640 |
| sum45 | 16 | 1,278 | 3,171 | 4,150 |
| sum57 | 16 | 1,602 | 3,999 | 5,230 |
| linc2 | 16 | 240 | 294 | 500 |
| linc3 | 16 | 324 | 404 | 690 |
| linc20 | 16 | 2,542 | 3,104 | 3,920 |
| linc30 | 16 | 2,634 | 3,416 | 5,820 |
| ldcol | 16 | 49 | 52 | 120 |
| ldcols | 16 | 68 | 70 | 560 |
| ldpub | 16 | 81 | 91 | 120 |
| ldch | 16 | 42 | 45 | 120 |
| ldchs | 16 | 61 | 63 | 160 |
| ldk | 16 | 47 | 50 | 120 |
| mulp | 16 | 110 | 110 | 140 |
| sel | 16 | 92 | 91 | 120 |
| emit (with its share of the theta combination) | 16 | 179 | 179 | 250 |
| emitsum | 16 | 101 | 102 | 120 |
| rowsel | 16 | 1,534 | 1,534 | 2,120 |
| selprod4 | 16 | 2,772 | 2,834 | 3,320 |
| selprod6 | 16 | 10,770 | 10,982 | 12,920 |
| selsum (payment active-row set) | 2 | 4,235 | 8,029 | 9,988 |
| dots6 | 2 | 4,831 | 6,779 | 9,300 |
| dots20 | 2 | 9,322 | 12,703 | 19,100 |
| pos2 (one sixteen-row Poseidon2 block) | 2 | 68,609 | 89,182 | 125,000 |
| logup (payment copy table, `k = 2`, 278 entries) | 2 | 114,693 | 159,246 | 284,480 |

## Static ceiling

`cu_ceiling` (`src/cu.rs`, section 7 of `AIR-FORMAT.md`) is computed from the description alone. Its coefficients are set at least 1.1 times above the larger of the two measured per-instance costs in the table above, and for the payment AIR the ceiling (586,918) is 1.54 times the largest measured evaluation (381,093, overflow checks on). The `logup` and `pos2` terms have the most slack (1.79 and 1.40 times).

## Run records

The final measurement ran on BUILD_HOST in a `systemd-run --user --scope -p MemoryHigh=6G -p MemoryMax=8G -p MemorySwapMax=0 -p CPUQuota=200%` scope: exit 0, 15.7 s wall (program builds cached), peak RSS 257,636 KiB. The preceding run on `c551c909b8b` built both programs and runners: exit 0, 69.4 s, peak RSS 663,300 KiB. Earlier attempts failed and were fixed in the harness: the runner lock file pulled incompatible Solana crates (fixed by the solmath-fields bench lock), two functions exceeded the 4 KiB sBPF frame (the validator's `POS2` degree rule and the program's statement decoding), and the program's allocator ran past Mollusk's default 32 KiB heap (the runner now requests 256 KiB).
