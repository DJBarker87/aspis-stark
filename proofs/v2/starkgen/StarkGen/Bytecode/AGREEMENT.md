# From accepted AIR bytes to the Lean hypotheses

The reference here is `9f25184162605bb57dbcc1c13e82cc3fd24a7229`.
Paths below are relative to `crates/solmath-stark-air/src`. The prefix
`core/` denotes `crates/solmath-stark/src/`. Lean names belong to
`StarkGen.Bytecode`, primarily `Checks.lean`.

For a byte slice b, require `register.rs::register(b) = Ok(info)` and
the extra S9 comparison below. The pinned check alone admits the
three helper aliases in the differential corpus. Use
the **same** slice for the view, configuration and evaluation. Use `builder.rs::decode/decode_instr` as the owned projection.
The projection to d reads every section of that view, preserving all indices and list order
except for the canonical entry order described below. The refinement to
prove is one-way. Each successful check must imply its corresponding Lean
test on d. Together the rows give `validOk d = true`, `scopeOk d = true`,
`(configOf d).withM31.ok128 = true` and `s8 d = s9 d = s10 d = s11 d = true`
(each separately). These are exactly `Registered d ∧ Scope d`. The
configuration consumed by the core is a further consistency requirement.

“Transcribed” means a hand-written mathematical counterpart of the Rust
check. It does not assert program equivalence. “Projection” identifies a
representation change or a partial counterpart. “Model” denotes a Lean
specification implemented on the Rust side. Rule numbers follow
`AIR-FORMAT.md` §5.

| Rule | Rust computation | Lean definition and correspondence |
|---|---|---|
| Parsing and 1 | `format.rs::rd_u8/rd_u16/rd_u32`, `air.rs::view`, `rowset_len`, `table_view`, `validate.rs::validate_impl` | Projection. `Wire.byte/word/long/directory`, section readers, `Wire.Decodes` for one table, `Differential.parse` for no tables. Require exact consumption, little endian integers, counts, flags and reserved fields. `Description` drops proof magic, variant and domain contents, retaining seed length and slot counts. `formatOk` checks the version and features. |
| 2, fields | `validate.rs::validate_impl`, `check_rowset`, `lists_intersect_u8/u16` | Transcribed for projected fields. `shapeOk`, `openingOk`, `protocolOk`, `pubsOk`, `constsOk`, `poseidonOk`, `splitOk`, `rowSetOk`, counts in `validOk`, `prefixOk` for the active set, free-cell capacities, tau, reserved columns and active copy endpoints. |
| 2, tables | `validate.rs::check_table/check_entry/check_runs`, `air.rs::table_entries/compile_runs` | Projection. `tableOk`, `windowsOk`, `entryOk`, `keyLt`, `formatOk`, `compileRuns`. Expand runs, then sort entries by (side, lo, block) for d. Keep the actual run order in `schedule`. Require re-compilation to the exact runs, including block order and run boundaries. `Schedule.lean` proves expansion up to permutation and equality of the side sums. |
| 3 | `air.rs::instr_len`, `validate.rs::validate_impl` program loop | Projection. `Wire.instr`, `gate`, `scalar`, `block`, `flag`, `Wire.Sequence` and `formatOk`. `Instr` already represents a complete known instruction. |
| 4 | `validate.rs::validate_impl` register and block bounds | Transcribed. `walkGood` on `reads` and `writes`, using `blockList`. |
| 5 | Same loop, protected registers | Transcribed. `walkGood` excludes writes to 0 and 1. |
| 6 | Same loop, initialized operands | Transcribed. `Walk.init`, `walkGood`, `walkStep` update `defd` after reading. |
| 7 | Same loop and `overlaps` | Transcribed. `multiOut` and `disjointL`. |
| 8 | Same loop and `check_sref/check_bref/check_bit_pub` | Transcribed. `operandOk`, `srefOk`, `brefOk`, `gateOk`, `Description.isBitPub`, `smax` and the LANES accumulator bound. |
| 9 | Same loop, POS2 | Transcribed. `operandOk` checks the parameter section. |
| 10 | Same loop, output totals | Transcribed. `walkStep` and `validOk` check the emit and sum counts. |
| 11, S11 | Same loop and epilogue, `opening_degree`, `pos2_degree`, `dmax/dadd/dscale` | Transcribed. `openingDeg`, `pos2Deg`, `logupDeg`, `outDeg`, `dmax/dadd/dscale`, `walkStep`, `degreeBound`, `gateDegree` and `s11`. Both output degrees must be strictly below saturation in every coordinate. |
| 12 | `validate_impl` with `cu.rs::instruction_parts/gated_worst/epilogue` | Omitted. Rust acceptance additionally enforces the resource ceiling. |
| 13 | `validate_impl` compares declared counts | Transcribed. `validOk` compares `nEmit`, `helpers`, `linksCount`, `linkDegreeCount` with the protocol fields. |
| S1–S7 | `register.rs::scope` | Transcribed. `scopeOk` checks the mask layout, helpers, challenge schedule, copy cardinalities and field limit. `scopeWalk/scopeStep` track identity loads, base windows, helper and challenge provenance, two repetitions and emitted lookup outputs. `pairsOk` checks producer and consumer tags and conditions. S6 follows from 11 and 13. |
| S8–S10 | `register.rs::scope_lanes`, `regs_of`, `Tag::clean`, `is_selprod_block`, `set_his/set_contains` | Transcribed on tags and lists. `scope'Walk/scope'Step`, `Tag.isClean`, `s8` for clean lanes and the final lookup pair, `tailOk` for the exact tail, aliases and preserved operands, `s10` via `logupGood`, `selectorBlocks`, `selectorsOk` for clean inputs, selector provenance and activity. |
| Additional S9 | `register.rs::scope`, after the two individual helper checks in OP_LOGUP | `s9` adds `helperPair` via `LogupRec.separate`. Compare column provenance before writing either destination. `scope_distinct` derives the inequality from `Scope`. |
| 14, parameters | `register.rs::model_params/derive`, `core/ok128.rs::derive/least_threshold/ceil_div` | Model. `configOf`, `leastThreshold`, `ceilDiv` use naturals. Compare all fields including the mask opening, OOD count, thresholds, list cap and three exception caps on successful derivation. |
| 14, decision | `register.rs::config_ok128/wf_side/upper128`, `core/ok128.rs::wf/side/upper_le_pow2` | Model. `StarkGen.Config.withM31/WFc/rowUpper/upper/Ok128/ok128` in `Registration.lean`. Rust's checked integer arithmetic must imply the exact rational inequalities with the same M31 atoms and query upper bound. |
| Core use | `interface.rs::config_params/stark_config`, `air.rs::Air::weights`, `core/config.rs::Config::validate` | Projection. Match `Shape` and `Protocol` fieldwise, including points in order, tau, challenges, column partitions, slot sizes, queries, draws and folds. Use `cfgOf` for sizes and `verifierZk` for prefix or disabled weights. Preserve the omitted serialization fields and bind the hash of b in the registered transcript. The hash and core validation have no counterpart in `Registered`. |

## Active rows

`air.rs::view` calls `format.rs::valid_v2_flags`. The two new bits are
8 for INTERVAL and 16 for ACTIVE_RUNS. The flags exclude each other and
require PREFIX. `Wire.flagWord` and `layoutOk` use the same representation,
with the suffix decoded by `Wire.shapeSection` as in `builder.rs::decode`.
The indices in the following table refer to the pinned `validate.rs`
function `validate_impl`. The companion functions are in `sparse.rs`.

| Lines | Rust | Lean |
|---|---|---|
| 642–644 | `layout_length_ok`, `intervals` | `shapeSection`, `layoutOk`, `intervals`. The extra bytes encode one u32 or one to eight pairs. The implicit masked interval ends at N/2. |
| 668–670 | `alignment` | `alignedOpening` asks whether some 2ᵏ above the XOR mask divides every endpoint. This is equivalent to comparing with the lowest set bit of the bitwise OR. |
| 734–744 | `padding_fits`, `reserve_next`, `channel` | `prefixOk`, `orderedRows`, `layoutOk`, `paddingFits`, `reserveNext`, `channel`. Require strict gaps and h < N. Exclude the single run [0,h) from ACTIVE_RUNS. Subtract each occupied length and the corresponding digit counts including reserved successors. Keep the D capacity and U,V,D column checks. |
| 1032, 1048 | LDCOL, LDCOLS | `prefixOk` excludes the last three columns from both loads. |
| 1374–1390 | `alignment`, coordinate scan | `gateDegree` is zero on coordinate j when every endpoint is divisible by 2ⁿ⁻ʲ. `degreeBound` adds this charge after taking the maximum of the two lane bounds. `s11` checks saturation separately. |
| 1404–1410 | `air.rs::table_entries`, `is_active` | `prefixOk` checks `containsRow` for every expanded entry, on both sides. |

`eval.rs::combine` uses `sparse.rs::gate` after adding the sum terms.
`runGate` sums the differences of two cuts. The recurrence for
`core/masking.rs::below` is `below_step`, with `below_full` at N.
`register.rs::scope`, `model_params` and `config_ok128` use the same
counts for all layouts with fixed dimensions and declared degree.
`ceiling.rs::air_verify_ceiling` charges `mask_cost` separately from the
interpreter cost, which includes `sparse.rs::gate_cost`.

## Differential evidence

`Differential.lean` writes `agreement.tsv` in the working directory via
`#eval write`. Place a copy of `vectors/payment.v1` alongside the working
directory outputs for `#eval writeActive`. Each line is a zero-based decimal index, a lowercase Boolean
and the entire lowercase hex description, separated by tabs. Start from
`solmath-stark/tests/vectors/fib_n10_b13_q21/air.bin`. Vary the two row
selectors, arithmetic, LANES, framing, operand bounds, protected writes,
protocol fields and dirty mask-column dependencies. A parse failure gives
false. A change to the numeric parameter tuple stops generation.
`checks_iff` justifies reuse of `Fibonacci.registered_10_13` for that tuple.
The original corpus exercises a single security configuration. Payment adds two
one-table positives with a second configuration.

`differential_source.py` extracts the pinned Rust registration path into a
standalone comparison runner. Its file header gives the build and invocation.
The comparison is against `register(&bytes).is_ok()`. These examples test
agreement. General parser coverage, the per-rule implications above and
the configuration projection require separate proofs.

At the pinned revision the runner matched all 6,144 distinct slices
(3,114 accepted and 3,030 rejected) and registered both payment files with
33 constraints and degree 27. The corpus SHA-256 is
`a344c9fda3a708b39a134026e10bbb5e58af675e378b1c6b7dff92ed424c0d10`.
The runner compiles the registration functions directly, omitting
`Air::weights`, `evaluate_pieces` and `stark_config`. Its verdict checks
do not exercise those three functions.

### Active-row and S9 corpus

`vectors/active.tsv` has SHA-256
`837ae597ca1f9e125a0e3665762cfb1243e59d8cd176ddeb50996419177f7709`.
The columns give index, Lean `full`, Lean `pinned` and bytes in hex.
`full_iff` identifies the first verdict on parsed descriptions with
`Registered d ∧ Scope d`. Both verdicts compute `withM31.ok128` on the
decoded fields. The second uses `tailOk` in place of `s9`.

Indices 0–439 vary the two opening kinds (successor or XOR by 3),
degree 11–14, flags, section sizes, A, alignment and one to nine runs.
The 142 accepted layouts split into 7 implicit, 112 INTERVAL and 23
ACTIVE_RUNS. The other 298 are rejected. Indices 440–450 vary the
payment v1 helper loads, register operands and tail. Original and swapped
columns pass. Six invalid provenance or tail cases fail in both versions.

| Comparison on 451 new slices | Rust accepts | Rust rejects | Differences |
|---|---:|---:|---:|
| Pin and Lean `pinned` | 147 | 304 | 0 |
| Pin and Lean `full` | 147 | 304 | 3 |
| Pin plus one comparison and Lean `full` | 144 | 307 | 0 |

Cases 448 and 449 load both registers from column 28 or both from
column 27. Case 450 uses register 77 twice in LOGUP and its tail.
The pin accepts all three. The second Rust module in the runner inserts
only the equality rejection on the two checked provenance words at
operands 17 and 23. Both Rust modules also match all original 6,144
verdicts. The extracted runner omits `sparse.rs::gate`, which is used by
evaluation. Registration retains the pinned layout and degree checks.
