# solmath-stark-explain

Diagnostics for solmath-stark. For a rejected proof the crate reports the verification stage,
the check that failed, where in the proof it failed and the likely cause. For a refused
circuit description it reports the validity or registration rule, the instruction or field,
and what to change.

The verifier core returns one of eight unit error variants (`Parse`, `Semantic`, `Query`, ...)
and the description validator returns `Error` (or `Located` via `validate_located`). This crate
re-runs the check natively, stage by stage, and explains the result for both version-1 and
version-2 descriptions (including `FLAG_PREFIX` masking, `FLAG_LANES`, `FLAG_RUNS`, and
registration rules S1 to S11).

## What it provides

- `explain_proof(description, public_pieces, proof, names) -> Report`. The verdict is always
  the one returned by `solmath_stark::verify` (through `AirEvaluator`, `&air.weights()`, and
  SHA-256, with the configuration given by `solmath_stark_air::stark_config`). The walk calls
  the core's public functions directly: `parse_and_scan`, `semantic::read_row`, the semantic
  decoders, `Transcript`, `sample_ood`, `checked_geometry`, `verify::batch_claim`, the fold
  and weight functions, `final_rounds_g`, `merkle::walk_tree`, and `merged_merkle`.
- `explain_description(bytes, registration) -> Report`. The verdict comes from
  `solmath_stark_air::validate_located`, or from `register` when `registration` is true. It
  supports format versions 1 and 2 (`FLAG_PREFIX`, `FLAG_LANES`, `FLAG_RUNS`, `OP_LANES`,
  run-encoded lookup tables, and masking rules) and registration rules S1 to S11. For rule 11
  it names the constraint that reaches the degree bound. For rule 12 it uses
  `solmath_stark_air::cu` to list the largest contributors to the CU ceiling. For rule 14 it
  reports `solmath_stark::ok128::bits` and the nearest passing configurations, each found by
  calling `config_ok128` on the changed description.
- `layout::dump` and `layout::field_at`. The first prints the wire layout of a proof for a
  configuration; the second names the field at any byte offset.
- `Report::consistent`. It is true when the walk reached the same error variant as the
  reference function. The tests require it on every case.
- An optional `SourceMap` argument. It maps constraint lanes, sum terms and instructions to a
  name and a source location, and the names of the located items are attached to the failure.
  `explain_proof` takes it directly; `explain_description_named` takes it for descriptions.

## Command line

```text
cargo run --release --example explain -- layout <air.bin> [--json]
cargo run --release --example explain -- proof  <air.bin> <public.bin> <proof.bin> [--json]
cargo run --release --example explain -- air    <air.bin> [--validate] [--json]
```

`air` checks registration (validity, S1 to S11 and rule 14); `--validate` checks validity only.
The exit status is 0 when the input is accepted, 1 when it is rejected, and 2 for a usage
error or an unreadable file.

## Example reports

All three come from the `fib-n12-b13` vector in `crates/solmath-stark-prover/tests/vectors`.

The proof with its last 48 bytes removed:

```text
proof: rejected (solmath_stark::verify returned Parse)
  circuit id: ce99a2cdec7c8feac8c8a1df44a9995599ba28653ba47656076533d99328cc4b
  configuration: log_rows 12, log_blowup 13, 4 columns, 21 queries, 2 OOD points, zk yes
  proof bytes: 71600 (this configuration: 71648)
stage:    parse
check:    proof-truncated
failed:   the proof length equals the length of the wire layout for this configuration
where:    byte 71600, field geometry[18].inv_line_x3
expected: 71648 bytes
actual:   71600 bytes
cause:    the proof is truncated: expected 71648 bytes for this configuration, got 71600
```

The proof with one bit of an opened C1 value of query 7 flipped. The expected and actual
values here are the two sides of the first-fold equation evaluated for query 7 alone:

```text
proof: rejected (solmath_stark::verify returned Query)
  circuit id: ce99a2cdec7c8feac8c8a1df44a9995599ba28653ba47656076533d99328cc4b
  configuration: log_rows 12, log_blowup 13, 4 columns, 21 queries, 2 OOD points, zk yes
  proof bytes: 71648 (this configuration: 71648)
stage:    first-fold
check:    first-fold
failed:   the first four-to-one fold of the opened columns equals the folded value at each query position
where:    byte 17948, field openings[7], query 7, tree C1, leaf 7114336, fold level 1
expected: ([446968611, 634690717, 1550601170, 855143522, 378578090] + [548776888, 1252854418, 1210659987, 929216224, 1352930481] i)
actual:   ([123862384, 732530279, 1168005625, 1773616604, 1462804605] + [324859962, 1197461051, 1835619756, 594789734, 2100417020] i)
cause:    proof bytes were altered after proving: the opened values of query 7 (fibre 7114336) do not fold to the folded value at that position, and the C1 Merkle root does not authenticate the opened leaves
```

The description with `queries` changed from 21 to 19:

```text
description: rejected (solmath_stark_air::register returned Security)
  length: 328 bytes
  constraints: 5 lanes, 0 sum terms
  degree bound: 14 (sumcheck_degree 14)
  static CU ceiling: 16,980 (limit 1,400,000)
  soundness: 120 bits by the Lean model bound
stage:    registration
check:    config-ok128 (rule 14)
failed:   config_ok128: the Lean model's error bound is at most 2^-128
where:    byte 72, field protocol (log_blowup, queries, ood_points)
expected: at least 128 bits
actual:   120 bits
cause:    the configuration reaches 120 bits; the smallest change that clears 128 is 21 queries instead of 19 (133 bits; query_draws must then be at least 21)
change:   21 queries instead of 19 (133 bits; query_draws must then be at least 21)
change:   log_blowup 14 instead of 13 (130 bits)
  rule 14: the configuration meets the 128-bit soundness bound of the Lean model (config_ok128)
```

## JSON output

`--json` prints one object. The field names are stable.

| Field | Type | Meaning |
|---|---|---|
| `subject` | `"proof"` or `"description"` | what was checked |
| `accepted` | bool | the reference function's verdict |
| `reference` | string | the reference function: `solmath_stark::verify`, `solmath_stark_air::validate` or `solmath_stark_air::register` |
| `reference_error` | string or null | the reference function's error variant, e.g. `"Query"`, `"Security"`; for a proof whose description is invalid, the validator's variant (and `reference` is then `solmath_stark_air::validate`) |
| `consistent` | bool | the walk reached the reference function's error variant |
| `facts` | object of strings | circuit id, configuration, lengths, degree bound, CU ceiling, soundness bits |
| `failure` | object or null | the failed check, below |
| `notes` | array of strings | remarks that do not change the verdict, e.g. a valid description that does not register |

`failure`:

| Field | Type | Meaning |
|---|---|---|
| `stage` | string | `description`, `registration`, `configuration`, `parse`, `encoding`, `transcript`, `sumcheck`, `claims`, `constraint-evaluation`, `terminal-relation`, `out-of-domain`, `query-sampling`, `geometry`, `first-fold`, `final-relation`, `merkle`, `allocation` |
| `check` | string | short name of the check, e.g. `proof-truncated`, `merkle-root`, `undefined-register` |
| `rule` | string or null | for descriptions: `rule 1` to `rule 14`, `S1` to `S11` |
| `message` | string | the condition that must hold |
| `location` | object | only the fields that apply: `byte_offset`, `field`, `transcript_row`, `round`, `query`, `tree` (`C1`, `C2`, `folded`), `leaf`, `fold_level`, `constraint`, `instruction`, `register`, `public_input`, `table`, `entry`, `row_set` |
| `expected`, `actual` | string or null | the two sides of the check, when they are short |
| `cause` | string | one-sentence likely cause |
| `suggestions` | array of strings | changes that make the input pass (descriptions) |
| `details` | array of strings | supporting facts |
| `names` | array of strings | names from the `SourceMap` for the located lane or instruction |

`layout --json` prints `total_bytes`, `opening_bytes_per_query` and `sections`, an array of
`{section, offset, bytes}`.

## Stages and what they can locate

A flip in one of the following sections is reported at the check of the flipped field itself:

- the header (`parse`);
- the semantic record headers (`transcript`);
- any limb made non-canonical (`encoding`, or `sumcheck` / `claims` inside the semantic
  section);
- the geometry hints (`geometry`, with the query);
- an opened C1 or C2 value, or the folded value at the query's own position (`first-fold`,
  with the query and tree);
- the other three folded values, and the final-sumcheck certificate (`final-relation`);
- salts and multiproof nodes (`merkle`, with the tree).

Other changes alter every Fiat-Shamir challenge drawn after the changed byte, so the first
check to fail comes later than the changed field:

- A canonical change to the C1 root, the C2 root, the mask sum, a sumcheck round or a claimed
  value that the constraints read is reported at `terminal-relation`. The report separates
  three cases. It names the C1 or C2 root when that root does not authenticate the leaves at
  the prover's query positions. It reports a trace that does not satisfy the constraints when
  the prover's query positions, recovered from the geometry hints, equal the ones this
  transcript draws. Otherwise it reports a transcript that differs from the prover's.
- A canonical change to a claimed value the constraints do not read, the OOD claims, the
  boundary claim, a fold round, the folded root or the final message is reported at
  `geometry`. The geometry hints were made for the prover's query positions, and this
  transcript draws different ones. The report names the group of transcript rows the change
  lies in.

Limits:

- A changed sumcheck round cannot be pinned to its round. The linear coefficient is implied
  by the running claim, so no per-round check exists.
- A multiproof root failure names the tree but not the single salt or node. Queries share
  multiproof nodes.
- A different public input and a different circuit with the same layout look the same: both
  change the seed, and the proof carries neither. The report says so and prints the circuit
  id it checked against. A non-canonical or out-of-range public input is located exactly.

## Tests

`cargo test --release` runs:

- `proof_flips`: 5,000 sampled single-bit flips (fixed seeds) for each of four proofs, plus
  flips at the start, middle and end of every section, every semantic record header, every
  geometry hint of query 0 and every part of opening 0. The four proofs are Fibonacci at
  `log_rows` 12 and 8 and the Poseidon2 chain at 10 and 8: two committed prover vectors and
  two proofs written with fixed seeds. On every flip the verdict equals the core's, the walk
  reaches the core's variant, the stage equals the stage predicted from the flipped byte, and
  the location names the flipped field.
- `proof_cases`: truncations, extensions, wrong public inputs (changed, non-canonical and
  wrong length), wrong circuits (same layout and different layout), wrong configurations
  (query count, blowup, zero knowledge), a trace that does not satisfy the constraints (from
  the prover's unchecked mode), and the two findings recorded in `NOTES.md`.
- `description_rules`: failing examples for rules 1 to 14, S1 to S11, version-2 masking rules,
  and `validate_located`, whose report names the rule and agrees with the validator.
- `description_fuzz`: 28,000 random mutations across seven valid version-1 and version-2
  descriptions (including `FLAG_LANES`, `FLAG_RUNS`, and `FLAG_PREFIX` masked descriptions).
  The diagnostic walk agrees with the validator and registration error variant on every one.
