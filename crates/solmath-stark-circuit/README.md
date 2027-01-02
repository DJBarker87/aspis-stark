# solmath-stark-circuit

`solmath-stark-circuit` is a Rust library for writing circuits for the solmath-stark verifier. A circuit is a set of named base-field columns over `2^n` rows, public inputs, and constraints `lhs = rhs` attached to rows by selectors. The crate compiles a circuit to an AIR description in the format of `crates/solmath-stark-air/AIR-FORMAT.md`, fills in every layout and protocol field, chooses the protocol parameters, generates the trace from the same definition, checks it natively with named failures, and proves and verifies with the solmath-stark prover (`crates/solmath-stark-prover`) and verifier core (`crates/solmath-stark`). `API.md` is the interface reference; this file describes what the tool does with a circuit and what it refuses.

## Example

```rust
use solmath_stark_circuit::*;

let mut c = Circuit::new(rows(256));
let (a, b) = (c.column("a"), c.column("b"));
let [p0, p1, out] = c.public_inputs();
c.on_first_row(a.eq(p0));
c.on_first_row(b.eq(p1));
c.on_transition(a.next().eq(b));
c.on_transition(b.next().eq(a + b));
c.on_last_row(b.eq(out));

let compiled = c.compile()?;
let trace = c.witness(&Inputs::new().set("pub0", 2).set("pub1", 3))?;
let proof = compiled.prove(&c, &trace)?;
assert!(compiled.verify(&proof.publics, &proof.bytes));
```

`cargo run --release --example circuit_demo -- fibonacci` prints, on an Apple-silicon laptop:

```text
rows: 256 (2^8)
columns: 4 committed of 255 (2 circuit columns, the rest helper and mask columns)
program: 20 instructions, 3 constraint lanes, 10 registers
sumcheck degree: 10
configuration: blowup 2^15, 18 queries, 1 out-of-domain points; registration bound 2^-128
interpreter ceiling: 14504 CU (static bound)
verify ceiling: 433842 CU (verifier program's static bound; registration needs at most 1,390,000)
verify cost: about 398267 CU (estimated: ceiling x 0.918, the highest measured ratio)
proof: 39916 bytes, 42 staging transactions of 960 bytes
description: 320 bytes, 1 staging transactions, then 1 REGISTER_AIR instruction(s) in one transaction
proving: about 1.61 s (estimated from measured prover throughput)
fits one transaction under 1400000 CU: yes
proved in 1.36 s: 39916 bytes
verified: true
```

A trace with one wrong cell is refused before proving:

```text
constraint `b.next = a + b` (tests/fib_e2e.rs:11) fails at row 16: left = 5, right = 10946
    b.next = 5
    a = 4181
    b = 6765
```

## What the compiler does

1. Every constraint becomes `lhs - rhs` multiplied by its selector (`on_every_row` has none). The expressions are merged into one hash-consed DAG: identical subexpressions are computed once and constants are folded.
2. Row selectors are the multilinear row indicators of the format: `first` and `last` are `ROWSEL 0` and `ROWSEL 2^n - 1`, `transition` is `1 - last`, `row(r)` is `ROWSEL r`, and `periodic(k, r)` is output `r` of `SELPROD` over the low `k` row bits. When the circuit has copy links, row indicators are products of the copy check's high and low `SELPROD` blocks instead (one multiplication each); without copy links, the compiler emits a `SELPROD` pair (reusing `POS2`'s `selprod_low(4)` when cheaper) whenever it beats direct `ROWSEL` in static CU cost.
3. A current-row cell is read at the identity opening and a next-row cell at the successor opening. At the last row the successor opening reads row 0, so `on_every_row` constraints with `next()` wrap and `on_transition` constraints exclude the last row, as stated.
4. Instruction selection uses the cheaper forms of the format where they apply: `PMA` packs four constraints with the same selector into one constraint lane (and `PACK4` four unselected ones), which is sound because every constraint value is an element of M31 on the Boolean hypercube; selected chunks with provably disjoint Boolean-row supports are further packed into shared `PMA`/`FMA` lanes; linear combinations emit version-2 `LANES` (`FLAG_LANES`) when the 64-bit accumulator bound holds and `LANES` lowers the static cost, falling back to `SUM` or `LINC`; a product added to a sum becomes `FMA`; `x (x - 1)` becomes `SQSUB`, `x x` becomes `SQR`, a product with a public input `MULP`, with a constant `MULC`, and an added constant `ADDC`; `Circuit::public_bit` declares bit-typed public inputs (`pub_type = 1`, checked `< 2` by the verifier core) and lowers `p ? a : b`, `p * x`, and `(1 - p) * x` to `SEL`; `Circuit::bind_blocks` lowers `K`-element (`1 <= K <= 16`) public and constant block contractions to `DOTS` (`flags = 1`) and `ceil(K / 4)` packed lanes. Cells of consecutive columns at the same opening are loaded with one `LDCOLS`.
5. Registers are allocated by a linear scan over blocks (runs of registers an instruction reads or writes together) with first-fit placement and reuse after the last access, within the format's 1,024 registers.
6. Copy links (`Circuit::copy`, `Circuit::copy_tuple`, `Circuit::copy_tuple_when`) become one LogUp table: contiguous and non-contiguous column slices share packed `lanes` and `Window::Direct`/`Window::Concat` windows, each link is a producer entry and a consumer entry with its own tag (optionally gated by a bit-typed public input); a row appears at most once per side and a table has up to four sides of each kind. When the copy schedule's run-encoded version-2 table (`FLAG_RUNS`) has a lower verify ceiling (or equal ceiling with a smaller description) than the version-1 table, the compiler emits version 2 with `FLAG_RUNS`. The copy check is emitted at the end of the program exactly as the registration rules S8 to S10 require: `LOGUP` with activity register 1 over the two `SELPROD` blocks, its two outputs as the last two constraint lanes, and the sum term `mu h_1 + mu^2 (1 - act) h_1 + mu^3 h_2 + mu^4 (1 - act) h_2` of the payment AIR.
7. The Poseidon2 primitive emits the `POS2` macro-instruction with the state and witness columns loaded as blocks, the local-row selectors of `SELPROD` over the low four row bits, and, when values are absorbed, an input block that ends in the current state.
8. The layout is the registration layout of AIR-FORMAT.md section 5.1: circuit columns as base columns, then the C2 columns (the two helper columns with copy links, otherwise one column no constraint reads, because the verifier core commits at least one; with `masked(true)`, two additional reserved C2 columns are appended for prefix masking), then the mask column; four challenges before the C2 root, theta at row 4, the zerocheck point from row 5. The soundness counts and the sumcheck degree (the format's own degree bound) are filled in from the program.
9. Calling `Circuit::masked(true)` enables version-2 prefix masking (`FLAG_PREFIX`): the active trace lives in the low prefix of the doubled trace (`active_rows(r)` selects an odd power of two in `2^7..=2^19` so total rows double cleanly to an even power of two `2^8..=2^20`), active constraints are gated by the prefix selector, the witness generator and checker operate over the active prefix, and `prove` zero-pads the inactive half while the prover populates the masking columns.
10. `solmath_stark_air::validate` and `solmath_stark_air::register` run on the result; a description that either refuses is an error, never returned.

## Parameters

The author gives the row count. For every log blowup `b` with `n + b <= 24` (the default bound on the prover's evaluation domain; `Params::max_log_domain` raises it up to the format's 28) and every number of out-of-domain points from 1 to 4, the tool finds the smallest query count that passes `config_ok128`, the exact registration check of 128-bit security. Among these it picks the configuration with the lowest `VERIFY` ceiling of the verifier program (ties: smaller proof). `Params` fixes any of blowup, queries and out-of-domain points. The multiproof capacities are the worst case for the query count and tree depth, `sum_{l=1}^{d-1} min(q, 2^(d-l)) + 2 - q` (347 for 21 queries at depth 21).

## Cost report

| Figure | How it is obtained |
|---|---|
| columns | committed columns against the format's 255 |
| program | instructions, constraint lanes, registers |
| sumcheck degree | the format's degree bound of the compiled program |
| interpreter ceiling | `solmath_stark_air::validate`, a static bound on the constraint interpreter's CU |
| verify ceiling | `solmath_stark_air::ceiling::air_verify_ceiling`, the verifier program's static `VERIFY` ceiling (interpreter ceiling plus masking cost and core model); the program registers a circuit only when it is at most 1,390,000 |
| verify cost | estimated: the ceiling times 0.918, the highest ratio of measured `VERIFY` cost to ceiling over the five AIRs the verifier program measured |
| proof | exact size from the wire layout |
| staging | transactions of 960 bytes for the proof and the description, and `ceil((64 + len) / 10240)` `REGISTER_AIR` instructions in one transaction |
| proving | estimated: `0.2 s + 1.4e-8 s` per M31 lane-point of the evaluation domain, fitted on release-mode runs of the demo circuits on an Apple-silicon laptop |
| fits one transaction | yes when the verify ceiling is at most 1,390,000, otherwise the reason |

## Refusals

| Condition | Message |
|---|---|
| more than 255 committed columns | the circuit needs N committed columns (its own columns plus the helper and mask columns the tool adds) and the format allows 255 |
| degree bound 255 or more | a constraint has degree at least D in one row coordinate (a next-row cell counts as degree log2(rows)), above the format's limit of 254 |
| interpreter ceiling over 1,400,000 CU | evaluating the constraints may cost up to C compute units, above Solana's 1400000 per transaction, before any other verification work |
| no configuration reaches 128 bits | no protocol configuration reaches 128-bit security: with log_rows + log_blowup at most 24 and at most 64 queries the best registration bound is 2^-E |
| more than 1,024 registers, 8,192 instructions, 1,024 lanes, 65,536 description bytes, 4,096 public inputs | the count and the format's limit |
| copy links above `2^16` rows | the copy check reads row selectors over the high and low halves of the row index, which exceeds the format's 1024 registers above 2^16 rows |
| copy links over more than 64 columns, a row used by more than four links of one direction, more than 2,048 links | named with the link |
| Poseidon2 columns not consecutive | allocate them with `Circuit::poseidon2_columns` |

A circuit whose verify ceiling exceeds 1,390,000 compiles and registers under `solmath_stark_air::register`; its cost report says it does not fit one transaction and why.

## Equivalence of the checker and the compiled description

For every row `r` of a trace, the native checker (`Circuit::check`, `Circuit::check_rows`) finds no failing constraint and no failing Poseidon2 block at `r` if and only if every constraint lane of the compiled description vanishes when the AIR interpreter runs it on the column values at the openings of `r` (identity: row `r`; successor: row `r + 1 mod 2^n`) at the Boolean point of `r`. Copy links are a property of the whole trace: the checker accepts them if and only if, with the helper columns the prover builds, the interpreter's sum terms add up to zero over the rows (with probability over the challenges).

`tests/differential.rs` tests this on 240 random circuits (random expression DAGs over 1 to 10 columns and up to 3 public inputs, current and next rows, constants, shared subexpressions, every selector kind, a third of the constraints algebraic identities, a quarter of the circuits with copy links) at 1,024 rows on traces over a small alphabet, and on every demo circuit with honest and broken traces: 245,760 rows of random circuits (99,902 satisfying, 145,858 not) and 24,576 rows of demo circuits, with the crate's overflow checks on and off. Every compiled description in that test also passes a transcription of the registration rules S8 to S11.

## Demo circuits

`src/demos.rs`: Fibonacci, Fibonacci with two copy links, a range check (16 Boolean columns bounding each step of a sequence), a three-column circuit with degree-3 constraints, a Poseidon2-24 hash chain, and a Merkle path of Poseidon2 compressions with a path bit per level. `tests/demos.rs` carries each through compile, register, witness, checker, prove and verify, and checks that a wrong public input and flipped proof bytes are rejected and that a broken trace is refused by the checker with a named failure and by the prover when the checker is skipped.

## Zero knowledge

By default, a compiled circuit randomises the leaf salts and mask column only. Enabling `Circuit::masked(true)` emits a version-2 `FLAG_PREFIX` description with two reserved C2 masking columns and doubles the trace length so witness rows occupy the active prefix. `crates/solmath-stark-prover/MASKING.md` and `crates/solmath-stark/ZK-DESIGN.md` describe the masking scheme and its scope.
