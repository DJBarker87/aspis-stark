# solmath-stark-p3

`solmath-stark-p3` compiles Plonky3 `Air` descriptions over Mersenne-31 into solmath-stark circuits. It runs the AIR's `eval` with Plonky3's `SymbolicAirBuilder` (Plonky3 0.8.0), translates each recorded constraint into a `solmath-stark-circuit` constraint, and converts Plonky3 traces (`RowMajorMatrix<Mersenne31>`) into that crate's trace type. Everything after translation is `solmath-stark-circuit`: compilation to the AIR format of `crates/solmath-stark-air`, parameter choice, registration checks, the cost report, the named-failure checker, proving with the solmath-stark prover and verification with the solmath-stark verifier core. Proofs come from the solmath-stark prover; the crate does not verify proofs produced by Plonky3's own prover.

## Use

```rust
use solmath_stark_circuit::Params;
use solmath_stark_p3::{compile, trace_from_matrix};

let (t, k) = compile(&air, 256, Params::auto())?;   // translate, compile, register
println!("{}", k.report);                           // cost report
let trace = trace_from_matrix(&t, &matrix, &public_values)?;
let proof = k.prove(&t.circuit, &trace)?;           // refuses a trace the checker rejects
assert!(k.verify(&proof.publics, &proof.bytes));
```

`translate(&air, rows)` returns the circuit without compiling it, for callers that add their own constraints or choose parameters with `Circuit::compile_with`.

## Supported subset

| Plonky3 construct | Translation |
|---|---|
| main-trace variable, current row (`main().current_slice()`) | cell at the identity opening |
| main-trace variable, next row (`main().next_slice()`) | cell at the successor opening (row `r + 1 mod 2^n`) |
| `is_first_row`, `is_last_row`, `is_transition` (and `when_first_row`, `when_last_row`, `when_transition`) | the row selectors `first`, `last` and `1 - last` |
| `when(x)`, `assert_zero`, `assert_eq`, `assert_bool` and the other `AirBuilder` assertion helpers | the product or difference `eval` records; every recorded constraint must vanish on every row |
| `public_values()` | public inputs in the same order |
| constants | constants (canonical value) |
| `+`, `-`, `*`, negation | the same operations; shared subexpressions are computed once |
| periodic columns of length `2^k`, `k <= 10`, `2^k <= rows` | `sum_r col[r] * periodic(2^k, r)` (length 1: the constant) |
| `public_boundary_io` cells | a constraint `main[c] = public[i]` on row 0 or on the last row |

Row counts are `2^n` with `n` even and `8 <= n <= 20`. A Plonky3 trace must be generated at one of these heights: padding a trace changes which row is the last and so changes the meaning of `is_last_row` and `is_transition`.

## Refusals

| Condition | Message |
|---|---|
| preprocessed columns | the AIR has N preprocessed columns; the solmath-stark format has no columns fixed by the verifier, so preprocessed traces are not supported |
| extension-field constraints (permutation and lookup arguments) | the AIR records N extension-field constraints (permutation or lookup arguments); the solmath-stark format's copy check does not express them |
| `assumes_boolean_trace() == true` | the AIR reports assumes_boolean_trace: it is sound only when every trace cell is a bit, which its constraints do not enforce, and the solmath-stark trace commits field elements |
| periodic column of another length | periodic column J has period L; supported periods are powers of two from 1 to 1024 that divide the row count |
| row count not admissible | N rows: a solmath-stark trace has 2^n rows with n even and 8 <= n <= 20 (256, 1024, 4096, ...); generate the Plonky3 trace at one of these heights, since padding changes which row is the last |
| anything `solmath-stark-circuit` refuses (more than 255 committed columns, degree bound over 254, constraint ceiling over 1,400,000 CU, format limits) | that crate's message, listed in its README |

## Equivalence

For a trace `T` with `2^n` rows (`n` even, `8 <= n <= 20`) and public values `pv`: Plonky3's `check_all_constraints(air, T, pv)` reports a failure at row `r` if and only if some constraint lane of the compiled description is nonzero when the AIR interpreter of `solmath-stark-air` runs it at the Boolean point of `r`, with the columns of `T` at the identity and successor openings of `r`. Both sides evaluate every constraint polynomial with the current row, the next row taken cyclically (row 0 after the last), `is_first_row = [r = 0]`, `is_last_row = [r = 2^n - 1]`, `is_transition = [r != 2^n - 1]`, periodic column `j` equal to `col_j[r mod len_j]`, and the public boundary cells compared with their public values at row 0 or at the last row. So `T` satisfies the Plonky3 AIR as Plonky3's checker defines it if and only if it satisfies the compiled description at every row.

`tests/p3.rs` tests this row by row, against both the interpreter and `solmath-stark-circuit`'s native checker, on:

- Plonky3's own `FibonacciAir` (copied unmodified from Plonky3 v0.8.0 `uni-stark/tests/fib_air.rs` into `tests/plonky3/fib_air.rs`, MIT or Apache-2.0) with its own trace generator, a broken trace and a wrong public value;
- a Boolean-step AIR with first-row, last-row and transition constraints and public values, at 256 and 1,024 rows;
- a three-column AIR with a degree-4 constraint and a degree-3 transition;
- an AIR with two periodic columns and two public boundary cells;
- Plonky3's `Poseidon2Air` over Mersenne-31 (width 16, S-box degree 5, 4 half full rounds, 14 partial rounds, no S-box registers: 158 columns) with Plonky3's trace generator;
- 220 random AIRs written against the trait (1 to 8 columns, up to 2 public values, random expression DAGs over current and next rows, public values and constants, constraints under every selector and under `when(x)` with an expression `x`) on random traces over a small alphabet at 1,024 rows: 450,560 rows compared, 175,708 satisfying and 274,852 not, with overflow checks on and off.

For each named AIR the test also proves a trace that Plonky3's checker accepts and verifies the proof, checks that flipped proof bytes and a wrong public value are rejected, and checks that a trace Plonky3's checker rejects is refused by the checker with a named failure and by the prover when the checker is skipped.

## Example output

`cargo run --release --example p3_air -- fibonacci`, on an Apple-silicon laptop:

```text
Plonky3 FibonacciAir: 5 Plonky3 constraints, description id 1436e4342627298cbbc6796e19fb9ab3fe4489f21fdbdb2e055be65768a3e9a7
rows: 256 (2^8)
columns: 4 committed of 255 (2 circuit columns, the rest helper and mask columns)
program: 22 instructions, 2 constraint lanes, 12 registers
sumcheck degree: 10
configuration: blowup 2^15, 18 queries, 1 out-of-domain points; registration bound 2^-128
interpreter ceiling: 12970 CU (static bound)
verify ceiling: 432309 CU (verifier program's static bound; registration needs at most 1,390,000)
verify cost: about 396860 CU (estimated: ceiling x 0.918, the highest measured ratio)
proof: 39916 bytes, 42 staging transactions of 960 bytes
description: 326 bytes, 1 staging transactions, then 1 REGISTER_AIR instruction(s) in one transaction
proving: about 1.61 s (estimated from measured prover throughput)
fits one transaction under 1400000 CU: yes
proved in 1.47 s: 39916 bytes
verified: true
```

A trace with one wrong cell (row 77 of Plonky3's Fibonacci trace):

```text
constraint `transition * (main[1] - main[0].next) = 0` (Plonky3 constraint 2) fails at row 76: left = 2147483646, right = 0
    main[1] = 1113410648
    main[0].next = 1113410649
```

`-- poseidon2`: the Poseidon2 AIR fits the column limit and compiles, registers under the format's rules, proves (7.5 s, 93,484 bytes) and verifies with the core, but its cost is over one transaction:

```text
columns: 160 committed of 255 (158 circuit columns, the rest helper and mask columns)
program: 1807 instructions, 36 constraint lanes, 191 registers
sumcheck degree: 6
configuration: blowup 2^15, 18 queries, 1 out-of-domain points; registration bound 2^-128
interpreter ceiling: 304860 CU (static bound)
verify ceiling: 1750442 CU (verifier program's static bound; registration needs at most 1,390,000)
fits one transaction under 1400000 CU: no; the verifier program's static ceiling for this circuit is 1750442 CU and it registers only circuits whose ceiling is at most 1390000 CU (Solana's 1400000 CU per transaction less 10,000 for the calling program); the constraints account for 304860 CU of it
```

The same AIR with one register per S-box (300 columns), and Plonky3's Keccak and Blake3 AIRs, are refused:

```text
Poseidon2Air<16, 5, 1, 4, 14> refused: the circuit needs 302 committed columns (its own columns plus the helper and mask columns the tool adds) and the format allows 255
KeccakAir (2633 columns) refused: the circuit needs 2635 committed columns (its own columns plus the helper and mask columns the tool adds) and the format allows 255
Blake3Air (9168 columns) refused: the circuit needs 9170 committed columns (its own columns plus the helper and mask columns the tool adds) and the format allows 255
```

## Zero knowledge

By default, translated circuits randomise the leaf salts and mask column only. Call `translate(&air, rows)` and enable `t.circuit.masked(true)` before compiling to emit a version-2 `FLAG_PREFIX` masked description; `crates/solmath-stark-prover/MASKING.md` and `crates/solmath-stark/ZK-DESIGN.md` describe the masking scheme and its scope.
