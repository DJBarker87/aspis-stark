# solmath-stark-circuit API

This crate is the circuit-writing interface of solmath-stark. An author declares named columns, public inputs and constraints; the crate compiles them to an AIR description (`crates/solmath-stark-air/AIR-FORMAT.md`), fills in every layout and protocol field, chooses the protocol parameters, generates and checks the trace, and proves and verifies with the solmath-stark prover and verifier core. The author never writes bytecode, register numbers, column indices or protocol fields.

All values are elements of the Mersenne-31 field `M = Z/(2^31 - 1)`, written as `u32` and reduced modulo `2^31 - 1`.

## 1. Fibonacci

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

let compiled = c.compile()?;                       // parameters chosen automatically
println!("{}", compiled.report);                   // cost report, before proving
let trace = c.witness(&Inputs::new().set("pub0", 2).set("pub1", 3))?;
let proof = compiled.prove(&c, &trace)?;           // checks the trace first
assert!(compiled.verify(&proof.publics, &proof.bytes));
```

The trace comes from the same definition: `a` and `b` on row 0 follow from the first-row constraints, every later row from the transition constraints, and `out` from the last-row constraint.

## 2. Rows

`rows(r)` asks for at least `r` rows. The trace has `2^n` rows with `n` even and `8 <= n <= 20` (256, 1,024, 4,096, 16,384, 65,536, 262,144 or 1,048,576 rows); `rows` rounds up to the next of these. Rows the author does not use still exist and must satisfy the constraints that apply to them.

## 3. Columns, public inputs, expressions

| Item | How to make it | Notes |
|---|---|---|
| `Column` | `c.column("name")`, `c.columns::<N>("name")` | base-field column; `Copy`; names are unique and carry the current scope prefix |
| current row | `a`, `a.cur()` | a column used in an expression means its value in the current row |
| next row | `a.next()` | row `r + 1`; at the last row it is row 0 (the trace wraps) |
| `PublicInput` | `c.public_input("name")`, `let [x, y] = c.public_inputs();` | M31 value handed to the verifier; automatic names are `pub0`, `pub1`, ... |
| constant | `5u32`, `Expr::constant(5)` | on either side of `+ - *` |
| `Expr` | `+`, `-`, `*`, unary `-`, `.pow(e)` | over columns, public inputs, constants, selectors; `Clone` |
| `Equation` | `x.eq(y)` | the constraint `x = y`; `x.is_bool()` is `x * (x - 1) = 0` |

`Column`, `PublicInput` and `Expr` do not implement `PartialEq`, so `a.eq(b)` is always a constraint, never a comparison.

## 4. Attaching constraints to rows

| Method | Rows where `lhs = rhs` must hold | Compiled form |
|---|---|---|
| `c.on_first_row(eq)` | row 0 | `first * (lhs - rhs)` |
| `c.on_last_row(eq)` | row `2^n - 1` | `last * (lhs - rhs)` |
| `c.on_transition(eq)` | every row except the last | `(1 - last) * (lhs - rhs)` |
| `c.on_every_row(eq)` | every row, `next()` wrapping to row 0 at the last row | `lhs - rhs` |
| `c.on_row(r, eq)` | row `r` | `row_r * (lhs - rhs)` |
| `c.when(sel, eq)` | rows where `sel` is nonzero | `sel * (lhs - rhs)` |

Selector expressions for `when`: `c.first_row()`, `c.last_row()`, `c.transition()`, `c.row(r)`, `c.periodic(k, residue)` (rows `r` with `r mod 2^k = residue`, `1 <= k <= 10`), and any expression built from them, columns and public inputs (for example `c.periodic(4, 0) * flag`). A selector is an ordinary factor: it adds to the constraint degree.

Here `first`, `last`, `row_r` and `periodic` are the multilinear row indicators of the format (`ROWSEL`, `SELPROD`), which are exactly 1 on their rows and 0 on every other row. A trace satisfies the compiled description at a row exactly when it satisfies every constraint whose row set contains that row (section 9 of the crate README states and tests this).

### Names

Every constraint has a name. By default it is the printed equation with column and public-input names, for example `b.next = a + b`, together with the source location of the call that added it (`#[track_caller]`). `.named("...")` on the returned handle replaces the name:

```rust
c.on_transition(b.next().eq(a + b)).named("fibonacci step");
```

The checker and the prover's refusal use the name and location.

## 5. Copy links

`c.copy(a.at(r), b.at(s))` requires the cell of column `a` at row `r` to equal the cell of column `b` at row `s`. Rows are fixed when the circuit is built. The links are compiled into the format's LogUp copy table (one table, one `LOGUP` instruction, two repetitions, as registration requires); the tool adds the two helper columns and the sum terms. Links in one circuit may connect any columns and rows.

Lookups into a table of values (membership rather than equality of fixed cells) are not available: the version-1 format's LogUp slot carries copy links between fixed positions only, and registration admits one table.

## 6. Poseidon2 primitive

The format has a macro-instruction `POS2` for the Poseidon2-24 permutation over M31 laid out in sixteen-row blocks (AIR-FORMAT.md section 4.7). A gadget reaches it through:

```rust
let p = c.poseidon2_columns("hash");          // 24 state columns + 3 witness columns, namespaced
c.poseidon2(p, None, vec![]);                 // constrain every sixteen-row block
```

In each selected block, local row 0 holds the input state, local rows 1 to 11 the intermediate states, and local row 11 the permutation output; `absorb` adds up to 24 expressions to the input lanes before the permutation. `blocks` restricts the constraint to the blocks where an expression is nonzero. The permutation uses the format's Poseidon2 section with the Plonky3 width-24 Mersenne-31 constants. `witness::poseidon2_block_rows(&state)` returns the sixteen rows of one block for witness generation. The gadget author links blocks (for example output row 11 of one block to input row 0 of the next) with ordinary constraints.

## 7. Gadgets

A gadget is a plain function that takes `&mut Circuit` and input expressions, creates its own columns inside a scope, adds constraints and witness rules, and returns output expressions:

```rust
fn square(c: &mut Circuit, x: Expr) -> Expr {
    c.scope("square", |c| {
        let y = c.column("y");                       // named "square.y"
        c.on_every_row(y.eq(x.clone() * x)).named("y = x^2");
        y.cur()
    })
}
```

Gadgets compose by calling each other; there is no trait to implement. Nested scopes give names such as `merkle.level.hash.state[3]`.

## 8. Witness generation

`c.witness(&inputs)` produces the trace and the public inputs from the circuit. Values come from, in this order for each row:

1. `c.assign(col, |ctx| ...)` closures, in the order they were added; `ctx.row()`, `ctx.cur(col)`, `ctx.prev(col)`, `ctx.get(col, row)`, `ctx.input("name")` and `ctx.input_vec("name")` read the row index, assigned cells and named inputs;
2. boundary constraints `column = expression` (first row or a fixed row) whose right side is known;
3. transition constraints `column.next = expression` whose right side reads only the current row, which fill the next row.

A public input that the caller does not supply and that a last-row or fixed-row constraint `column = public` determines is computed from the trace. Cells that no rule reaches are reported as `WitnessError::Unassigned { column, row }`. `Inputs::new().set(name, v).set_vec(name, vec)` supplies public inputs by name and private inputs (declared with `c.private_input(name)`) for closures. A `Trace` can also be filled or edited directly with `Trace::set`.

## 9. Checking, compiling, proving

| Call | Result |
|---|---|
| `c.check(&trace)` | `Report`: every failing constraint, copy link and Poseidon2 block, formatted as ``constraint `b.next = a + b` (src/fib.rs:7) fails at row 17: left = ..., right = ...`` followed by the values of the cells and public inputs the constraint reads |
| `c.compile()` / `c.compile_with(Params { .. })` | `Compiled`: description bytes accepted by `solmath_stark_air::register`, its SHA-256 id, the chosen configuration and the `CostReport`; or `CompileError` with a plain-English reason |
| `compiled.report` | columns used of 255, constraint degree, interpreter CU ceiling (static bound), estimated verification CU (labelled), proof and description sizes, upload transactions, estimated proving time (labelled), whether verification fits in one 1,400,000 CU transaction and why not |
| `compiled.prove(&c, &trace)` | runs `check` first and refuses with its report; otherwise a `Proof` from the solmath-stark prover |
| `compiled.verify(&publics, &proof)` | the solmath-stark verifier core with the AIR interpreter |

`Params::auto()` lets the tool choose the blowup, query count and out-of-domain points: the configuration with the lowest estimated verification CU among those that pass `config_ok128`. Any field of `Params` can be fixed by the caller.

What the tool fills in: column kinds and order (circuit columns as base columns, then the LogUp helper columns when there are copy links, otherwise one unconstrained helper column because the verifier core commits at least one, then the mask column), the openings (identity, and successor when `next()` is used), the challenge schedule of registration rule S3, the soundness counts, the sumcheck degree (the format's own degree bound), the Poseidon2 section when `POS2` is used, the constant pool, row sets and the register allocation.

Zero knowledge: see `crates/solmath-stark-prover/MASKING.md` for what the prover randomises today.
