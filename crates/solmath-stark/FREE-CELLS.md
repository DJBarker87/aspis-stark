# Masking unused cells of the compiled circuits

Only allowlist passed the joint rank guard at its unmasked size, on 1,999
of 2,000 transcript samples. The prefix implementation already fits
allowlist in 1,024 rows. None of the seven circuits saves a row with the
proposed change alone.

## Results at the unmasked size

B indices start at zero in allocation order. The two H columns are the
LogUp helpers. Each count in a range applies to each column separately.
The [full table](free-cells.csv) gives counts by channel, required rank,
minimum and maximum observed rank and passes for every column, including
spare D. The joint test also requires the U,V determinant to be nonzero.
All 14,000 samples passed that determinant test.

| Circuit | N | Prefix N | Tightest B, free / required | H each | D selected + required spare | All B pass | Joint pass | Verdict |
|---|---:|---:|---|---|---|---:|---:|---|
| Gadget payment | 1,024 | 4,096 | B3–5 39/101 | 0/81 | 280 + 80 | 0 | 0 | Fallback. Need at least 62 more cells in each of B3–5, 54 in B0–2 and B6–9, and a different helper layout. |
| Allowlist | 1,024 | 1,024 | B0–9 176/101 | none | 280 + 80 | 1,999 | 1,999 | Fits at 1,024 on passing tapes. |
| Claim | 1,024 | 1,024 | B0–9 176/101 | 0/81 | 280 + 80 | 2,000 | 0 | Fallback for both helpers. |
| Preimage | 256 | 1,024 | B0–23 64/92 | none | 224 + 75 | 0 | 0 | At least 28 more free cells per state column and 43 more spare D cells. First candidate 1,024. |
| Range check | 256 | 1,024 | B0–23 64/92 | none | 224 + 75 | 0 | 0 | Same deficits as preimage. First candidate 1,024. |
| Fibonacci | 256 | 1,024 | B0–1 0/92 | none | 88 + 75 | 0 | 0 | Fallback. Both recurrence columns need 92 free cells each. |
| Poseidon2 chain | 256 | 1,024 | B0–23 0/92 | none | 224 + 75 | 0 | 0 | Fallback. Need 92 free cells per state column and 43 more spare D cells. |

Each pass count has denominator 2,000. The only sample with enough cells
and a failed rank was allowlist seed 536. All 24 state columns had rank
97 instead of 101. Even B0–9 have 44 cells per channel for 19 queries.
The auxiliary columns and D passed on that tape. Counts alone cannot
replace the guard.

I used the default gadget templates with masking disabled, the transfer
fixture in the example and the 256-row circuit demos from
`tests/v2_features.rs`. Prefix N comes from the masked template or demo.
For payment the compiler pads the 1,024-row circuit to 4,096. Its estimated
prefix ceiling is 1,709,190 CU, above the 1,390,000 CU program limit.
The row count describes the compiler layout.

## Which cells can change

`Circuit::free_base_rows` in
[compile/free_cells.rs](../solmath-stark-circuit/src/compile/free_cells.rs)
starts with every cell free and marks the following reads. The compiler's
`node_support` gives a superset of the Boolean rows where a selector can
be nonzero. It treats public values and trace leaves as unknown. Products
intersect supports, sums take unions, and subtraction removes a subset
only for exact indicator functions. The lane packing in
`pack_disjoint_chunks` uses those supports without tracking individual
column reads.

* On the support of each selector mark the leaves of the selector and
  both sides of its equation. With no selector use the whole cube. Mark a
  successor read at (r + 1) mod N. For each DOTS term intersect local and
  term support and mark both selectors and the bound expressions there.
* For POS2 within block support, local rows 0 through 10 read current and
  successor state, row 0 reads absorption inputs and rows 2 through 5 read
  the three auxiliary columns. Mark the block expression on each step.
  The gadget unit emits POS2 even in unused blocks. Before other constraints,
  each block leaves only rows 12 through 15 free in the state.
* Mark both endpoints of every scalar and tuple copy, including every lane
  and every public condition. The compiled LOGUP uses activity one and its
  sum reads both helpers throughout the cube. Neither helper has a free cell.
  With no table the unmasked C2 placeholder is unused. U and V replace the
  placeholder in the trial layout.

A change outside every read preserves the Boolean equations because
on the remaining rows a selector vanishes identically. Off the cube
the same change can affect round polynomials and the terminal evaluation.
A hand-written program needs a separate analysis of its reads.

For each fixture the example checked the original trace, replaced all
declared free cells together with reproducible SHA-256-derived M31 values
and checked again, retaining the original helpers. Both `Circuit::check`
and `air::check_rows` passed. Changing B0 at row zero by one then failed
both checks in all seven fixtures. For each table the example also checked
both helper totals individually and required an edit to each helper at
N−1 to fail a row equation.

## Observation counts

Let n = log₂ N, d be the declared degree, o the number of ordinary
openings, k the number of OOD points and q the query count. Here o = 2.
At 256 rows (log blowup, q, k) = (15, 18, 1), and at 1,024 rows the
triple is (14, 19, 2). Fibonacci has d = 10 and the six other circuits
have d = 27.

For coefficient j the experiment uses the logical row `row_of(cfg,j)`,
the equality table at each ordinary opening, the even or odd OOD basis
entry and the mask weight. In a query the product of the successive
line-node doubles selected by the bits of j >> 2 goes in channel j mod 4.
The other three coordinates vanish. Each channel therefore needs at least
q free cells. The compiler uses the identity base-four digit permutation.
The example pivots each channel first and shares the remaining pivots.
This permutes the rows of the matrix in
[the prefix guard](../solmath-stark-prover/src/prefix.rs). Equal index sets
share a rank calculation.

A base column needs 5(o + 1 + k) + 4q independent M31 coordinates.
A helper needs o + 1 + k + 4q independent quintic coordinates. D reserves
the final h = n(d + 1) coefficients for the mask. Its other N − h entries
have zero mask weight and must span o + k + 4q quintic coordinates.
All deficits above are necessary counts at the stated parameters.

Only even n ≥ 8 are legal. D alone first fits at 256 for Fibonacci and
1,024 for the others. At 1,024 a single-block preimage or range commitment
would have 64 blocks with four spare state rows each, giving 256 cells
per state column. The five range rows leave 1,019 cells per range column.
These are projected capacities. Extending the recurrence or the full
chain to fill a larger domain still occupies every state row. Increasing
N with activity one never frees a helper, so payment and claim have no
finite solution under this rule either.

## The ungated relation with mask weights

Write C for the theta combination of all emitted lanes, including the
two LogUp residuals when present, and S for the emitted sum. The
[interpreter](../solmath-stark-air/src/eval.rs) computes
R(x) = eq(zeta,x) C(x) + S(x). Prefix masking multiplies R by
1 − x₀. Without the gate the prover must sum M(x) + eta R(x) over
the entire Boolean cube. Ordinary rows above the midpoint must satisfy
every applicable equation. Successors wrap modulo N and XOR reads need
only obey their ordinary domain bounds. Both endpoints of each enabled
copy still have to agree. A column may have free cells on a row occupied
in another column.

The additive polynomial M(x) = Σᵢ pᵢ(xᵢ) uses the same final h coefficients
of D. Each bit takes each value N/2 times, so the starting claim remains
(N/2) Σᵢ (pᵢ(0) + pᵢ(1)). The factor N/2 here is a multiplicity, independent
of padding. At the end [semantic.rs](src/semantic.rs) checks the D mask
claim plus eta times the evaluator result. Keep the mask functional for
every column and the zero inactive functional of [AirWeights::Prefix](src/masking.rs).
The honest decic boundary is zero. [batch_claim](src/verify.rs) includes
the supplied boundary at power zero of kappa and checks the batch through
the opening argument. Parsing the boundary alone does not check equality
to zero. There is no separate inactive sum to open in this design.

A description with this interpretation would need a distinct hash-bound
mode, exclusive with the prefix gate. Retain the existing last C1 column D,
reserve the last two C2 columns U,V, prohibit loads including overlapping
block loads of all three and keep helpers before U,V. Retain the D
capacity, degree, scope, numeric and cost checks with the new counts.
The per-column base sets affect honest proving only. The same bytecode
with a prefix bit cleared currently selects disabled weights.

### Copy balance

Let a(r) be the LOGUP activity at row r. It is separate from the outer
gate. With no table S8 permits only clean lanes and S9 permits no
EMITSUM. With a table S8 fixes the last two lanes and S9 fixes the single
sum. For each j in {1,2} define

    Tⱼ = Σ_{0 ≤ r < N} Hⱼ(r)
    Iⱼ = Σ_{0 ≤ r < N} (1 − a(r)) Hⱼ(r).

The seven-instruction suffix computes
S = (mu + mu²(1 − a))(H₁ + mu² H₂), so its cube sum is
mu T₁ + mu² I₁ + mu³ T₂ + mu⁴ I₂. Both totals range over all N rows.
With the outer prefix gate all four sums instead run over r < N/2.
The suffix uses the helper operands before the tail, even when the
last multiplication reuses a register. The four separate zero sums
belong to the semantic relation. The protocol tests their random
combination within sumcheck.

In [logup.rs](../solmath-stark-air/src/logup.rs), P and C denote producer
and consumer numerators and Dp and Dc their denominator products. At a
fixed copy challenge the residual is

    a Dp Dc (Dp (H Dc + C) − Dc P).

Away from the excluded denominator events, on a = 1 the row equation
forces H = P/Dp − C/Dc. On an empty row with a = 1 both numerators vanish,
so H = 0. The compiler sets a = 1 even there. On a = 0 the row equation
vanishes, but each helper contributes equally to T and I. Subtraction
gives T − I = Σ a H. S10 requires the selector blocks to match the table
and the activity to cover every endpoint, including run entries. Thus
Σ a H is the enabled producer reciprocal sum minus the enabled consumer
reciprocal sum. No choice of inactive cells can change this difference.
The same argument retains the ordinary copy challenge and sumcheck error
events. It does not turn a single sampled equality into four identities.

This is the algebra of `helper_diff`, `one_copy` and `copy_equations` in
[Equations.lean](../../proofs/v2/starkgen/StarkGen/Bytecode/Equations.lean).
The ungated relation needs zero additional instructions for soundness.
S11 still rejects saturation and bounds each coordinate by
max(cdeg + 1, sdeg), with no outer gate increment. The additive mask
has degree at most d. The existing `registered_concrete` specialises to
`verifierZk`, which selects zero weights on an ungated description.
For an ungated decoded description satisfying Registered and Scope,
`registered_model` instead accepts `prefixZk` with `prefix_degree`.
The proof of `registered_concrete` supplies the other concrete hypotheses.
This gives the same ideal-tape bound on unexplained acceptance for the
decoded model. A new flag would require a decoding and evaluation
correspondence. The model does not use the prover rank check.

### Freeing helper randomness with existing instructions

The balanced trial (`aspis-stark-gadgets-payment-tests/examples/free_cells/balance.rs`, source repository, not included here)
inserts one SELSUM on the union of all endpoint rows, using the two
existing SELPROD blocks. It supplies that register as a to both LOGUP
and the S9 subtraction. The prover can fill inactive positions independently
except the last, set to the negative sum of the others. The four sums then
vanish on an honest trace. No change to the boundary or sum instruction is
needed. The helper inputs now form a sum-zero subspace. Appending the
all-ones row to the observation matrix tests rank 82 on the full inactive
set, equivalent to rank 81 on that subspace since the sum map is onto.

Both trial descriptions passed the existing Rust AIR registration checks.
The honest balanced traces passed `check_rows`. Increasing the balancing
cell by one in either helper preserved every row equation and failed the
global sum. These are trace checks. The separate [rank samples](free-cells-balanced.csv)
use the trial AIR hashes and the same in-memory U,V expansion as above.

| Circuit | Active rows | Inactive cells by channel | Independent draws per H | H rank passes | Joint passes | Description increase | Estimated interpreter increase |
|---|---:|---|---:|---:|---:|---:|---:|
| Claim | 2 | 254, 256, 256, 256 | 1,021 | 2,000 | 2,000 | 17 bytes | 984 CU |
| Payment | 31 | 245, 251, 252, 245 | 992 | 2,000 | 0 | 76 bytes | 6,064 CU |

The [instruction profile](../solmath-stark-air/CU.md) and
[cu::selsum](../solmath-stark-air/src/cu.rs) charge 330 + 450g + 68l CU
for g groups with l high and low list items in total. Claim uses (1,3)
and payment (7,38). Both estimates match the validator's change in
interpreter ceiling. Add the change in floor(description bytes / 4)
for the full verifier estimate, 4 or 5 CU for claim and 19 CU for payment.
The activity adds at most one degree per coordinate to the LogUp lanes
and the inactive helper term. The registered maximum stays 27 for both.

The [ceiling model](../solmath-stark-air/src/ceiling.rs) with expanded C2
counts, unchanged description length and 2,000 + 600h CU for weights
gives estimated ceilings of 1,427,411 CU for payment, 1,086,701 for
allowlist and 1,154,205 for claim before SELSUM. There is no 500 CU
prefix gate charge. The numeric `ok128` check passed with the extended
counts on all seven shapes. Payment already exceeds the program limit by
37,411 CU before SELSUM. Claim with balanced helpers fits the rank test
at its existing prefix size. The next useful payment experiment needs a
different state layout and a lower verifier cost before adding a wire mode.

## Reproduction

The release example (`aspis-stark-gadgets-payment-tests/examples/free_cells/main.rs`, source repository, not included here)
uses the unmasked description hash and public inputs. It adjusts the C2
count and D index in memory for U,V. Seeds 0 through 1,999 give C1 inputs
SHA-256("free cells" || u64le(seed)). The other transcript payloads are
fixed zero buffers of the protocol lengths. `semantic::seed`,
`SemanticWriter::row`, `sample_ood` and `Transcript` draw the actual field
challenges, batch multipliers and distinct query indices. This measures
the guard on seeded transcripts. The distribution of complete proofs
with fresh commitments and witness-dependent messages is a separate
question. With CHECK_PROOFS the example also proves each unmasked fixture
once, verifies it and compares the replay with `verify_recording` through
the query draw.

Run on the Linux build host from the repository root with Rust 1.94.1.
The example emits CSV on stdout and fixture identifiers and counts on
stderr.

```sh
scope() {
  systemd-run --user --scope -p MemoryHigh=6G -p MemoryMax=8G -p MemorySwapMax=0 \
    /usr/bin/time -f 'exit=%x wall=%e rss=%M swap=%W' "$@"
}
scope cargo build --release -j2 --locked \
  -p aspis-stark-gadgets-payment-tests --example free_cells
exe=target/release/examples/free_cells
scope taskset -c 0,1 "$exe" 2000 > ranks.csv
cmp ranks.csv crates/solmath-stark/free-cells.csv
scope env BALANCED=1 taskset -c 0,1 "$exe" 2000 > balanced.csv
cmp balanced.csv crates/solmath-stark/free-cells-balanced.csv
sha256sum "$exe" ranks.csv balanced.csv
scope env CHECK_PROOFS=1 taskset -c 0,1 "$exe" 1
```

The integrated source was `988139c66411`. The first experiment at
`ed729300222` used a release build that took 11.11 s with 253,432 KiB peak RSS after the dependency build. The sweep
took 42.13 s with 7,740 KiB peak RSS. The separate seven-proof transcript
check ran before adding the rank loop and helper edits, taking 49.53 s
with 908,480 KiB peak RSS. All three exited 0 and recorded zero swaps.
After adding the helper edits and failed-seed output I compared the CSV
with the first sweep (49.04 s, 8,136 KiB, exit 0, zero swaps). They agree
byte for byte.

After extending elimination to the sum-zero subspace the release build
took 1.72 s and 187,176 KiB peak RSS. The balanced experiment took
39.71 s and 8,036 KiB. The original seven layouts on that binary took
38.80 s and 8,064 KiB and reproduced the original CSV exactly. All exited
0 with zero swaps.

| Artefact | SHA-256 |
|---|---|
| Initial example at `ed729300222` | `c74f222eb4deed4c718aeda4afad7d551573218bb84af39d8594e62573a01836` |
| Column results | `3ad6e36cc633913b4ebbac4fa7cf8f1f4f66a57f4f4dacaa81e4c57f80b08a2a` |
| Extended example on build host | `117c72fa636ffb2677885915e522fd0948c52780f60017f1da05d23c21d840b6` |
| Balanced column results | `debf0c488908db303c98b53824e3a79397fd1164a5e0290588a41d32a168502e` |
| Claim with SELSUM | `63f62301f780cdee51cc32ecd3ed3bbbf9db0f7200ded3464ef8e75f10587b31` |
| Payment with SELSUM | `20bab25a0f476ec6834634030312076c87ed9240a36eade62786a25d5e2e17f1` |

The [Lean statement](../../proofs/v2/starkgen/StarkGen/Zk/FreeCells.lean)
specifies the fixed-tape maps, the restriction to balanced helper noise and
the decoded soundness obligation. The experiment leaves the existing wire
modes, verifier and program unchanged.
