# What the prover masks

The AIR header selects the scheme. The protocol field `zk` selects proof
slots. A mask column alone gives no protection to a private trace.

| AIR | Seeded prover | Verifier |
|---|---|---|
| Version 1 or version 2 with flags 0 | Salts and the optional D column. Base and ordinary helper values stay unchanged. | Zero mask and boundary weights |
| Version 2 with flags 1 | Salts, random padding, U and V, D and the additive round mask | `AirWeights::Prefix` |
| Original payment fixture | Uses `Explicit` with payment randomness | `PaymentZk` |

## Claim for prefix masking

[Randomness and execution hypotheses](../solmath-stark/ZK-DESIGN.md#randomness-and-execution-hypotheses)
specify the ideal draws, the external tape and the seed requirements for
`prove_air`. The fixed-tape experiment compares satisfying witnesses for
one statement on the same passing tape. The verifier challenges in a
seeded proof depend on earlier messages.

**Proved in Lean.** `StarkGen.Zk.fixedTape` gives equality with a common
simulator for the joint algebraic model. It assumes surjective padding
and spare maps, a batch basis, nonzero round scales, the terminal identity
and compatibility of projection with batching. The equality includes
the full batch, so a common renderer may compute the folds, openings and
certificate together. `StarkGen.Zk.replayPass` gives equal pass
probabilities when both execution paths agree with deterministic replay
and the joint equality includes every replay input on passing tapes.

**Proved on paper.** [The design](../solmath-stark/ZK-DESIGN.md) identifies
the algebraic observations and round coefficients with the model and
derives the guard law for fresh challenge blocks. With a passing tape
for each layout, the guard failure bound for the two demos is below
0.02046 conditional on successful OOD and query sampling.

**Open.** The Rust correspondence and the joint law of the seeded
execution, including its visible errors and aborts, require the source
and shared-oracle arguments described in the design. In particular,
the verifier hashes commitment roots that lie outside the algebraic view.

## Using the prefix

Set `Desc.version = 2` and `Desc.masked = true`. Call `register` to check the
description, including the numeric soundness predicate. Use `air.weights()`
with the evaluator for the same validated bytes. The native prover also
accepts small test descriptions that fail the numeric predicate.
`prove_air` requires `AirRandomness::Seed` and checked proving in this mode.

For N rows, put the relation in rows 0 through N/2 − 1. Use full-length
base columns and leave the C1 input empty. A successor at the end can read
row N/2. Supply that value or disable the transition there. Keep copy
endpoints in the prefix. The evaluator multiplies constraints and helper
sums by the active selector. The prover replaces base and ordinary helper
cells strictly after N/2, even if supplied values there were nonzero.
The final two C2 columns U,V and the last column D are reserved. The
prover fills all three, and no bytecode instruction can load them.

The field sampler hashes the domain `ASPIS-STARK:PREFIX:2`, seed, column,
little-endian row and attempt byte. It rejects values outside the largest
multiple of the quintic field size below 2^256. Base cells take the first
coordinate. The last n(d+1) coefficients of D in permuted order specify n
degree-at-most-d univariates. Their sum masks the rounds. The spare D
coefficients cover other D observations. The prover includes U,V in the
column batch before both folds. The inactive functional is zero.
`SaltSeeds::from_seed` uses separate tree tags.

### One attempt per call

`Mask::guard` checks both ranks and the U,V determinant after the prover
draws the query positions. The prefix branch of `prove_air_config`
returns `ProveError::Guard` on failure, sampler rejection or transcript
error. No proof is returned. Stop on that error. The generic
`prove_retrying` repeats only `Rejected`, so even that helper makes
one attempt with a positive budget. The prefix branch leaves other
errors, including an unsatisfied relation, distinct.

`prefix_abort_is_terminal` forces a zero multiplier and checks one call
for each of two valid witnesses. The independent Python test
`tests/test_fixed_tape.py` counts full message vectors in the four-cell
example. Neither test samples the distribution of real aborts.

## Unflagged descriptions

`mask::from_seed` derives salts and the optional D column. The sumcheck
mask is zero. The ordinary and OOD claims, query values and sumcheck
messages can expose the witness. `tests/masking.rs` checks freshness and
reproducibility for this mode. Enabling prefix masking changes the relation
and AIR hash. It requires a new proof.

## Payment reference

In `f5w24_prover.rs`, `prove_f5w24_attempt` draws three salt families
and fresh field elements. `apply_hiding_noise_24` uses the per-column
`is_free_base_cell_24` table and sets row 1023 to cancel the inactive
sum. The two LogUp helpers and D also balance to zero on inactive rows.
This makes the batched boundary zero. Each helper has 809 inactive
positions including the dependent one. Inactive rows can still carry
base cells needed by the relation.

`PaymentZk` uses 280 sparse positions of D for ten degree-27 polynomials.
The initial sum is `512 * sum_i (p_i(0) + p_i(1))`. Of 744 spare positions
one absorbs the balance. `hiding_rank_f5` and `trace_guard_w24` test the
base observations and the joint D and helper observations after sampling
queries. A failed guard discards the attempt. The payment schedule allows
eight attempts and the proof omits the attempt index.

The payment argument depends on its cell sets, copy balance and rank
conditions. The generic payment example instead embeds the original 64
blocks in the larger prefix, expands the high selector and uses the new
column layout. Its production registration exceeds the transaction limit.
See [NOTES.md](../solmath-stark/NOTES.md) for the measurements and tests.
