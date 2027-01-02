# Public histories with a persistent private cache

The Lean sources use the namespace
`StarkGen.Zk.Prefix.Seeded`. The comparison is statistical distance
against every randomized binary test of the final caller state. The
caller can retain its public history. The test does not receive the
prover's private cache.

## Campaign

[Future.cached_history](SeededPersistentBound.lean) compares the public
projection of `Shared.transition` iterated Q times to
`Future.simulator` on one initially sampled function. It takes the
strict `Replay.Checks` for every history and block tape.
`Future.charged_history` uses a family of exceptional events in place
of pointwise separation. [Variable.public_campaign](SeededResult.lean)
applies the latter to the variable-size instruction model, uses
`Shared.persistent_campaign` to obtain the cache projection, and
constructs a finite domain covering the prior, private expansion,
all program inputs, every adaptive observer read and any specified
finite set of additional byte strings. The same domain works for
every horizon. There is no independence assumption between domains
or between the caller's consecutive queries.

Write B = 2^256, f = (2^31 − 1)^5, a for the initial number of prior
slots, q for the observer's reads per attempt, k for the number of row
variables, and C = (cols − 3)|FreeIndex| + 3·2^k. The variable layout
has L = 2^(k + logBlowup − 2) leaves per tree. In the notation of
[Phases](SeededPhases.lean), r = mid d and t = last d. Thus

    r = 2(nCh + k − 4) + oodPoints·oodMaxAttempts + 2 + 2(cols − 1) + 1 + 5
    t = 4 + queryBlocks + 4 + 2(k − 4)
    n = 9L + 9 + r + t
    m = 256C + 9L + 13 + 2r + 2t.

Here n counts labels, m counts reserved program slots, and Q counts
attempts including failures. Let J = n for the strict theorem and
J = m for the instruction comparison. With
α = 2535301206359416914826800145153/B, the bound is

    Q [ ((4+m)^2 + 4(1+a+m+q))/B
        + (J^2 + m(a+q))/B
        + C ((B mod f)/B)^256
        + 2(2 links + 1) α ]
    + Q(Q−1)/2 · (4+m)(4+2m+2q)/B.

`Future.total_bill` and `Future.total_bound` give the closed form.
The pole term uses the general two-repetition estimate even for an
empty table plan. The single-attempt expansion includes 4m/B. A
linear extrapolation of that attempt omits the last line.

[Future.hybrid](SeededHybrid.lean) replaces attempts from last to
first. At attempt i, numbered from zero, the real prefix can have
a + i(4+2m+q) occupied positions by [growth](SeededCapacity.lean).
The simulated suffix retains public answer overlays. Once its coins
are fixed it can read the inherited oracle q(Q−1−i) more times.
[choices](SeededFuture.lean) samples a finish value for each possible
state with the correct marginal. [budget](SeededStrategy.lean)
constructs the continuation and [fixed_step](SeededReplace.lean)
charges its reads before erasure. Each prior or future slot has
coefficient (4+m)/B. Summing the two arithmetic progressions gives
the last line. [replace_fields](SeededPublic.lean) then replaces
the independent cell draws and honest messages with their public law.

## Byte requests

For the six zero bytes as opening domain and variant zero,
`Clock.Framing.overlap` proves byte equality between opening
initialisation on 160·256^26 and row-zero absorption on zero with tag
zero and empty payload. The words differ. The Rust field length and
variant rules are in `solmath-stark-air/src/validate.rs`,
`format.rs` and `interface.rs`. [conflict](SeededFraming.lean) places
both words on an injective label vector for the earlier ten-variable
dispatcher. If both calls are enabled there, the universal separation
clause of `Replay.Checks` is false. This concerns the quantifier over
label vectors. It gives neither a frequency for reachable executions
nor a witness distinguisher.

[Format.marked](SeededTemplate.lean) recovers the marked operand
from its own framing. On a fixed block tape, if a first operand is
absent from the other request, guessing that word costs at most 1/B.
Shared-state derivations with unequal suffixes cannot coincide.
[Format.localLaw](SeededRecords.lean) uses m² ordered pairs.
[Variable.owns and repeated](SeededOperands.lean) show that salts,
children and the first root have unique first-operand positions.
Opposite orderings of two operands cannot occur. Only a common
transcript state requires a suffix check.

## Model hypotheses and observation

The instruction theorem fixes a description satisfying `Registered`
(validOk, scopeOk and the model ok128 check), `Scope` (s8 through
s11), and masked = true. It takes a field K, index type I, geometry
D, input and bit functions, ξ, and a header with magic, variant,
seed and opening domains, public bytes and AIR digest. Those bytes
are supplied separately from the algebraic description. Each finite
caller history selects an IOP-valid witness for the same relation
and a caller with finite state, a start function of the published
result, adaptive asks and updates and a randomized finish. The
initial cache pins the given function on the prior slots. Other
answers are uniform independent words. Each attempt uses an
independent uniform seed. Public data and the caller are fixed
across the real and simulated experiments.

[Agreement](SeededAgreement.lean) has two premises per history and
block tape. `Fanout` requires active distinct slots sharing a first
state to have equal prefixes, no second operands and distinct suffixes.
`visible` requires the selected template at each slot computed from
the final public messages to equal that computed from the strict
prefix whenever `output` returns messages. It includes agreement of
enabling decisions, queried leaves and payloads. Neither premise
quantifies over label assignments. `answer_shown` derives visibility
of the answer from the cutoff, [response](SeededRespond.lean) recovers
its value, and `recovered` reconstructs the input and output pair.
On rejection the list is empty and every label is hidden.

[run](SeededExecute.lean) checks that operands precede the instruction.
[guarded](SeededProduce.lean) relates the pre-guard batch to the
guarded messages using the inverse U,V basis change. The rank test
uses spans of the free columns and spare columns.
[self_checks](SeededChecks.lean) proves both satisfaction equalities
for valid witnesses when helper construction is safe.
[rendered](SeededObserver.lean) preserves the proof bytes under
redaction. [release and overflow](SeededPublication.lean) relate the
slot limits, geometry and success to serialization. The model reports
Guard for sampler or rank rejection, Slot on overflow, and Guard on
invalid inverse hints after the slots fit.

[Variable.fresh_campaign](SeededWrapper.lean) fixes one witness,
uses the same hypotheses and compares an arbitrary finite projection
of the result with q = 0 and Q = 8. Guard alone continues. A
duplicate returns Config. Exhaustion is represented by none. The
additional charge is 28/B by [retry_loss](SeededRetry.lean).
[Fresh.loop](SeededFresh.lean) also defines the fallible seed-source
branch. The statistical theorem uses successful independent draws.

The source references are `aspis-stark-main` at
`a820e9524732505d35fc0cbb616f0680101ef48a` and the separate
`aspis-stark-retry` helper in `solmath-stark-prover/src/air.rs` at
`051247f81d9ad2af45c1200eb1f5ed9aafe792da`.
Applying the model comparison to Rust requires a refinement from
successful validation and allocation, consistent description and
public bytes and a pinned description hash, through the field,
helper, guard and hash computations to the same public output law.
In particular the padding of inactive requests, the operand-order
test and the treatment of early self-check errors on poles require
an execution argument. Local timings and internal attempt counters
are outside the published observation.

## Focused evidence

Source revision `b4e3d9bee94820a364d6636a660ca2e3b494bf5f` extends
`04bc16ee997753f9b7baeac3fa3214cff7c94f2e`. The
[run receipts](../../receipts/persistent-runs.tsv) record each source
SHA-256, exit, seconds, peak RSS, swaps and available memory. The last
row per target matches the source. All 227 final invocations exited
zero, totaling 487.00 seconds with peak RSS 6,001,104 KiB and zero
swaps. The 34 changed targets used 98.27 seconds and peaked at
4,010,092 KiB. The [printed dependencies](../../receipts/persistent-axioms.tsv)
contain only propext, Classical.choice and Quot.sound.

Lean 4.36.0-rc2 used Aeneas 0d21a9ec and Mathlib 9d581dff.
181 ArkLib and CompPoly dependencies matched their recursive import
keys. Each file ran separately under MemoryHigh 6G, MemoryMax 8G
and MemorySwapMax 0 with at least 10 GiB available, using
`timeout 900 lake env lean -j1 -M7000 -DElab.async=false`.
The receipts include 44 development exits with code 1. In particular,
normalizing physical positions together exceeded the elaboration
budget. `Framing.physical` and `loc` separate the position calculation
from the two projections. No invocation timed out.
