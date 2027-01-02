# Privacy of masked proof requests

[Requests.model](SeededModel.lean) is in
`StarkGen.Zk.Prefix.Seeded.SourceModel.Variable`. Fix a
[Context](SeededProduce.lean) with a registered, scoped, masked description,
its public data, geometry and byte binding. This covers prefix, interval
and run layouts, with or without a table. Fix a prior oracle history of
length a and a finite randomized [Caller](SeededObserver.lean). The caller
can store the public history and issue q adaptive hash queries per published
result. Pad shorter query lists with ignored reads. The initial state can
include prior answers represented in the initial history.

For every finite set of extra keys, there is **one** finite oracle domain
A containing those keys and all prior, expansion, instruction and caller
keys. [common](SeededRequests.lean) takes the union over possible witness
policies before a policy is chosen. For every assignment of a valid witness
to each caller state, every early pole test, every Q and initial state i,
both real experiments below are close to the same `Requests.simulate`.
Here `Close` bounds the absolute difference of acceptance probabilities
for every randomized binary test of the final state. Retaining the whole
bounded public transcript in that state gives the corresponding view bound.

* `independentLaw` makes Q requests. Each has up to eight independent
  uniform 32-byte seeds. Guard alone continues. On the eighth Guard the
  caller observes Guard. A success publishes proof bytes.
* `checkedLaw` also checks the new seed against earlier draws in the same
  request and publishes Config on a repeat. [duplicates](SeededBlocksOfEight.lean)
  charges the 28 possible equalities per request, including unused pairs.

The real oracle is a single uniformly completed table consistent with
the prior. In [trial](SeededTrial.lean) the first word is the seed.
The other uniform words initialize reserved tape positions. The batch
overwrites requested positions with oracle answers. [dispatch](SeededRequests.lean)
keeps the caller state fixed on a retry, suppresses padded steps after
publication and resets the slot and stop bit after slot seven. Its ignored
queries use the empty byte string. Extra reads on a fixed function do not
change later answers. Local attempt counts, execution times, private reads
and seed-source failures are outside the experiment.

[fanout](SeededFanout.lean) recovers an active consumer's position from
its state label and suffix. [visible](SeededAgreementProof.lean) compares
the strictly earlier draws with the public renderer, including stopping
conditions and the bytes at every selected leaf. Together they give
`agreement` on all block tapes. [fixed_request](SeededFixedRequest.lean)
instantiates the original `Variable.fresh_campaign` for its Slot-reporting
interface. The fix-branch interface uses `Requests.model` instead.

For the latter interface, [onTape](SeededEarlyObserver.lean) allows a
hidden Guard on any subset of unsafe frames. An absent frame already
rejects. On a present frame the test is intersected with failure of
`safeAt`. [early_fields](SeededExceptional.lean) uses the ordinary
simulation equality on good frames and pays the unconditional two-copy
pole term once. A slot overflow also becomes Guard via `restart`.
The [simulator](SeededPublic.lean) samples public draws and ideal messages,
programs the replayable entries and carries the updated oracle and caller
state forward. It receives neither the chosen witness nor the pole test.
The [translation contracts](REFINEMENT.md) give the connection to Rust.

## Closed form

Let B = 2^256, f = (2^31 − 1)^5, α = ceil(B/f)/B, k = log rows,
b = log blowup, c = columns, l = copy links and F₀ = number of
[free rows](ActiveRows.lean) after successor reservation. Write o for
OOD points, u for attempts per point and g for query blocks.
The program uses the following counts.

    N = 8Q
    C = (c − 3) F₀ + 3 · 2^k
    L = 2^(k + b − 2)
    r = 2(nCh + k − 4) + ou + 2 + 2(c − 1) + 1 + 5
    t = 4 + g + 4 + 2(k − 4)
    m = 256C + 9L + 13 + 2(r + t)

Expanding [Future.bound](SeededPersistentBound.lean) with J = m gives

    ε = N · [ ((4+m)^2 + 4(1+a+m+q) + m² + m(a+q)) / B
              + C ((B mod f)/B)^256 + 2(2l+1) α ]
        + N(N−1)/2 · (4+m)(4+2m+2q) / B.

The independent bound is ε. The checked bound is ε + 28Q/B.
Either can be capped at one. The quadratic term counts interactions
across attempts on the shared oracle.

## Default circuits

These are the masked interval defaults in the fix revision identified in
[REFINEMENT.md](REFINEMENT.md), using the default and corrected-size
tables in the source repository's `INTEGRATION-NOTES.md` (not included here). All four use
k = 10, b = 14, 19 queries, degree 28, nCh = 17, o = 2, u = 16,
g = 8 and F₀ = 1024 − 922 − 1 = 101. The claim template has one
tuple link. The three slot capacities are 336, 336 and 300 nodes.

| Circuit | c | l | C | m | Proof bytes |
|---|---:|---:|---:|---:|---:|
| allowlist, depth 20 | 30 | 0 | 5,799 | 39,233,637 | 61,548 |
| claim, depth 20 | 32 | 1 | 6,001 | 39,285,357 | 64,788 |
| preimage, length 10 | 30 | 0 | 5,799 | 39,233,637 | 61,548 |
| range_check, 30 bits | 39 | 0 | 6,708 | 39,466,377 | 65,184 |

Take a = 1 for the pinned description hash. The columns give (Q, q).
The calculation charges q at **each of the 8Q slots**, so it also
covers a total budget q across all published results. Additional prior
reads belong in a. Both bounds round up to the same displayed endpoints.

| Circuit | (2²⁰, 2⁶⁴) | (2²⁰, 2⁸⁰) | (2⁴⁰, 2⁶⁴) | (2⁴⁰, 2⁸⁰) |
|---|---:|---:|---:|---:|
| allowlist | 4.4019167e-37 | 2.8824328e-32 | 4.8359197e-25 | 3.1692683e-20 |
| claim | 4.4150616e-37 | 2.8862327e-32 | 4.8422947e-25 | 3.1734462e-20 |
| preimage | 4.4019167e-37 | 2.8824328e-32 | 4.8359197e-25 | 3.1692683e-20 |
| range_check | 4.4280078e-37 | 2.8995318e-32 | 4.8646071e-25 | 3.1880689e-20 |

Run `python3 campaign_bounds.py` with Python 3.11 or later. The script
checks the proof lengths and compares both exact rational bounds with
each rounding interval. The logarithms are approximate.

## Statement comparison

The original [public_campaign](SeededResult.lean) takes
`∀ j b, Agreement c (w j) b` and validity at every j. It chooses
a domain after w and compares the public projection of the private
cache transition for an arbitrary number of attempts. Substitution
of `fun j => agreement c (w j)` removes exactly the first premise.
For a fixed projection the corresponding substitution is
`agreement c w` in [fresh_campaign](SeededWrapper.lean).
The two fields of that premise are proved for arbitrary inputs,
including tapes where the output is absent. The visibility implication
is used only for a present output.

The request theorem instead quantifies over w after choosing A, uses
a completed persistent function, and tests the caller together with
the finite slot and stop state. It permits a history-dependent witness
for the **same** public instance. A fixed valid witness gives a constant
policy. A constant false early test and a caller with one state that
ignores every answer are admissible. The additional early test affects
only the real law. All rejection events enter the comparison before
averaging, without conditioning on success or on a retry count.

## Verification

The source revision is `cb5e10e940935360145fda4e497d1a680ddbe881`,
based on `3a93a90ec2e53414a5f6c26f7253130f1801c04d`. The additions
are Lean modules, a numerical evaluation and documentation with
receipts. Existing proof files and Rust sources are unchanged.
The reference implementation and the future translation boundary
are specified in [REFINEMENT.md](REFINEMENT.md).

[Run receipts](../../receipts/requests-runs.tsv) give the target,
exit, wall seconds, peak RSS in KiB, swaps, available KiB at launch
and source SHA-256 for every invocation. The final row for each of
250 targets matches this revision, using `lean436/Priv/P10/Secret.lean`
for the import `P10.Secret`. Those rows all exited zero, totaling
665.52 seconds with peak RSS 6,000,836 KiB. The last 24 rows are the
single closure of changed files rooted at
`StarkGen.Bytecode.SeededModel` and
`StarkGen.Bytecode.SeededFixedRequest`. They total 193.92 seconds
with peak RSS 4,207,716 KiB and zero swaps.
[Printed dependencies](../../receipts/requests-axioms.tsv) include
`fanout`, `visible`, `agreement`, `fixed_request` and `Requests.model`.
All five use only propext, Classical.choice and Quot.sound.

Lean 4.36.0-rc2 used Mathlib 9d581dff and Aeneas 0d21a9ec.
181 ArkLib and CompPoly modules were reused after recursive import
key checks. Each compile used a separate user scope with MemoryHigh
6G, MemoryMax 8G and MemorySwapMax 0, an available-memory floor of
10 GiB, and `timeout 900 lake env lean -j1 -M7000 -DElab.async=false`.
No invocation reached the timeout. During development, failing
Routing and Tapes checks briefly overlapped a failing Earlier check.
A workspace lock serialized subsequent checks including the closure.

There were 38 development exits with code 1, including three missing
import paths fixed in the build workspace. Four development invocations
exited 143. Two Parts checks were stopped as RSS rose to 6,743,632
and 6,611,424 KiB. The replacement separates assembly, symbolic
wire rounds and semantic payloads. Two Stages checks were stopped
while isolating a recursive tactic application and costly concrete
message comparisons. The replacement proves `generic_stage` over
symbolic messages and uses the qualified `Parts.claims_eq`.
The remaining style diagnostics concern redundant tactics in
SeededEarlier and SeededMiddle.
