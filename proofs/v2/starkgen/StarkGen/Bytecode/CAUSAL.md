# Seeded PREFIX with one byte-addressed oracle

Lean names below are relative to `StarkGen.Zk.Prefix.Seeded`.
The Rust reference is `45c08fddea250d84bf3872b47f6a1e4ced7e9159`.
[SEEDED.md](SEEDED.md) records the two registered inputs and the
[folded tree experiment](folded_order.rs). The experiment varies a
public challenge and measures which hash requests change. The two
inputs demonstrate possible overlap in address lengths. Neither test
compares public observations for different witnesses.

## Before and after

Let H be a finite caller history, i its current value and Q the number
of attempts. Let A bound prior reads and T count the adaptive reads
after the prover, including verification. Use L leaves per tree and b
base columns. For the ten-variable half layout set

    B = 2^256
    f = (2^31 − 1)^5
    r = B mod f = 381116250383543610507298442165971595567872
    C = 511b + 3072
    n = 9L + 512
    m = 256C + n + 512
    s = 4 + m
    E₀ = (s² + 4(1 + A + T))/B + (n² + m(A + T))/B + C(r/B)^256
    E₁ = (s² + 4(1 + A + m + T))/B + (n² + m(A + T))/B + C(r/B)^256

Both statements compare probabilities of every Boolean test on the
final history. Write Sim i for `Source.simulateStep` with the same
public reader and postprocessing as the indicated theorem. Suppressing
common parameters, their conclusions are

    Arrays.draw_campaign   Close (campaign Arrays.drawStep Q start)
                                 (campaign Sim Q start) (Q E₀)
    Clock.draw_campaign    Close (campaign Clock.drawStep Q start)
                                 (campaign Sim Q start) (Q E₁)

[SeededRun.lean](SeededRun.lean#L57) uses `Calls`, `Slots.rearrange`
and `finalOracle`. [SeededCausal.lean](SeededCausal.lean#L143) uses
`Clock.Code`, `Clock.split` and `Shared.total`. Both take whole-circuit
wiring at every history and block tape, and pointwise equality of the
programmed observation with the postprocessed outcome at every stream
and pair of source arrays. Both use a supplied history `h i` at each
step. The comparison includes rejected attempts.

[SeededClock.lean](SeededClock.lean) proves the physical permutation.
Counters and salts keep their positions. Reading from the next slot gives

| Segment | Width | Contents |
|---|---:|---|
| C1 | 2L | L leaves, L−1 parents, one spare for positive L |
| Semantic seed and rows 0–3 | 13 | seed and four absorb, draw, advance triples |
| C2 | 2L | same tree allocation |
| Through row 32 | 750 | 375 pairs of state and public positions |
| Folded commitment | 2L | same tree allocation |
| From row 33 | 261 | 128 pairs and five spare positions |

`Clock.copy` locates the four pre-C2 draws. `Clock.folded` puts both
components of row 32 and the advance before every folded slot.
`Clock.run` supplies only prior answers to an instruction. In
[SeededDispatch.lean](SeededDispatch.lean), `scalar32` and `folded_leaf`
identify the two words at offsets 745 and 747 in the middle segment as
arguments to the fold callback. These correspond to prover
`prove.rs:384–396` and verifier `transcript.rs:67–84`.

The dispatcher reserves four pre-C2 draws, seventeen semantic challenges
in total, ten rounds, the claims row, four OOD draws with sixteen tries
each, at most 129 columns, eight query blocks and six certificate rounds.
The last query block determines which advance feeds row 35, including
the extra block possible at an eight-draw boundary
(`transcript.rs:126–163`). `SourceRows` supplies public domains, AIR hash,
public bytes, variant, column count and prefix functions for enablement,
payloads, counters, last block, fibres and folding. It is an interface
to the source arithmetic and control flow.

## Cache and cost

`Clock.registered` gives both raw keys. At verifier `transcript.rs:19–22`
the key has 25 + 1 + 32 = 58 bytes for the extended domain. At
`transcript.rs:171–173` the advance has 32 + 1 + 3 = 36 bytes for three
successful counters. `Shared.prior`, `batch_reads`, `resume_reads` and
`direct_joint` in [SeededPersistent.lean](SeededPersistent.lean) give
one answer for each byte string including prior hits and repeated
reads. The same function answers the suffix. These equalities hold for
any causal program, with no length or disjointness condition.

[SeededOverlap.lean](SeededOverlap.lean#L108) extends the secret-batch
comparison trace by all m possible program requests. Each of the four
seed positions can be guessed at each additional site. This charges
4m/B per attempt. The remaining charges cover label collisions, prior
and suffix guesses, and 256 consecutive sampler misses per cell. The
private batch prefetches unused counters and salts. `Clock.session_stop`
selects the response using the first exhausted cell. Prefetch is private.

## Conditions of the comparisons

[Clock.compare](SeededWhole.lean#L74) takes a registered, scoped,
masked description with exponent ten, intervals [(0,512)], successor
reservation, b + 3 columns, no tables, b ≤ 253 and L ≤ 2^32. It takes
public inputs, bit function, ξ, a field K and geometry D, and a valid
witness for the configured relation at every history. It takes a start
history, the prior and background oracle at each history, causal code,
a stopping view, a renderer and a frame reader. The observer state S
can be arbitrary. For a common simulator use the same public inputs,
history policy, reader and renderer across witnesses.

[Clock.each](SeededObservation.lean#L71) proves the pointwise law for
`successView`. The renderer receives the stream and either rejection
or the algebraic messages. The programmed session supplies the labels
and handles prior overlap. Postprocessing discards the separate ideal
forest. [Clock.whole](SeededWhole.lean#L60) constructs `Lazy.Wiring`
using [Replay.wiring](SeededReplay.lean). For each history and block
tape b₀ let t(x) be the inverse split of (b₀,x). The exact local data
in [Replay.Checks](SeededWhole.lean#L19) are

1. Choose a label index pin(i) for each slot i.
2. If i issues the same key on t(x) and t(y), the two pinned words agree.
3. For injective x, if i and j issue the same key on t(x), then i = j.
4. For every x and i, replay from visible labels returns nothing when
   pin(i) is hidden. Otherwise it returns the requested key paired with
   t(x)[i], or nothing for an unused slot.

The third condition concerns two program slots. Secret-batch overlap
and suffix rereads are already included in the cache comparison.

[Clock.table_bound](SeededBound.lean#L26) specialises to one attempt
with `Clock.dispatch`, a single valid witness, a prior history and the
same local checks. Take a finite set R covering every possible batch
and program key. Sample a uniform table on R, preserving prior answers.
The direct experiment and the simulator averaged over that background
are E₁-close. The formal function returns zero outside R on a prior
miss. Include all suffix requests in R to model a random oracle there.

## Free rows and tables

[Layouts.campaign_bound](SeededGeneral.lean#L94) permits any enumeration
of base and extension arrays, finite nonempty public remainder, causal
program, split equivalence and unique private schedule. It takes the
registered, scoped, masked description, geometry, public inputs, valid
witness family, finite histories, prior, observer, stop, reader and
local checks above. It uses `checkedPlan` and four copy draws.
`Layouts.arrays`, `overwrite`, `distribution_law` and `frame` use
`FreeIndex` directly, including prefixes, intervals and runs.

[Layouts.table_bound](SeededOrdered.lean#L76) fixes the clock, ordered
writes and split with a 508-word remainder for one uniform-table attempt.
It takes any fitting causal code, the coverage and local checks above,
at most 256 columns, exponent at least four, at most 2^32 rows and
L ≤ 2^32. [SeededAddresses.lean](SeededAddresses.lean) orders base rows,
D, ordinary helpers, U and V, retaining the actual column byte of D.
`Layouts.counter_word` proves the direct cell answer at each counter.

For the ordered version use n, m and s above with the new C. The
general campaign uses its supplied label and program sizes n and m,
and s = 4 + m. In both cases substitute

    C = (cfg.cols − 3) card(FreeIndex d) + 3 · 2^cfg.n
    E₂ = E₁ + 2(2 cfg.links + 1) · 2535301206359416914826800145153/B

The campaign costs Q E₂. The table attempt costs E₂. The final term
bounds failures of `noPoles` in the table plan via `safeAt` and
`one_ideal`. The specialised empty plan proves all frames good.

## Persistent history

[Shared.persistent_campaign](SeededAcross.lean#L29) proves exactly

    (uniform table).bind (fun t => campaign (real (complete prior t)) Q i)
      = (campaign transition Q (prior,i)).map Prod.snd

The prior is finite. The schedule is common to the campaign. Each
circuit issues requests only in slots free of private requests.
`clock_reserved` and `reserved_slots` prove this for the two clocks.
R covers every batch, circuit and suffix request at every state.
`Shared.domain` constructs such an R when H and S are finite.
`transition` stores the extended private cache after the observer's
walk. The caller receives only H. Each attempt uses a fresh independent
uniform seed. The model uses one masked attempt per seed, ends the
attempt on a failed self-check, and excludes local timings.

To apply the campaign comparison to this equality, a hybrid must bound
the influence of private entries on future reads. Conditioning only on
H loses the cache. Passing the cache to a public test would reveal
private answers. One possible next lemma extends the suffix through
the next attempt and counts its adaptive reads before erasing hidden
entries. A source refinement must also identify the Rust callbacks,
frame, failure branches, proof bytes and merged paths with a renderer
satisfying the four checks, including shared folded indices.

## Focused evidence

The Lean sources are at `fc6bfcd5489bd22c43289e211d8f60bf08b76534`
on base `af27e23cc7ae652322a73db1090cfad9e93e7480`. The
[invocations](../../receipts/causal-runs.tsv) record each source hash,
exit, wall seconds, peak RSS, swaps and available memory before launch.
The last row for each target matches that revision. All 192 final
targets exited zero, totalling 451.45 seconds with peak 6,000,916 KiB
and zero swaps. The 20 new targets account for 93.38 seconds.
[Printed dependencies](../../receipts/causal-axioms.tsv) contain only
propext, Classical.choice and Quot.sound.

Lean 4.36.0-rc2 used Aeneas 0d21a9ec and Mathlib 9d581dff, with
181 matching recursive import keys reused for ArkLib and CompPoly.
Each focused invocation used a separate scope with MemoryHigh 6G,
MemoryMax 8G, MemorySwapMax 0, at least 10 GiB available, and
`timeout 900 lake env lean -j1 -M7000 -DElab.async=false`.
The run log includes 30 development exits with code 1. Early partial
library paths shadowed dependencies. Building the local Sound imports
and resolving vendor imports by matching key fixed the lookup failures.
Expanding both slot expressions together exceeded elaboration limits.
`Clock.shape` separates the ranges, and `four` derives the first four
projections from one symbolic position lemma. No invocation timed out.
The frozen payment sources and Rust fixtures were unchanged.
