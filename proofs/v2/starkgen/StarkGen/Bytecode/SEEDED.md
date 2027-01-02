# Seeded PREFIX attempts

The source pin is `archive/aspis-stark-main` at
`cb5639c359f148c29bd2e211c6133b1d6c009750`. Names below are relative
to `crates/solmath-stark-prover/src` and, where marked verifier,
`crates/solmath-stark/src`. The experiment uses a fresh uniform 32-byte
seed for each proof and one shared classical random oracle in place
of SHA-256. The observer can retain its history and make adaptive reads.
For each attempt the caller publishes a proof or the fact of an abort.
The caller keeps Timings local and unpublished.
After an abort the caller draws a new independent uniform seed.
The intended comparison includes aborts without conditioning on publication.

## Which entry point runs

At this pin the prover and verifier source trees are identical to
those at `9f251841626`. Registration also checks the distinct helper
columns in S9. The folded tree already has full depth in PrefixIdeal.

The three masked examples take the branch at `air.rs:542–553`. On a
rank failure `prefix.rs:77–85` returns false, `prove.rs:402–406` returns
Rejected and the caller receives Guard. The same conversion applies
to transcript errors and counter exhaustion. In `prove.rs:78–85` the
generic wrapper retries only Rejected. The regression
`prefix_tests.rs::prefix_abort_is_terminal` expects one call with a
budget of three.

In the control-flow model, `Control.terminal` proves that for every
oracle, master, domain, callback, prior log and positive budget, the
masked wrapper returns the mapped result of attempt zero with exactly
that attempt's reads appended. A success includes index zero.
`Control.retry` handles a raw rejection before the conversion. For
k > 0 the next seed is H(domain || master || [k]).
`Control.retained` proves that each iteration appends to the private
log and every answer agrees with the same oracle. The callback supplies
its actual request list. The private log is separate from the returned
error or proof.

The other branch at `air.rs:566–580` calls `mask.rs:35–55` and uses
ZeroMask when the configuration has a mask slot. It derives a separate
mask seed and hashes the row and wrapping u8 counter. For a fixed oracle
and row, `Control.wrap` proves that after 256 misses every finite fuel
limit yields no return. `Control.returns_iff` characterises every
return value by the scan of the first 256 requests.
`Control.branch_salt` identifies each indexed salt from the three
derived seeds with `saltAt`. The bounded PREFIX sampler reports
exhaustion as an error.

## From the source to the two oracle programs

1. `air.rs::prove_air_config` dispatches masked descriptions to
   `prefix.rs::prove`. This checks the description against the configured
   AIR, public inputs, shape and canonical entries. Take the AIR identifier
   as public and account for description hashing in the prior history.
   `hash.rs::Sha256::digest` hashes the concatenated slices. Use little
   endian for integers and for interpreting the digest as an integer.
2. `prefix.rs::padding` reserves active rows and the successor when
   requested. `prefix.rs::draw` hashes ASCII `ASPIS-STARK:PREFIX:2`,
   seed, column byte, row u32 and counter byte, in that order.
   `mask.rs::below_limit` tests the 256-bit integer against
   B − (B mod f), B = 2^256 and f = (2^31−1)^5. At the first success
   verifier `field.rs::ordinary_sample_f` gives the five low-first
   base-p digits modulo f. Exhausting counters 0 through 255 returns
   `Rejected`. `SeededCoins.limit`, `SeededDigits.decodeF`, `low`,
   `uniform_base` and `SeededSampler.counter_law`, `consume_law` give
   the threshold, coordinate marginal and first-success law. The list
   in `consume` accumulates in reverse order, including exhaustion flags.
3. In `prefix.rs::prove`, fill each base column in turn at increasing
   free rows using digit zero. Then fill D at every row. Take the last
   n(d+1) entries of `poly.rs::to_coeffs` for the mask. After the first
   four challenges the builder fills C2 in column order, using free rows
   for ordinary helpers and every row for U and V. On the three table-free
   layouts with b base columns, D is b+2, U is b and V is b+1.
   `SeededLayout.location_inj` indexes the 511 free rows 513 through
   1023 of each base column, then D, U and V. `SeededCampaign.free_count`
   and `half_cells` prove the counts from the interval and successor flag.
4. `prove.rs::SaltSeeds::from_seed` hashes ASCII
   `ASPIS-STARK:PROVER:LEAF-SALTS`, seed and one of 0x71, 0xf1, 0x72
   for C1, C2 and folded. `commit.rs::salt_at` hashes that digest
   and the leaf index u32. These keys have lengths 62 and 36 versus
   58 for cell requests. `SeededKeys.encode_inj` proves injectivity
   on packets. `SeededBatch.batch` implements the V2 secret batch,
   with one seed, three derived seeds and a unique schedule of requests.
   `SeededLayout.schedule` reserves every counter and all three sets of
   L salts, followed by fresh words for the next program. This prefetches
   even when Rust stops early. `SeededExpansion.expansion` proves
   `Source.expansion` by dropping the four seed words in the uniform game.
5. `prove.rs::prove_inner` uses `poly.rs::row_of`, `to_coeffs` and
   `commit.rs::ChannelLanes::new`, `commit_fibres` for C1 (base and D)
   and later C2. `leaf_hash` hashes 0x10, tag, payload and salt.
   `Tree::from_leaves` uses `parent_hash` on 0x52, 2, left and right.
   `commit_folded` has L/4 active leaves and 3L/4 individually salted
   160-byte zero leaves. Accordingly `PrefixIdeal.depth` is log₂ L for
   all trees. The old folded depth omitted the last two path levels.
6. `SeededTrace.key` gives the tree and transcript formats.
   `internal_key` separates these from all three secret formats.
   `SeededCache.joint_eq` proves exact agreement between resuming from
   the expanded cache and combining the two caches for the suffix,
   including prior hits. Thus `SeededTrace.shared_execution` proves
   `Source.execution` for `joint` given `formatted c`. This condition
   checks the set of allowed keys. It specifies neither the order of
   calls nor their multiplicity.

## Transcript and stopping points

The order below follows `prove.rs::prove_inner`. Rows refer to the
1,024-row layouts. `SeededTrace.phases` and `block_budget` bound the
listed row hashes plus the two transcript initialisations by 512 for up
to 30 columns. Salt rereads use the same addresses.

* Verifier `semantic.rs::seed` hashes the domain, 1, AIR hash, public
  byte length u32, public bytes and C1 root. `sumcheck.rs::record` frames
  tag, payload length u32 and payload. `SemanticWriter::row` absorbs
  state, 0, 160+row and the record. Hash the absorbed state with 1 for
  the block and with 2 for the next state. Rows 0–3 supply the two
  (λ,χ) pairs. `SeededCoins.challengeLaw` splits off either χ by a
  permutation of independent blocks, installs these pairs in every
  returned frame and applies `block_atoms` before selection.
* The C2 builder in `prefix.rs::prove` calls `air.rs::build_helpers`
  for tables. `RowMachine::run` and the helper solve use zero on a
  noninvertible slope. Row 4 binds C2, rows 5–15 have empty payloads,
  row 16 binds `Mask::mask_sum`. `sumcheck.rs::prove_rounds` can
  return `Unsatisfied { round }` at the boundary check before the guard,
  including on a pole. Rows 17–26 yield α. After `claims_at` and the
  mask evaluation, a failed terminal equality returns `FinalCheck`.
* Verifier `transcript.rs::sample_ood` absorbs the row 27 claims record
  once. For point j try suffixes [1,j,c] for c from 0 through 15,
  rejecting parameters in the prime field. Exhaustion or equal points
  rejects the attempt. Advance with 2 and the successful counters.
  `Transcript::new` hashes domain, variant and this state. `absorb`
  now uses state, 0, 160+row, length u32 and payload. Derivations use
  1 with any component indices, advances use 2.
* `sample_affine_g` at 30 absorbs point-major OOD values, fixes column
  zero to one and uses two blocks for each later column. `scalar_f`
  at 31 absorbs the boundary, `scalar_g` at 32 the first polynomial.
  After `commit_folded`, row 33 binds its root and the second polynomial.
  `queries` at 34 absorbs the final vector, takes eight masked u32s per
  block in order and keeps first occurrences, with eight blocks and 64
  draws available. `scalar_f` at 35 gives ρ.
* `prefix.rs::Mask::guard` tests the U,V determinant and both ranks
  from `ranks` and `rank`. Failure gives `Rejected`. On success
  `prove_inner` writes openings and salts, uses `distinct_sorted` and
  `commit.rs::Tree::multiproof` for the merged paths (folded indices
  u/4), checks slot lengths and writes `geometry_hints`. Certificate
  claims and six rounds use `scalar_f` at 49 and 50–55.
  `air.rs::prove_air_config` maps `Rejected` and `Transcript` to
  `Guard`, preserving other errors. This entry point makes one attempt.

## Exact distance for the shared-cache model

Use the original PREFIX A=512 layouts from `SPARSE-MASKING.md` at the
source pin, with the template identifiers at
`988139c6641163d5760df8182a08e343cdb97aac`. All have n=10, identity
coefficient order, current and successor openings, two OOD points and
no tables. L = 2^(n+log_blowup−2). The columns below exclude D,U,V.

| Layout and AIR hash prefix | b | d | log_blowup | queries | L |
|---|---:|---:|---:|---:|---:|
| Fibonacci d755afa7c345 | 2 | 12 | 13 | 21 | 2097152 |
| Chain e477b38be97a | 27 | 27 | 13 | 21 | 2097152 |
| Allowlist depth 20 b0c3023c7ec2 | 27 | 27 | 14 | 19 | 4194304 |

Let A and T be the maximum prior and suffix oracle reads per history.
The label budget n′ = 9L+512 covers 3L salts and 6L−3 tree hashes
plus transcript space. The slot budget m = 256C + n′ + 512 includes
space for the four pre-C2 blocks and 508 remaining public words.
The secret batch uses s = 4+m and protects four words.

| Layout | C | n′ | m | s | P = s²+4 | R = n′² |
|---|---:|---:|---:|---:|---:|---:|
| Fibonacci | 4094 | 18874880 | 19923456 | 19923460 | 396944258371604 | 356261095014400 |
| Chain | 16869 | 18874880 | 23193856 | 23193860 | 537955141699604 | 356261095014400 |
| Allowlist | 16869 | 37749248 | 42068224 | 42068228 | 1769735807059988 | 1425005724565504 |

`SeededHalf.half_one` bounds the difference for every Boolean test by

    (P + 4(A+T)) / 2^256
    + (R + m(A+T)) / 2^256
    + C (381116250383543610507298442165971595567872 / 2^256)^256.

The pole cost is zero by the empty plan. Reproducing a public rejection
costs zero. `half_campaign` multiplies this expression by Q at uniform
budgets. `SeededLoss.fibonacci`, `chain` and `allowlist` evaluate the
generic expression for zero links, which includes the additional
2 × 2535301206359416914826800145153 / 2^256 pole allowance.

### A session driven by the sampled columns

`SeededSession.Attempt` takes a causal hash program, a split of its
words into blocks and labels, an observer start function and a session
builder. The builder sees the public digest stream and two lists of
optional entries in write order. The first list contains low base digits
and the second contains full extension values. Counter positions are
private in this model. `program` constructs the V2 circuit.
`pointwise` supplies `programmedAt` by choosing the continuation to
be the programmed session itself, including its prior-overlap abort.
`programmed` then only requires `Lazy.Wiring`.

In the uniform game `SeededRows.segment`, `digits_joint` and `column_law`
reverse the accumulator and split the law into independent uniform
vectors of base digits and extension values. `SeededSession.filled_law`
applies this to the session. `SeededFilled.filled_one` and
`filled_campaign` give the same bounds with `formatted`, `Lazy.Wiring`
and `renders` as the three implementation premises for this circuit.
Here `renders` compares the programmed session on 511b uniform base
values and 3072 uniform extension values with the external law for
every x. It includes converting D into mask and spare coefficients.
The implementation equality must cover any observable effects of unused
counters.

## From the input arrays to the comparison

The complete statement of `Arrays.direct_one` is in
[SeededComparison.lean](SeededComparison.lean). The observer and prior
are arbitrary within the given query budgets. On the left, sample the
uniform tape and construct one total oracle from its cached answers
and the background function. Use the first word as master, hash the
salt seeds, counters and salts directly, execute the causal circuit
with that oracle and give the observer the same function.
`direct_execution` proves equality with `joint` for a formatted circuit,
including collisions and duplicate reads. The total oracle agrees with
every prior response by `prior_final`. A coupling of the actual source
schedule to this experiment must account for unused prefetched words.

* `Slots.rearrange` constructs the tape permutation. `Slots.salts` and
  `prefix_draw` identify the salt words and first accepted counters
  with direct hash requests. `below_iff` proves the four-limb test.
* `Merkle.wiring` and `Merkle.formats` cover one binary tree with fixed
  payloads and any disclosure closed under computing a leaf from a
  disclosed salt or a parent from disclosed children. The observer
  caches the computable hashes. Otherwise the salt or one hidden
  child is a protected input. A disclosed sibling can have hidden
  children. `Merkle.folded` supplies the zero leaves.
* `Arrays.overwrite` subtracts the old witness entry from each new
  free value before using the additive model. This is a bijection on
  the pads. `Arrays.restore` recovers the full D column after separating
  spare coefficients, constants and positive powers.
  `Arrays.arrays_law` converts uniform arrays in base, D, U, V order to
  the external message law on any frame, including rejection.
  `render_of_arrays` reduces the session comparison to a pointwise
  equality for each pair of arrays and public stream.

### Repeated proofs with a stopping cell sampler

[Arrays.draw_campaign](SeededRun.lean) specialises this result. For each
history, `untilMiss` processes cells in write order. It appends the
requests of each scan up to its first accepted counter and stops the
outer loop at the first exhausted cell. `session_stop` shows that
collecting the padded array with `checked` selects the same session,
including the designated Guard session on exhaustion. `draw_eq` proves
this replacement preserves the response distribution. The transcript
still runs on the padded slots. The read list here contains only cell
requests.

Fix a registered, scoped, masked description with n=10, intervals
[(0,512)], a reserved successor, no tables and b+3 columns for b ≤ 253
base columns. Fix a geometry over a field, public input, bits and ξ.
Take L ≤ 2^32, budgets A,T, finite history type H, any state type,
Q proofs and any starting history. At every history supply a valid
witness, A prior requests with background answers, causal typed calls,
initial state function, exhaustion session, success session builder
with T observer requests, frame reader and observer continuation.
Assume the following two statements for every history.

1. For every block tape the whole circuit has `Lazy.Wiring`.
2. For every public stream and every pair of successful arrays of
   511b base and 3072 extension elements, the programmed session law,
   including prior overlap, equals `Arrays.outcome` at the decoded
   frame followed by the same observer continuation.

Then for every Boolean test of the final history, the difference
between Q applications of `drawStep` and Q applications of
`Source.simulateStep` is at most Q times the displayed halfPrice.
Each step uses a fresh uniform tape with a 256-bit master word.
The oracle is the total function constructed by `finalOracle` within
that step. The theorem takes the next history from the session.
Identifying that transition with the persistent shared SHA-256 random
oracle experiment requires a history invariant and a common public
reader and continuation independent of the witness.

### Where the fixed slot order conflicts with the prover

In [SeededSplit.lean](SeededSplit.lean), `Slots.rearrange` assigns the
first 256C slots to cell words, the next 9L+512 to labels and the last
512 to the public stream. `Calls.causal` requires each hash input to
depend only on earlier words. Assigning the challenge blocks to the
public stream and the Merkle answers to labels therefore puts every
folded leaf hash before the first fold challenge.

Rust draws that challenge a₀ in row 32. In `prove.rs:382–396` it
evaluates each group of four coefficients as a cubic at a₀
(`opening.rs:105`), then commits to the folded vector. The prover
hashes the folded leaf bytes with a salt before absorbing the root
in row 33. The guard runs later at `prove.rs:402–406`.

[folded_order.rs](folded_order.rs) runs the registered masked Fibonacci
instance twice with fixed test inputs. The first run uses SHA-256.
The second uses a deterministic test oracle that changes the low bit
of the answer at exactly one address, the absorbed row-32 state followed
by [1,0] (`transcript.rs:67–84`). The two runs reached the same
absorbed state and each returned 60,576 bytes. For the first 513 folded
leaves the salts matched index by index and were pairwise distinct.
All 513 payloads changed, hence all 513 leaf requests changed. The test
holds the seed fixed to measure a data dependency across two oracle
functions. These runs are separate from the fresh-seed campaign.

[SeededOrder.lean](SeededOrder.lean) proves the counting implication
`StarkGen.Zk.Prefix.Seeded.Order.folded_order`. Take any address and
answer types, a causal request function on m = 256C + labels + 512
slots, two oracles equal away from one address and one common supply
for slots without requests. Let each tape satisfy the direct answer
equation of `reads` in `SeededOracle.lean` for its oracle. If the requests differ
at 513 distinct fixed slots, the first tape must request the exceptional
address before slot 256C + labels. Indeed, if the first possible change
of answer is at the start of the suffix, at most 511 later requests can
change. The row-32 address has 34 bytes, so the private requests of
lengths 36, 58 and 62 use the same answers in both runs.

The Lean implication and Rust measurements rule out the direct fixed
assignment described above. `Arrays.draw_campaign` quantifies over
arbitrary causal programs. Its statement does not require that assignment.
To use the comparison with Rust, interleave transcript states, public
blocks and tree labels in execution order, then project the completed
tape back to each group by a permutation. The `Lazy.Wiring` and
programmed observation premises still apply to the resulting program.

### Registered hash inputs outside Call

The two proof runs and the following registration checks use Rust
revision `45c08fddea2`. Both changes to the masked Fibonacci description
pass `register` independently.
In `SeededCache.lean`, `internal` excludes every input of length 36,
58 or 62. In `SeededTrace.lean`, `internal_key` proves every `Call` passes
that test.

| Change | Rust request | Bytes |
|---|---|---:|
| Append a byte to the 24-byte opening domain | `Transcript::new` hashes domain, variant and state | 25 + 1 + 32 = 58 |
| Set the OOD count to three | `sample_ood` advances after success with state, 2 and three counters | 32 + 1 + 3 = 36 |

Consequently no `Call` encodes either request. The first case already
has the original row layout, two OOD points and no tables. In the second
case the four trailing bytes also encode a little-endian salt index.
Equal lengths alone imply no equality of actual oracle addresses.
For a shared oracle, the extension needs to retain prior answers on
overlap and account for the probability of overlap with private inputs.

## A guard bound from selected columns

This calculation concerns independent digest blocks conditional on OOD
and query sampler success. It bounds the probability of guard failure on
that tape, even if some other step would have stopped execution. It does
not charge early errors to the guard. The derivation of the certificate
below is on paper with the small determinants evaluated in Rust.
`GuardMinors` and `GuardNumbers` check the implication from a certificate,
the root argument and the rational inequalities in Lean.

Let M have order p = 2147483647, F = M[X]/(X^5−X−6), and N=1024.
Write z = 1024−10(d+1). In the base matrix select the columns

    513,…,532      z,…,z+4      536,…,535+4q

and in the spare matrix select

    0,…,3          4,…,3+4q.

All selected base columns are free. The last range ends at most at
619, below z ≥ 744. All spare columns precede z. Use the output bases
of `prefix.rs::ranks` to identify these columns with the source of each
square restriction. Multiply the embedded base determinant, the spare
determinant and the U,V determinant. By `Minors.pass`, a nonzero product
implies the two surjections and the basis test.

**Node degrees.** Expand first in the five base mask rows. Only the
middle range contributes and its columns are the components of
1,α₀,…,α₀⁴. For a query variable t, each of its four rows is supported
on one congruence class of j modulo four. In that channel the entry is
the product of iterates of x ↦ 2x²−1 starting at t, one factor for each
set bit of ⌊j/4⌋. Its degree is ⌊j/4⌋ and its leading coefficient is
nonzero. In a Laplace expansion on those rows there is a unique choice
of highest total power, taking the largest remaining j in each channel.
Its coefficient is a nonzero scalar times the complementary determinant.
After i query eliminations the combined degree removed is precisely

    4 ((133+q−i) + (q−i)).

Thus `Minors.node_total` gives 4q(134+q), leaving only the dense
20 by 20 and 4 by 4 restrictions and the mask and U,V determinants.

**Nonzero residual.** Set αᵢ = 2+i+X for i starting at zero, OOD
parameters X and 1+X, and U,V multipliers to the two coordinate vectors.
[minors.rs](minors.rs) forms the transposes in current, successor,
first OOD, second OOD order, expanding each base entry into five
components. It uses the carry recurrence from the low bit for successor,
and the doubled x factors and parity y for OOD. Gaussian elimination
over solmath-fields 0.1.0 gives the following determinants up to the
permutation sign of the surrounding expansion.

| Restriction | Power basis components |
|---|---|
| Base | (899413813,0,0,0,0) |
| Mask | (1,0,0,0,0) |
| Spare | (771365615,501178327,1783684748,1627697850,240967669) |

`GuardMask.lean` proves the mask determinant independently. In the
power basis, the coefficients of (2+X)^i vanish above i and equal one
at i for i < 5. The base and spare evaluations above use Rust only.

**Field degrees.** For each OOD point with parameter t, multiply its
spare row by D = (1+t²)^(N/2) and its five base rows by Norm(D).
The sum of degrees of all doubled x factors and y is at most N/2.
After substitution this gives degree at most N in the five coordinates
of t for the cleared spare row. The four additional conjugates of D
each cost at most N since Frobenius acts linearly on field coordinates.
Projection therefore gives at most 5N per base row, hence 26N per
point. The scaling is nonzero at the displayed parameters. This uses
the row scalings of `ZK-DESIGN.md` at the source pin. Equality weights
cost at most 1+⋯+10 = 55 per row by the carry suffix lengths. Allow
5d for the mask and two for the multiplier determinant. The total
coordinate degree is at most 6·2·55 + 5d + 26·2·1024 + 2, or 53970
for Fibonacci and 54045 for the other two.

**Conditional atoms.** Expose α and the multiplier digits, then the
two OOD parameters, then the query nodes in reverse elimination order.
For each OOD parameter leave a nonconstant digit until last. For r digits
still to expose, a prefix has pʳ completions before exclusions. At most
p^(r−1) are in M and at most one is the other parameter. With one
further digit prescribed there are at most p^(r−1) completions. For
the first parameter each admissible completion has exactly f−p−1
possible second parameters. The map to circle points is injective since
t = y/(1+x). Conditioning on finding an admissible value within the
counter limit multiplies each admissible weight by the same geometric
sum before the distinctness test. Each digest residue has weight u or
u+1 for u = ⌊B/f⌋. Hence a conditional atom is at most

    ((u+1)/u)² / (p−2) ≤ 1/(p−3)

by `Minors.weight_ratio`. This also bounds ordinary digits with no
exclusions. Both multiplier columns have positive indices.

The low bits of independent u32 words are uniform on L indices. By
permutation symmetry the ordered distinct sample is uniform given
success within the draw limit. Verifier `domain.rs::line_node` uses
doubled exponents 1+4j in units of 2^(31−n−log_blowup), with j ranging
over the bit reversal permutation. They are distinct modulo 4L and no
two are negatives modulo 4L. Equal real parts would require equal or
opposite exponents. Each conditional node atom is at most 1/(L−q+1).

**Root count.** Recursively take leading coefficients in the opposite
order to exposure. Each extracted coordinate degree reduces the remaining
total coordinate degree by at least that amount. At a step where the
coefficient survives, the conditional root probability is bounded by
degree times atom. `Minors.roots` uses V2's `Fresh`, `adaptive` and
`root_count` for these steps. Summing gives

    fieldDegree d / 2147483644 + 4q(134+q)/(L−q+1).

| Layout | Numerators and denominators | Upper bound |
|---|---|---:|
| Fibonacci | 53970/2147483644 + 13020/2097132 | 0.62337% |
| Chain | 54045/2147483644 + 13020/2097132 | 0.62337% |
| Allowlist | 54045/2147483644 + 11628/4194286 | 0.27976% |

The Lean specialisations `Minors.demo` and `Minors.allowlist` take
`Descent Ω (fun x => clear x * product reg s (v x)) c` and
`c ≤ cost d q L`. To check the derivation end to end, construct these
two proofs for the conditioned block space Ω, selected embeddings s,
decoded draws v and the product clear of all row scalings above. This
includes checking the base and spare evaluations in F and the conditional
atom laws. Relating the result to `Mask::guard` also requires equality
of its rank tests with `columnGuard` at those draws.

## Refinement required for the Rust statement

`SeededProof.one` applies `one_proof` and `SeededCampaign.repeated`
applies `compose` with `checkedPlan`. The specialised theorems above
use the same comparisons with the empty plan. Their left side is
`joint`. To replace it by the seeded Rust experiment, construct the
following data and proofs at every finite history i for the same
observer and a valid witness. Use one witness-independent `read` and
`post` per public history.

For the three table-free examples the attempt in `draw_campaign`
supplies `formatted` and item 3, and reduces item 4 to statement 2
above. `draw_eq` and `direct_execution` identify `drawStep` with
`joint`. The Rust refinement starts by instantiating the calls and
sessions and comparing the execution in source order with `drawStep`.

1. Prove `actual i = joint (h i) (c i) (padded hb hl)` as laws of the
   next history, and `formatted (c i)`. Here actual runs the source order
   above with prior and suffix reads. This requires a coupling for
   moving salt derivations and unused counters earlier, retaining cache
   hits on rereads and carrying the oracle state across attempts.
   Map failure paths to the public abort event, including allocation
   errors if the execution models them.
2. Construct `Lazy.Wiring (c i) b` for every tape b. Identify the
   protected input word at each hidden call, the public calls replayed
   with saved answers, their separation and the observer start state.
   This includes merged paths, shared folded indices and programmed
   transcript challenges.
3. Prove `programmedAt decodeF (h i) (c i) (k i)`. For each private
   block vector v and public stream x the programmed observation law
   must equal `k i x (consume decodeF (cells d) v [])`, including the
   prior-overlap branch. `SeededProof.programming` then supplies
   `Source.programming` by the sampler law.
4. Prove `frameAt decodeF (k i) (read i) (post i) reg input bit ξ D plan w`.
   For each x with a good frame, the uniform cell mixture `fixed d (k i) x`
   must equal `external` on that frame followed by `post i x`. This
   needs the bounded sampler and row machine, mask, inverse fibre maps,
   folds, certificate, path encoding and stopping branches. In the
   general table case `SeededProof.rendering` keeps the full actual
   fixed-stream reply on a bad frame. A later sampler rejection encoded
   as no frame is good, so an earlier visible pole error there must also
   be accounted for when choosing the frame.
