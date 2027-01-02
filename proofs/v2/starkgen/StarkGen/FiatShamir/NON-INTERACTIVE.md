# General non-interactive Fiat-Shamir soundness for registered scoped AIRs

For one submission with no other reads, the probability of accepting
a proof without recovering a valid AIR witness is at most 2⁻¹²⁸ in the
classical random-oracle model under the schedule budget in section 4.

[Registered128.lean](Discharge/Registered128.lean) defines `Registered128 d`
with eight fields: `validOk d = true`, `scopeOk d = true`, `s12 d = true`,
`(cfgOf d).WFc`, the three query inequalities `(cfgOf d).T₁ - 1 ≤ (cfgOf d).N₁`,
`(cfgOf d).q ≤ (cfgOf d).T₁ - 1`, `0 < (cfgOf d).N₁`, and `fits128Int d = true`.
`fits128Int` replaces the numerical comparison in `Ok128`. Write V for
`verifierCalls d`. Registration prices the repeated equality, masked, final
and copy stages as well as the first occurrence of each stage. The exact
comparison in rational units is

    (1 + 2⁻⁹²) (upper + repeated) + J(V) ≤ 2⁻¹²⁸.

[The integer specification](Discharge/FITS128-SPEC.md) gives the equivalent
natural-number comparison `(2^92 + 1) * U + j * (W >> 164) <= W >> 36`.
[FitsBridge.lean](Discharge/FitsBridge.lean) proves both directions in
`fits128Int_iff_valid` with zero slack on validated descriptions and proves
`ok128_of_int` without assuming the previous bound.
[QuerySide.lean](Discharge/QuerySide.lean) proves `test_without_side`: after
`validOk` and `WFc`, `fits128Int d = true` implies the three query
inequalities; [FITS128-SPEC.md](Discharge/FITS128-SPEC.md) retains `ok128::side`
in Rust to reject unsuitable parameters before the big-integer calculation.
The rational test uses a uniform bound on the density change and a power bound
for sampling without replacement.
`Registered128.registered` recovers the earlier `Registered d` predicate, so
the existing byte-verifier theorems apply to every description passing the new
rule.

## 1. Registration rule S12

To instantiate the payment reduction's parser, predecessor routing, and Merkle
completion for every registered description under both transcript seed formats
(`SeedFormat.bound airId` and `SeedFormat.unbound`), registration enforces rule
S12 (`StarkGen.Bytecode.s12` in `StarkGen/Bytecode/Checks.lean` and
`validate.rs::check_scope_domains` in `crates/solmath-stark-air` at `4cb17ac2eaf`).

1. `1 <= seed_len <= 160` and `5 <= opening_len <= 255`.
2. Count base and bit inputs in `small` and extension inputs in `ext`.
   Let `public_bytes = 4 * small + 20 * ext`, `bound_seed_size = seed_len + 69 + public_bytes`,
   `unbound_seed_size = seed_len + 37 + public_bytes`, and
   `opening_size = opening_len + 33`.
3. `opening_size` is separated from `bound_seed_size` and from `unbound_seed_size`.
   Either their byte lengths differ, or their first two bytes differ (`opening_domain[0..2]`
   versus `(seed_domain || [1])[0..2]` and `(seed_domain || [0])[0..2]`).
4. Each of `(bound_seed_size, (seed_domain || [1])[0..2])`,
   `(unbound_seed_size, (seed_domain || [0])[0..2])`, and
   `(opening_size, opening_domain[0..2])` meets all three conditions.
   * byte length strictly greater than 37 (disjoint from short 35- and 36-byte
     squeeze/advance inputs)
   * byte length not in the description's semantic or opening frame lengths
     (`39`, `71`, `59`, `39 + 20 * sumcheckDegree`, `39 + 20 * (nOpen + 1) * nCols`,
     `38 + 20 * oodPoints * nCols`, `78`, `278`, `310`, `38 + 40 * 2^(n - 4)`,
     `38`, `118`)
   * the length and prefix together differ from each reserved pair.
     These are the parent `(66, [0x52, 0x02])`, C1
     `(34 + 16*nBase + 80*nC1, [0x10, 0x71])`, C2
     `(34 + 80*nC2, [0x10, 0xf1])` and folded leaf `(194, [0x10, 0x72])`.

All other overlaps among hash inputs are handled by the payment reduction's own
classification mechanism without restricting the description further.

* Semantic and opening framed inputs share row index ranges when `n >= 12`, but
  semantic frames always have odd byte lengths (`39 + even`) and opening frames
  always have even byte lengths (`38 + even`), separating them by length parity.
* A C1 leaf and an opening frame can have the same length. For example,
  `nBase = 9`, `nC1 = 1`, `nC2 = 1` and one OOD point give a C1 length
  of 258 and an OOD frame length of 258. The high byte of
  word 7 at offset 33 in an accepted leaf is below `0x80` by M31
  canonicality. A framed transcript has byte 33 at least `0xa0`.
* Repeated squeezes, advances, and identical-length framed rows share common
  stream keys and are routed by predecessor digests recorded in the oracle log,
  charging collisions and guesses through `J(L)`.

Both frozen payment descriptions (`paymentV1`, `paymentV2`), the Fibonacci
descriptions, the Poseidon2 chain descriptions, and all four ready-made circuit
templates (`allowlist`, `claim`, `preimage`, `range_check`) pass S12.

## 2. General non-interactive theorem

In `StarkGen/FiatShamir/{Grammar,Schedule,Restoration,Soundness}.lean`, for any
description `d : Description` satisfying `Registered d` and `Scope d`, any
masking weight family `zk` satisfying `MaskDegree zk` (instantiated to
`verifierZk d` for ordinary, prefix, interval, and active-runs layouts in
`registered_non_interactive_verifier`, and to `declaredZk a` for author-declared
placements in `registered_non_interactive_declared`), and either transcript seed
format `fmt : SeedFormat` (`SeedFormat.bound airId` or `SeedFormat.unbound`),
let `c = cfgOf d = (configOf d).withM31`.

### Hypotheses

Items 1 and 2 are the random-oracle model and budget of the pinned V2 payment
non-interactive theorem (`missing_nk` in `nkmodel/StagesNK.lean`,
`P4/Oracle.lean`, `P4/Merkle.lean`). Item 3 is not a modelling assumption:
the pinned payment theorem `starkFailure_le_nk` (`nkmodel/GameNK.lean`) proves
its counterparts for the payment verifier, and here they are hypotheses.

1. **Random-oracle model (`byteRun`)**: SHA-256 is modeled as a uniform random
   oracle on byte strings returning 256-bit digests, queried adaptively by a
   deterministic prover strategy `u : User` for `L` queries (`Words L`).
2. **Schedule budget (`ScheduleFits d fmt u L Q k`)**: the prover's query
   schedule uses at most `L <= Q + verifierCalls d * k` total oracle calls and,
   for every oracle reply tape `y : Words L`, the sum of parsed stage prices
   `genPrice c (parse d fmt req)` over the `L` requests is at most
   `genAllowance d Q k = Q * genReadLimit c + k * genSubmission d`.
   (Unconditionally, `all_reads` proves `ScheduleFits d fmt u Q Q 0` for any
   `Q`-query prover with no schedule restriction, yielding
   `registered_non_interactive_total_queries`.)
3. **Restoration and trace transfer (`submit`, `book`, `restore`, `transfer`)**:
   `registered_non_interactive` takes a submission rule `submit` and a book
   with two hypotheses. `restore : GenRestoration …` says that every
   submission of the rule on a collision-free log has a prover whose
   accounting strategy agrees with the book at each logged challenge.
   `transfer` says that the byte event `E` on a collision-free lifted log gives
   a submission of the rule with checked Merkle paths that the IOP decision
   accepts and from which the straight-line extractor gets no valid witness.
   The stage packing `decode`, `layout` and `scan` are parameters; each type is
   inhabited (`Discharge/Parameters.lean`).

   For decoded rules (`Discharge/Restore.lean`), `decoded_restoration` proves
   `restore` for every decoder and every masking family, and
   `registered_non_interactive_decoded` (`Discharge/Closed.lean`) has `transfer`
   as its only verifier obligation. [Acceptance.lean](Discharge/Acceptance.lean)
   defines ordinary AIR-bound byte acceptance. The query coin carries the
   first-occurrence order. `grouped_indices` equates the decoded query list
   with the decision indices on matching block replies.
   [DISCHARGE.md](DISCHARGE.md#query-order-and-batching) gives the
   coordinate formulas, the batching charges and the role of query order.

### Generalized bound quantities

Let `p = 2^31 - 1`, `atom = ceil(2^256 / p^5) / 2^256`, and
`accepted = atom / (1 - p * atom)`. As a function of `d`:

* `maxFieldCount d = max(4, n, 2 * (cols - 1))`
* `genFactor d = max(1, (atom * p^5)^(maxFieldCount d), (accepted * (p^5 - p))^oodPoints)`
* `transcriptCalls d = 9 * n + 2 * cols + oodPoints * oodMaxAttempts + 2 * queryBlocks + 31`
* `merkleCalls d = slotNodes.1 + slotNodes.2.1 + slotNodes.2.2 + 3 * q + 3 * (q - 1)`
* `verifierCalls d = transcriptCalls d + merkleCalls d`
* `genReadLimit c = max_{i in Test} c.rowCost i` (proved `<= 2^-128` in
  `genReadLimit_le_pow128`)
* `genSubmission d = ErrorBound c + (n - 1) * (c.rowCost .equality + c.rowCost .masked) + (f - 1) * c.rowCost .finalRounds + verifierCalls d * c.rowCost .copy`
* `J L = (L * (L - 1) / 2 + L * (L + 1)) / 2^256`
* `genError d Q k L = genFactor d * (Q * genReadLimit c + k * genSubmission d) + J L`

Theorem `registered_non_interactive` proves:

    prob (event fun y : Words L => E (byteRun u L [] y)) <= genError d Q k L.

On `Payment.paymentV2`, `payment_v2_params_eq` proves exact equality of
`transcriptCalls = 245`, `merkleCalls = 1124`, `verifierCalls = 1369`,
`maxFieldCount = 58`, and `genFactor = V2.Sound.RO.factor`.

## 3. Numerical bounds per proof (`k = 1`, `L = Q + verifierCalls d`)

All values below are computed in exact rational arithmetic from the Lean
definitions above.

| Configuration | Key parameters `(n, b, q, dR, cols, ood)` | `verifierCalls` | `genReadLimit` | `genSubmission` | Bound at `Q = 0` | Bound at `Q = 2^64` | Bound at `Q = 2^80` | Max `Q` (`< 2^-128`) | Max `Q` (`< 2^-100`) |
|---|---|---:|---:|---:|---:|---:|---:|---:|---:|
| (a) Payment v2 | `(10, 13, 21, 27, 30, 3)` | `1,369` | `2^-133.6248` | `2^-133.0491` | `2^-133.0491` | `2^-69.6248` (`1.10e-21`) | `2^-53.6248` (`7.20e-17`) | `47` | `13,245,588,591` (`2^33.62`) |
| (b) Fibonacci (10,13,21) | `(10, 13, 21, 12, 4, 2)` | `1,623` | `2^-133.6248` | `2^-133.3309` | `2^-133.3309` | `2^-69.6248` (`1.10e-21`) | `2^-53.6248` (`7.20e-17`) | `48` | `13,245,588,592` (`2^33.62`) |
| (b') Fibonacci (10,14,19) | `(10, 14, 19, 12, 4, 2)` | `1,542` | `2^-130.3925` | `2^-130.3442` | `2^-130.3442` | `2^-66.3925` (`1.03e-20`) | `2^-50.3925` (`6.77e-16`) | `4` | `1,409,509,710` (`2^30.39`) |
| (b'') Fibonacci (12,13,21) | `(12, 13, 21, 14, 4, 2)` | `1,767` | `2^-133.6151` | `2^-133.1591` | `2^-133.1591` | `2^-69.6151` (`1.11e-21`) | `2^-53.6151` (`7.25e-17`) | `47` | `13,156,816,063` (`2^33.62`) |
| (c) Poseidon2 chain | `(10, 14, 21, 27, 29, 2)` | `1,736` | `2^-137.5460` | `2^-134.1547` | `2^-134.1547` | `2^-73.5460` (`7.25e-23`) | `2^-57.5460` (`4.75e-18`) | `737` | `200,661,637,054` (`2^37.55`) |
| (d) Masked template (`preimage` / `allowlist`) | `(10, 14, 19, 28, 30, 2)` | `1,312` | `2^-130.3925` | `2^-130.2870` | `2^-130.2870` | `2^-66.3925` (`1.03e-20`) | `2^-50.3925` (`6.77e-16`) | `4` | `1,409,509,710` (`2^30.39`) |
| (d') Masked template (`claim`) | `(10, 14, 19, 28, 32, 2)` | `1,316` | `2^-130.3925` | `2^-130.2868` | `2^-130.2868` | `2^-66.3925` (`1.03e-20`) | `2^-50.3925` (`6.77e-16`) | `4` | `1,409,509,710` (`2^30.39`) |
| (d'') Masked template (`range_check`) | `(10, 14, 19, 28, 39, 2)` | `1,330` | `2^-130.3925` | `2^-130.2869` | `2^-130.2869` | `2^-66.3925` (`1.03e-20`) | `2^-50.3925` (`6.77e-16`) | `4` | `1,409,509,710` (`2^30.39`) |

Notes on the table:

* **Payment v2 agreement with `V2.NKModel.Cost.errorNK`**: `genFactor`,
  `verifierCalls` (`1,369`), and `J(L)` match `errorNK` identically. At
  `Q = 0, k = 1`, both give `2^-133.0491 < 2^-133` (the difference between
  `c.copyDeg = 3,892` and `copyCostNK`'s `3,346` is below `2^-266`). At
  `Q = 2^64` and `Q = 2^80`, `genError` uses the exact unrounded query charge
  `genReadLimit = queryCharge ≈ 0.6584 * 2^-133 = 2^-133.6248`, whereas
  `CostNK.errorNK` used the rounded rational upper bound `readLimit = 0.659 * 2^-133 = 2^-133.6016`,
  giving `2^-69.6016` and `2^-53.6016` respectively (within `0.023` bits, and
  `genError <= errorNK`).
* **Dominant stage**: for payment v2, Fibonacci, and the masked ready-made
  templates, `genReadLimit` is the query stage `queryCharge`; for the Poseidon2
  chain (`n = 10, b = 14, q = 21`), `q = 21` pushes `queryCharge` down to
  `2^-144.1`, so the masked sumcheck stage (`2^-137.5460`) dominates `genReadLimit`.
* **Density factor**: `genFactor d - 1` is `2.29e-29` for payment v2 and masked
  `preimage`/`allowlist`, `3.94e-30` for Fibonacci, `2.21e-29` for Poseidon2
  chain, and at most `2.00e-28` across every registrable configuration
  (`cols <= 255`, `maxFieldCount <= 508`).
* [One submission](Discharge/PER-PROOF.md) records the Small and Maximum
  examples accepted under the old threshold. Both fail `fits128Int`.

## 4. What the theorems state

The statements in [Headline.lean](Discharge/Headline.lean) belong to
`StarkGen.FiatShamir.Discharge` with `Rust` open.

```lean
theorem registered_proof_bound (d : Description) (reg : Registered128 d) (scope : Scope d)
    (fmt : SeedFormat) (suffix : Option Declared.Layout) (valid : ModeValid d suffix)
    (magic : Bytes) (u : User) (fits : ScheduleFits d fmt u (verifierCalls d) 0 1) :
    prob (event fun y : Words (verifierCalls d) =>
      modeFailure d reg.registered fmt suffix magic (byteRun u (verifierCalls d) [] y)) ≤
      1 / 2^128

theorem registered_work_bound (d : Description) (reg : Registered128 d) (scope : Scope d)
    (fmt : SeedFormat) (suffix : Option Declared.Layout) (valid : ModeValid d suffix)
    (magic : Bytes) (u : User) (L : ℕ) :
    prob (event fun y : Words L =>
      modeFailure d reg.registered fmt suffix magic (byteRun u L [] y)) ≤
      (1 + 1 / (2:ℚ)^92) * L / 2^128 + J L
```

| Input or condition | Classification | Role |
|---|---|---|
| `d`, `reg`, `scope` | Circuit and registration checks | Decoded circuit and registration checks. `Registered128 d` requires `validOk`, `scopeOk`, `s12`, `WFc`, the three query inequalities (`T₁ - 1 ≤ N₁`, `q ≤ T₁ - 1`, `0 < N₁`) and `fits128Int`. `Scope d` supplies S8–S12, with S12 also explicit in `Registered128`. |
| `fmt`, `magic`, `suffix`, `valid` | Fixed verifier parameters | Either seed format (`bound airId` or `unbound`) is allowed. With `suffix = none`, `ModeValid` is `True`. With `suffix = some a`, `ModeValid` requires `Declared.Accepted`, including its suffix and mask-load checks. |
| `u`, `L`, `Words L`, `byteRun` | Classical random-oracle model | Arbitrary adaptive byte requests `u` and total oracle reads `L`, including the verifier's. Uniform 256-bit replies with cached repeats model SHA-256 as a classical random oracle. |
| `fits` | Schedule budget (`registered_proof_bound` only) | One-submission budget `Q = 0, k = 1, L = V`: on every reply tape `y`, the sum of parsed request prices is at most `genSubmission d`. This price condition is a separate premise from the call count. Absent from `registered_work_bound`. |
| Restoration, trace transfer and cleanliness | Proved internally | `decoded_restoration` and `Rust.mode_transfer` supply the verifier implications. Collisions and guesses are charged through `J`. |
| Rust parsing, arithmetic and execution | Outside Lean | The theorems concern the decoded Lean model. Transferring them to a compiled Rust binary requires proving Rust parsing, checked arithmetic and verifier execution against the model. [DISCHARGE.md](DISCHARGE.md#executable-verifier-differential-test-not-a-theorem) records a differential TEST (not a theorem) on 18 proof cases. |

The event `Rust.modeFailure` requires the protocol mask flag and some
public inputs, proof and successful receipt on the trace for which
`recover` returns no witness satisfying `publicRelation`. The statement
concerns the registered AIR relation. Payment authorisation and settlement
require the application relation. The work theorem uses `all_reads` with
Q = L and k = 0, so it has no schedule premise.

| Limit | Result in the decoded model |
|---|---|
| L1 closed | `Registered128.domains` gives S12 for both transcript seed formats. |
| L2 closed | `registered_factor` bounds the density change for up to 255 columns and four OOD points. `registered_work_bound` uses that bound for every L. |
| L3 closed | `Registered128.single` bounds the full submission price and `registered_proof_bound` bounds the byte event. |

Even with zero copy links, J(V) includes V(V+1)/2²⁵⁶. Consequently
`Registered128.capacity` bounds the sum of the three Merkle capacities
by 2⁶⁴. The example in `unbounded_single` uses the earlier `Registered`
predicate. Its conclusion would contradict `Registered128.single` at m = 1.

[Certified.lean](Discharge/Certified.lean) and
[Shipped.lean](Discharge/Shipped.lean) prove `Registered128`, `Scope`
and the following upper bounds. Each value is an integer number of
millionths of 2⁻¹²⁸, rounded upwards by comparing integers in Lean.
`Certified.per_proof` gives the same bound for the byte event in every
valid mode at the one-submission budget.

| Description | V | Millionths | Certificate |
|---|---:|---:|---|
| Fibonacci (10,13,21) | 1623 | 25011 | `fibonacci128` |
| Poseidon2 chain | 1736 | 14037 | `Fixtures.Chain.certified128` |
| Payment v1 | 1369 | 30371 | `payment128_v1` |
| Payment v2 | 1369 | 30371 | `payment128_v2` |
| Preimage | 1312 | 205793 | `Fixtures.Preimage.certified128` |
| Range check | 1330 | 205808 | `Fixtures.RangeCheck.certified128` |
| Claim | 1316 | 205833 | `Fixtures.Claim.certified128` |
| Allowlist | 1312 | 205803 | `Fixtures.Allowlist.certified128` |

The Rust reference at `fc59273c7a5` supplies the input fields and old
registration verdicts. The new threshold is specified in Lean. Compile receipts
and `#print axioms` outputs for `Headline.lean`, `Registered128.lean`,
`FitsInteger.lean`, `FitsBridge.lean`, `QuerySide.lean`, `FitsVectors.lean`,
`Millionths.lean`, `Certified.lean`, and `Shipped.lean` are recorded in
[runs-headline.tsv](Discharge/runs-headline.tsv) and
[axioms-headline.tsv](Discharge/axioms-headline.tsv) (all 9 files exit 0, 12.92 s
total, peak RSS 3,731,864 KiB, 0 swaps; all 30 declarations use only `propext`,
`Classical.choice`, `Quot.sound`). A proof of Rust parsing, checked arithmetic
and verifier execution against this model would be required to transfer the
result to a deployed binary.
