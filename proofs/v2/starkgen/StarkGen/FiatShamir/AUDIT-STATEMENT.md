# Statement audit: solmath-stark non-interactive soundness (`ordinary_bound` and relatives)

Audited tree: branch `aspis-stark-sound-audit` at `b916f5a04a6`, Lean project
`proofs/v2/starkgen`. Rust reference: `d13ac37aa2b` (`archive/aspis-stark-fix`).
Paths below are relative to `proofs/v2/starkgen/StarkGen` unless stated.
This is a reading audit. No Lean file was edited, nothing new was proved, and no
compile was run: the `#print axioms` evidence is the committed receipts, whose
source hashes match the audited files (see section 1).

Verdict: **established with stated limits**. The theorem is a real random-oracle-model
statement with no hidden hypotheses. The event is the right one, and the relation is the
circuit's constraint system. Four limits apply (L1 to L4, section 8). Two of them, L1 and
L2, make the public sentence "enforces a 128-bit security level, proved in Lean 4 for
every accepted circuit" broader than what is proved.

## 1. Hypotheses, fully unfolded

`FiatShamir/Discharge/ByteBound.lean:64-70`:

```lean
theorem ordinary_bound (scope : Scope d) (id : Digest) (magic : Bytes)
    (u : User) {L Q k : ℕ} (fits : ScheduleFits d (.bound id) u L Q k) :
    prob (event fun y : Words L => Failure d reg id magic (byteRun u L [] y)) ≤
      genError d Q k L :=
  registered_non_interactive_decoded_verifier d reg scope (.bound id) fieldEnum
    (packing d reg) (leafLayout d reg) (lineScan d reg) (dec d reg (.bound id))
    u fits (Failure d reg id magic) (transfer d reg scope id magic u)
```

The section variables are `(d : Description) (reg : Registered d)` (ByteBound.lean:17). The
only local instance is `Nonempty (StarkGen.Sample c I) := sample_exists d reg` (line 22),
which is proved. The premises are:

| Premise | Definition | Nature |
|---|---|---|
| `reg : Registered d` | `Bytecode/Registered.lean:15-16`: `validOk d = true ∧ scopeOk d = true ∧ (configOf d).withM31.ok128 = true` | decidable predicate on the description (section 4) |
| `scope : Scope d` | `Bytecode/Checks.lean:809`: `s8 d ∧ s9 d ∧ s10 d ∧ s11 d ∧ s12 d` (all `= true`) | decidable predicate on the description (section 4) |
| `id magic` | universally quantified | none |
| `u : User` | `FiatShamir/Schedule.lean:248`: `abbrev User := ℕ → Trace → Bytes` | arbitrary deterministic adaptive prover: the next query is any function of the step index and the full trace so far |
| `fits : ScheduleFits d fmt u L Q k` | `Schedule.lean:751-754`: `L ≤ Q + verifierCalls d * k ∧ ∀ y : Words L, ∑ i, genPrice (cfgOf d) (parse d fmt (genRequest u i (past i y))) ≤ genAllowance d Q k` | query budget only (section 3) |

The probability space has the following pieces:
- `Words n := Fin n → Digest` (`Schedule.lean:244`). `prob E := E.card / Fintype.card Ω`
  is the uniform measure (`lean436/Sound/Rounds.lean:15`), and
  `event P := {a | P a}` (`lean436/Sound/Sampler.lean:13`).
- `byteRun` (`Schedule.lean:340-344`) computes `k := user n l`. It answers from
  `l.lookup k` when the query was asked before, and otherwise takes a fresh uniform
  digest `w 0`. This is a lazily sampled random oracle on byte strings with 256-bit
  outputs, queried `L` times.

None of the premises is a proof obligation in disguise. `Registered`, `Scope` and
`ScheduleFits` are decidable or arithmetic predicates on the description and the query
budget. None is a structure field asserting a property of the verifier, decoder, layout
or hash. The restoration and transfer hypotheses of the generic theorem
(`Soundness.lean:223-236`, `restore` and `transfer`) are both discharged:
- `restore` by `decoded_restoration` (`Discharge/Restore.lean:240`), used in
  `Closed.lean:55-57`;
- `transfer` by `transfer` (`ByteBound.lean:53-62`).

`MaskDegree` is discharged by `verifier_degree` (`Bytecode/Prefix.lean:96`). The
proximity premise `Prox` comes from `prox_of_johnson` (`ProxProof.lean:84`, ArkLib's
formalisation of BCH+25 Thm 4.6) via `Closed.lean:3,9`. It is proved, not assumed.

Axioms:
- `Discharge/axioms-final.tsv` records
  `ordinary_bound`, `fibonacci_bound`, `builtin_bound`, `declared_bound` and `payment_bound`,
  each `depends on axioms: [propext, Classical.choice, Quot.sound]`.
- `Discharge/runs-final.tsv` records exit 0 for `ByteBound.lean` (sha256 `7a8598cb…`) and
  `Modes.lean` (`0cbafe3f…`). These equal the hashes of the audited sources.
- Because `#print axioms` follows the whole dependency closure, no `sorryAx`,
  `Lean.ofReduceBool` (`native_decide`) or user axiom is reachable.
- A text search of `StarkGen/`, `lean436/{Sound,P4,P5}` for `sorry`, `axiom`,
  `native_decide`, `opaque`, `implemented_by`, `unsafe` and `partial def` found nothing.

## 2. The event

### 2(a) `Accepts` against `verify_inner`

`Failure` (`Discharge/Extract.lean:96-99`):

```lean
def Failure (id : Digest) (magic : Bytes) (t : Trace) : Prop :=
  ∃ pub proof, Accepts d id magic pub proof t ∧
    ¬ ∃ a, byteExtract d reg id magic pub proof t = some a ∧
      StarkGen.IOP.Valid c (publicRelation d reg (verifierZk d) pub) a
```

`Accepts` (`Discharge/Acceptance.lean:103-106`):

```lean
def Accepts d airId magic pub proof trace : Prop :=
  d.masked = false ∧ d.protocol.zk = true ∧
    verifyInner d airId magic pub proof (fun x => trace.lookup x) = some ()
```

The event has two strong features:
- it quantifies existentially over `pub` and `proof`, so any accepted proof recoverable
  from the trace counts, including the last of many attempts;
- it places no restriction on `pub` or on the proof bytes beyond what the verifier checks.

Conjuncts, with `verifyWith` (Acceptance.lean:72-79) and `checkedRows` (31-70) against
`verify.rs` `verify_inner` (lines 140-261):

| Lean | Rust (`verify.rs` at d13ac37aa2b) | Match |
|---|---|---|
| `d.masked = false` | none (selects the ordinary weight table `atTableG`). Masked descriptions go through `modeFailure`/`builtin_bound` (`ModeData.lean:94-99`), which has no such conjunct | restriction on `d`, covered by the mode theorems |
| `d.protocol.zk = true` | none in `verify_inner` (the `cfg.zk.is_some()` branches). Registration S1 rejects `!air.zk` (`register.rs` `scope`, S1) and Lean `scopeOk` has the same conjunct (`Checks.lean:545`) | implied by registration, excludes no registered circuit |
| `layout d` (ProofBytes.lean:48-68) | `cfg.validate()`, `Layout::try_new` (verify.rs:149-150, layout.rs:48-97) | offsets compared term by term for `zk = true`: semantic size, OOD, boundary 40, rounds 240, root 32, final `40·2^(n-4)`, openings stride, slots, certificate `80(n-4)`, geometry `20q`. Identical |
| `parseAndScan` (ProofBytes.lean:79-88) | `parse_and_scan` (verify.rs:72-96) | same length, magic, variant, zero padding and canonical-word scans. `scan_words_canonical` rejects words `≥ 2^31-1`, the same as Lean `word < p` |
| `readSemanticFrom` with `seed` (Semantic.lean:47-68, ProofBytes.lean:145-148) | `read_semantic`, `seed`, `read_row`, `round_eval` (semantic.rs) | same `≤ 12` public pieces (`MAX_PUBLIC_PIECES = 12`), seed `≤ 160`, record parsing, canonical checks, and final check `running = values[nOpen·cols+maskCol] + ch[nCh-1]·c` |
| `sampleOOD` | `sample_ood` | same call |
| `hash (newInput …)`, `sampleAffineG 30`, `scalarF 31`, `scalarG 32`, `scalarG 33`, `queries 34`, `scalarF 35` | `Transcript::new`, `sample_affine_g(30)`, `scalar_f(31)`, `scalar_g(32/33)`, `queries(34)`, `scalar_f(35)` | same order and payload slices |
| `checkedGeometry`, `powersF`, `projected`, `jointBaseG`, `lineSumsAndCubicG`, `guard (lhs₁ = rhs₁)` | the same functions, `if lhs1 != rhs1` | same |
| `finishRelationRoundG ×2`, `scalarF 49`, `finalRoundsG`, `equalityTables`, `finalMessageAtG`, `pointWeights`, `atTableG`, `queryWeightMlePairs`, `guard (f·(wt+q·λ) = current)` | the same, `if f_at.mul(combined) != current` | same |
| `mergedMerkle` (after all of the above) | `merged_merkle` (last) | same position |

No Lean conjunct lacks a Rust counterpart (apart from the two restrictions on
`d` above), and no length, canonicality or "clean log" condition is stronger than Rust.
Several Rust failure paths are absent in Lean, which makes Lean accept more and is
harmless for soundness:
- `G::from_le_bytes(boundary)`, already implied by the OOD-to-root canonical scan;
- allocation failures in `filled`;
- `equality_tables` and `PointWeights::new` errors.

Depth of this check: the top-level control flow and `layout`, `parseAndScan`, `seed` and
the semantic functions were compared by reading. `Draws`, `Folding`, `Trees` and
`Weights` were spot-checked through the 32-row correspondence in `DISCHARGE.md`
("Coordinates and indexing") and the query loop (section 6), not re-derived line by line.
Formal refinement of the translated Rust to `Accepts` is later work.

### 2(b) Tie to the oracle

The verifier's hash is `fun x => trace.lookup x` (`Acceptance.lean:106`). A query absent
from the trace gives `none`, so the whole `Option` computation fails. The theorem applies
`Failure` only to `t = byteRun u L [] y` (ByteBound.lean:66). Every pair in that trace is
`(k, y)` with `y` either a fresh uniform word or the earlier answer for `k`
(Schedule.lean:340-344), so every digest the verifier reads is the oracle's answer. A trace
with invented digests cannot arise. The requirement that the verifier's own queries appear
in the prover's trace is the standard ROM convention, and it is paid for by counting the
verifier's calls in `L` (`L ≤ Q + verifierCalls d * k`).

### 2(c) Extractor and relation

`byteExtract` (Extract.lean:92-94) applies `recover` to the verifier's `Receipt`. `recover`
(57-62) reads the Merkle-leaf preimages out of the trace (`byteLeaves`) and runs
`StarkGen.IOP.extract`. This is a straight-line extractor that uses only the trace and the
proof. The complement of `Failure` gives existence of a valid witness, which is soundness
in the language sense. No cost bound for `extract` is stated. That matters only for a
knowledge-soundness reading, not for the soundness reading.

The relation is `publicRelation d reg zk pub = relOf d (publicValue d pub.flatten)
(publicBit pub.flatten) ξ D₀ zk` (Extract.lean:54-55), with `Valid a := (∀ i j, R.lanes a i j
= 0) ∧ ∀ i, R.copies a i = 0` (`IOPExtraction.lean:134`) and `relOf`
(`Bytecode/AirOf.lean:269-277`):
- `lanes`: the first `width d` emitted lanes of the description's program, evaluated on
  every row of the base-column witness (helper and mask columns zero).
  - `width = min protocol.lanes (number of clean lanes)` (AirOf.lean:259-261).
    `validOk` forces `protocol.lanes = nEmit` (Checks.lean:470).
  - The two excluded lanes are the LogUp outputs, which by S4/S8 implement the copy
    argument.
  - Boundary constraints (`rowsel`), public-input binding (`ldpub`) and Poseidon blocks
    (`pos2`) are program instructions and therefore lanes.
- `copies`: `link`, i.e. `src i - dst i` for every enabled producer/consumer pair
  (AirOf.lean:250-251). The format's only lookup mechanism (at most one table, entries
  paired by `tag_delta`, S4) is this copy argument.
- In masked (prefix/interval/runs) mode, rows outside the declared intervals are
  unconstrained (`padding`, AirOf.lean:230-231, 240). This is the intended semantics of a
  masked layout.
- The relation does not depend on `zk`: neither `rows` nor `link` reads it. So in masked
  modes the relation concerns the unmasked base witness.

`Valid` is not trivially true for a description with a non-trivial program. `Failure` is
not made impossible by the definitions.

## 3. The bound

`Schedule.lean:698-749`:
`genError d Q k L = genFactor d * (Q * genReadLimit c + k * genSubmission d) + J L`.

Here `genSubmission d = ErrorBound c + (n-1)(rowCost eq + rowCost masked) + (f-1)·rowCost
finalRounds + verifierCalls d · rowCost copy`, and `J L = (C(L,2) + L(L+1))/2^256`
(`lean436/Sound/Campaign.lean:10`). The parameters mean:
- `L` is the total number of oracle calls, the verifier's included.
- `Q` is the budget of priced reads outside submissions.
- `k` is the number of verifier-shaped submissions whose calls are priced at
  `genSubmission`.

`Numbers.lean:105-110`:

```lean
theorem genError_le_registered (d) (hreg : Registered d)
    (hm : maxFieldCount d ≤ 63) (ho : d.protocol.oodPoints ≤ 31) (Q k L : ℕ) :
    genError d Q k L ≤ (1 + 1 / (2:ℚ)^95) *
      ((Q : ℚ) * (1 / 2^128) + (k : ℚ) * ((stageCount d : ℚ) * (1 / 2^128) +
        (verifierCalls d : ℚ) * (cfgOf d).rowCost .copy)) + J L
```

Growth is linear in `Q` and `k`, with a birthday term `≈ 1.5 L^2 / 2^256`. There is no `Q^2`
term at the 2^-128 scale.

`ScheduleFits` restricts nothing but the budget. `all_reads` (Schedule.lean:756-766) proves
`ScheduleFits d fmt u L L k` for every `u`, `L` and `k`, including `k = 0`, so an arbitrary
adaptive prover making `L` calls is covered. Nothing requires well-formed, non-adaptive or
pre-fixed queries. Combining `ordinary_bound` with `all_reads … L 0`,
`genReadLimit_le_pow128` (Schedule.lean:715) and `genFactor_lt` (Numbers.lean:29) gives,
for every registered scoped `d` with `maxFieldCount d ≤ 63`:

    Pr[Failure] ≤ (1 + 2^-95) · L · 2^-128 + J(L).

This is the work-normalised 128-bit statement for an adversary making `L` hash calls.
Lean proves each step. The composed inequality is not stated as one named theorem for the
byte event. `registered_non_interactive_total_queries` (Soundness.lean:282) is the generic
analogue without the numeric step.

Limits on the numbers:
- `hm : maxFieldCount d ≤ 63` means `2(nCols-1) ≤ 63`, i.e. `nCols ≤ 32`. Registration
  allows `nCols ≤ 255` (`shapeOk`, Checks.lean:70; `MAX_COLS = 255` in both Rust crates).
  For 33 to 255 columns the size of `genFactor d` is not proved. By hand,
  `atom·p^5 ≤ 1 + p^5/2^256` gives `genFactor ≤ (1+2^-101)^508 ≈ 1 + 2^-92`, so this is a
  missing lemma rather than a weakness. `ho` always holds (`oodPoints ≤ 4`, Checks.lean:79)
  but is not derived from `Registered` in Lean.
- Per proof (`Q = 0, k = 1`), registration's `ok128` bounds only `ErrorBound ≤ 2^-128`
  (`Registration.lean:84-87`), not `genSubmission`. The generic per-proof bound is
  `stageCount·2^-128 + verifierCalls·rowCost copy`, with `stageCount = 1 + 2(n-1) + (n-5)`
  up to 54 at `n = 20`. The proved instances are:
  - Fibonacci (10,13,21): `< 25/2^128 ≈ 2^-123.4` (`Instances.lean:49-58`), which uses
    only the registration bound.
  - payment v2: `< 17/2^133 ≈ 2^-128.9` (`Instances.lean:127-144`), from the computed
    `ErrorBound`.

What `Q = 0, k = 1` means: at most `verifierCalls d` oracle calls in total, with priced
calls within one verification's stage allowance. This is a prover that does no grinding
beyond the queries of one proof. It says nothing about a prover with extra queries. Those
provers are covered by the general `Q`/`k`/`L` form above.

## 4. Registration and scope

`Registered = validOk ∧ scopeOk ∧ ok128` (Registered.lean:15). These model
`register.rs::register` at d13ac37aa2b: `validate` (rules 1 to 13, with S11 inside rule 11),
`scope` (S1 to S7), `scope_lanes` (S8 to S10) and `config_ok128` (rule 14). Lean omits the
public-buffer cap, which makes it weaker and so covers more descriptions.

`Scope = s8 ∧ s9 ∧ s10 ∧ s11 ∧ s12`:
- S8 to S10 are checked by Rust `scope_lanes`, and S11 by `validate` rule 11.
- **S12 (transcript-domain separation, Checks.lean:799-807) is not checked by registration
  at d13ac37aa2b.** `git grep` at that revision finds no `scope_domains`, `ScopeDomains` or
  equivalent length/prefix test.
- The check exists in `crates/solmath-stark-air/src/register.rs:32,253` at commit `732e756aee0`
  (not an ancestor of `archive/aspis-stark-fix`).
- `NON-INTERACTIVE.md` section 1 states that S12 is enforced by `scope_domains`. That is
  true of the branch, not of the modelled verifier revision.
- The S12 text there (public bytes `4·pubs.len`, frame lengths `39+20·nCols`, `79`, `102`)
  also differs from the Lean `s12`, `frameLengths` and `publicBytes` (Checks.lean:776-807).
  The Lean definitions, and the branch's `AIR-FORMAT.md` S12, are the authoritative ones.

Lean instances of `Registered ∧ Scope`:
- Fibonacci (10,13,21): `Bytecode/Fibonacci.lean:105`.
- payment v1: `scope_v1`, `PaymentRegistered.lean:63`.
- payment v2: `registered_v2`, `scope_v2`, `PaymentRegistered.lean:58,69`.

None was found for the chain, allowlist, claim, preimage or range_check descriptions.
`NON-INTERACTIVE.md:50-52` asserts that they pass S12, which is not a Lean fact. The
`chainDesc` in `Bytecode/Instances.lean:98` has `nC1 = 0` and is an evaluator fixture, not
a registered description.

## 5. Non-vacuity

The premises are satisfiable: `fibR`/`fibS` and `payR`/`payS` (Instances.lean:38-39,
99-100), and `all_reads` for `ScheduleFits`.

No Lean lemma, example or evaluation shows that `Accepts` (or `modeReport = some _`) holds
for any trace. The nearest evidence is outside Lean:
- the Rust test vectors `crates/solmath-stark/tests/vectors/fib_n10_b13_q21`, which Rust
  accepts;
- the reading in 2(a): the Lean conjuncts match Rust and contain no contradiction
  (`masked = false`, `zk = true` and an `Option` pipeline, all satisfiable for
  Fibonacci, whose protocol has `zk = true`, Fibonacci.lean:8).

So the bound is not vacuous by construction, but non-vacuity of `Accepts` is argued, not
proved.

## 6. Model corrections

From `DISCHARGE.md`, "Model corrections" and "Query order":

- **Query order** (`8b+i`): `transcript.rs:115-160` hashes block `b` and takes word
  `i = 0..7` at bytes `4i`, skipping duplicates, in the order `8b+i`. It hashes the next
  block before testing the stop condition. This matches the corrected Lean
  (`ScanOrder.lean`, `QueryLoop.lean`).
  - `ordered_charge` (`Transcript.lean:63-69`) proves the ordered-sample probability
    `≤ rowCost .queries` by `sections` over the same set charge. `scan_densityN`
    (`Query.lean:144`) gives density 1 by symmetry.
  - The `1/(C(N,q)·q!)` remark only changes the sample space. The charge
    `C(T₁-1,q)/C(N₁,q)` is unchanged and rejection mass is not conditioned away. The
    correction did not weaken the earlier lemma.
- **τ (row 15)**: `weights.rs:167,190,210,224-246` uses `τ[0]`, `τ[1]` for the fold slots
  and bit `2τ[2+i/2]+i%2`, as the corrected `openingTerm` does.
- **Mask position (row 16)**: `masking.rs:30-31,117-118` uses slots `j&3`, `(j>>2)&3` and
  `eq[j>>4]`, as stated.
- **Leaf scaling (row 27)**: this changes only the Lean decoder used by the extractor
  (numerator times `(1+t(u,s)²)^512` at n = 10). The Rust acceptance path reads raw values. It
  touches no bound term and no acceptance condition.

## 7. What is proved, and the public sentence

What is proved, at model level:
- Let `d` be a description satisfying the Lean models of registration (`validate`, S1 to
  S7, rule 14 `ok128`) and of rules S8 to S12.
- SHA-256 is modelled as a random oracle from byte strings to 256-bit digests.
- Let `u` be any deterministic adaptive prover making `L` oracle calls.
- Then the probability that the resulting trace contains some `(pub, proof)` that the Lean
  model of `verify_inner` at d13ac37aa2b accepts (AIR-bound seed, registered layout,
  built-in or declared mask weights), while the straight-line extractor fails to output a
  base-column witness satisfying every clean constraint lane on every active row and
  every enabled copy link of `d` with public input `pub`, is at most
  `genFactor(d)·(Q·genReadLimit + k·genSubmission) + J(L)`.
- In particular it is at most `(1+2^-95)·L·2^-128 + J(L)` when `nCols ≤ 32`, using
  `ok128` (per-read cost `≤ 2^-128`).
- The proximity step is ArkLib's BCH+25 Thm 4.6, proved in Lean. The only axioms are
  `propext`, `Classical.choice` and `Quot.sound`.

The link from the translated Rust to this model is planned separate work.

"On-chain registration enforces a 128-bit security level, proved in Lean 4 for every
accepted circuit" is not supported as worded:
1. At d13ac37aa2b, on-chain registration does not check S12, which the theorem assumes
   (L1).
2. For accepted circuits with more than 32 columns, no numeric bound of the 2^-128 kind
   is proved (L2).
3. Per proof, registration certifies `ErrorBound ≤ 2^-128`, not the theorem's
   per-submission error. Read as "at most 2^-128 per proof", the sentence holds for
   payment v2 (2^-128.9) and is proved only to 2^-123.4 for Fibonacci (L3).

Read as the work-normalised Q·2^-128 bound, the sentence holds at model level for
registered circuits that satisfy S12 and have `nCols ≤ 32`.

## 8. Limits and gaps

- **L1.** `Scope` includes S12, which registration does not enforce at the modelled
  revision d13ac37aa2b; it is enforced by the later `scope_domains` addition.
- **L2.** The 2^-128-scale size of `genError` needs `nCols ≤ 32` (`hm`). Registration
  admits up to 255 columns.
- **L3.** The per-proof (`Q = 0, k = 1`) figure is not bounded by registration alone. The
  generic bound is `stageCount·2^-128 + …`, with Fibonacci at `< 25·2^-128` and payment v2
  at `< 17·2^-133`.
- **L4.** No Lean witness that `Accepts` is satisfiable.
- The work-normalised bound is a three-lemma composition, not a named theorem.
- `NON-INTERACTIVE.md` section 1 disagrees with the Lean `s12` on public bytes and frame
  lengths.
