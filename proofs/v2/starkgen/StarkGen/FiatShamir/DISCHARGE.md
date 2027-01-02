# Hypotheses of the general non-interactive theorem

## Registration and failure of extraction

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

The following declarations in [Headline.lean](Discharge/Headline.lean)
use the namespace `StarkGen.FiatShamir.Discharge` with `Rust` open.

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
| Rust parsing, arithmetic and execution | Outside Lean | The theorems concern the decoded Lean model. Transferring them to a compiled Rust binary requires proving Rust parsing, checked arithmetic and verifier execution against the model. See [Executable verifier differential TEST](#executable-verifier-differential-test-not-a-theorem) below for a differential TEST (not a theorem) on 18 proof cases. |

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

The Rust reference at `fc59273c7a5` supplies the input fields and old
registration verdicts. The new threshold is specified in Lean. A proof
of Rust parsing, checked arithmetic and verifier execution against this
model would be required to transfer the result to a deployed binary.

## Source pins

The earlier registration reference is `4cb17ac2eaf`. The verifier reference for
`Accepts` is `d13ac37aa2b`. The command
`git diff --stat d13ac37aa2b 4cb17ac2eaf -- crates/solmath-stark/src`
produced no output. Both source directories have Git tree ID
`ecf04d4e6fecae10ad87c626ed23b617d854e508`.

In `crates/solmath-stark-air/src`, `register.rs::register` calls
`validate.rs::validate`. After validating the sections and program,
`validate_impl` calls `check_scope_domains` at line 2589. For decoded
bytes the S12 comparisons match [section 1](NON-INTERACTIVE.md#1-registration-rule-s12).
Rust reads the variant and domain contents as bytes. Lean explicitly
bounds each by 255. Rust checks seed length in the domain checks,
and Lean requires 1 to 160 in `formatOk`. Both add 33 to the opening
length and require a result above 37. The public-type check puts extension
inputs last, so `4*n_small + 20*(n_pub-n_small)` equals `publicBytes`.
The two seed lengths include 69 or 37 bytes of overhead. Appending the
binding flag before taking two bytes agrees with the Rust branch for
a one-byte seed. For equal initialisation lengths both compare two-byte
prefixes. Each of the three `separate_init` calls checks the strict lower
bound, all twelve frame lengths and all four reserved pairs. These rules
were compared directly against both sources. The pinned `VALIDATE-SPLIT.md`
records 12 accepts and 21 rejects with zero disagreements for S12.

## General reduction in Soundness.lean

For `d : Description` and `hreg : Registered d`, with `c := cfgOf d`,
`I := Last (depthOf d hreg)`, `D₀ := geometry c (depthOf d hreg)` and the
local instance `Nonempty (Sample c I) := sample_exists d hreg`:

    registered_non_interactive (scope : Scope d) (fmt : SeedFormat)
      (e : Fin orderF ≃ F) (zk : ZkWeights c F G) (mask : MaskDegree zk)
      (decode : GenPacking (genSchedule d hreg e) (IOP.Game c D₀ excluded))
      (book : Book (IOP.Game c D₀ excluded) Bytes (GenRaw (genSchedule d hreg e)))
      (layout : GenLayout c I M F G Bytes) (scan : IOP.Scan I)
      (submit : Log Bytes (GenRaw …) → GenSubmission d hreg Bytes (GenRaw …) → Prop)
      (restore : GenRestoration d hreg zk layout submit (genGrouped decode) book)
      (u : User) {L Q k : ℕ} (fits : ScheduleFits d fmt u L Q k)
      (E : Trace → Prop)
      (transfer : ∀ t l, GenLift d hreg fmt e u L t l →
        Clean (fun _ _ _ => False) l → E t → genWin d hreg zk layout scan submit l) :
      prob (event fun y : Words L => E (byteRun u L [] y)) ≤ genError d Q k L

The `verifier` variant fixes `zk := verifierZk d` and `mask := verifier_degree`.
The `declared` variant takes any `a : Placement c` and fixes
`zk := declaredZk a`, `mask := declared_degree a`; it does not require
`Declared.Accepted`.

## Classification

(a) definition or parameter of the model; (b) modelling assumption that the
pinned payment theorem also makes; (c) obligation about the verifier or the
description left to the caller.

| Hypothesis | Kind | Status |
|---|---|---|
| `d`, `hreg : Registered d`, `scope : Scope d` | a | the registration predicate |
| `Nonempty (Sample c I)` | a | `sample_exists d hreg` |
| `fmt : SeedFormat` (`bound airId` or `unbound`) | a | both formats covered |
| `e : Fin orderF ≃ F` | a | `Rust.fieldEnum` uses little-endian radix-p digits. |
| `decode : GenPacking …` | a | `Rust.packing` selects the coordinates listed below. |
| `book` | a | any function of the prefix log and key. It must be the same book for which `restore` is proved. |
| `layout : GenLayout` (leaf decoders, path encodings, injectivity) | a | `Rust.leafLayout` decodes tagged leaves and full-height paths. |
| `scan : IOP.Scan I` | a | `Rust.lineScan` enumerates the fibres by index. |
| `zk`, `mask` | a | discharged by `verifier_degree`, `declared_degree` |
| `u : User`, `L Q k` | a | the adversary and its budget |
| `fits : ScheduleFits d fmt u L Q k` | a | a budget condition on `u`, as `ScheduleFitsNK` (`nkmodel/StagesNK.lean:137`). `all_reads` discharges it with `Q = L`. |
| uniform `Words L`, `Clean`, `J L` | b | the classical random-oracle model of `missing_nk` (`nkmodel/StagesNK.lean:255`) and `reduction` (`lean436/P5/Transport.lean:47`) |
| `submit` | a | the rule that says which submissions a log contains |
| `restore : GenRestoration …` | c | proved for every decoded rule and its book (`decoded_restoration`) |
| `E` | a | any byte event |
| `transfer` | c | Proved for the byte events by [Rust.transfer](Discharge/ByteBound.lean) and [Rust.mode_transfer](Discharge/Modes.lean). |

`GenRoot`, `GenRoots`, `GenLeaves`, `GenSubmission` and `GenPaths` occur only
inside `genWin` (the event) and inside the premise of `restore`; they are not
hypotheses. `GenRestored` and `GenRegistered` occur only inside `restore`.

## What is discharged

[Parameters.lean](Discharge/Parameters.lean) proves that every kind (a)
parameter type is inhabited for every registered description, and proves
`registered_uncovered`: for every registered `d`, format, enumeration,
packing, book, adversary and `Q`,

    prob (event fun y : Words Q => ¬ genCovered d hreg fmt e decode book u Q (byteRun u Q [] y))
      ≤ genFactor d * (Q * genReadLimit (cfgOf d)) + J Q

This theorem has no kind (c) hypothesis. It bounds the probability that the
adversary's oracle trace has no collision-free lift on which every charged
stage avoids its bad event. It is the random-oracle half of the reduction.

[Numbers.lean](Discharge/Numbers.lean) bounds `genError` for every
registered description with at most 63 field draws per stage and at most
31 OOD points:

    genError d Q k L ≤ (1 + 2^-95) * (Q * B + k * (stageCount d * B +
      verifierCalls d * rowCost copy)) + J L

where `B` is any bound on `ErrorBound (cfgOf d)` (registration gives
`B = 2^-128`) and `stageCount d = 1 + 2(n-1) + (f-1)`. The OOD condition
is 31 rather than 63 because the circle draws inflate by `1 + 2^-100` each,
against `1 + 2^-101` for the field draws. With the same conditions,
`registered_uncovered_le` gives

    prob (event fun y : Words Q => ¬ genCovered d hreg fmt e decode book u Q (byteRun u Q [] y))
      ≤ (1 + 2^-95) * (Q * 2^-128) + J Q

## Restoration for decoded rules

[Prover.lean](Discharge/Prover.lean) and [Restore.lean](Discharge/Restore.lean)
prove `restore` for a family of submission rules and books, for every
registered description and every masking family `zk` (so for the ordinary,
prefix, interval and runs modes through `verifierZk d` and for declared
placements through `declaredZk a`).

* `constProver T` sends the fields of the transcript `T` on every history, and
  `run_const` proves that its run on any coins is `T`.
* `mixAt r js jf T T'` takes from `T` the fields absorbed before a challenge of
  stage rank `r` with `js` semantic rounds and `jf` final rounds already sent,
  and the other fields from `T'`. The order is that of the Rust verifier: base
  and mask with the first root in the seed, helpers with the second root in
  the θ row, the mask total before η, semantic round `j` before masked
  challenge `j`, claims and endpoints before the affine batch, the inactive
  claim before κ, the first fold polynomial before α₀, the folded oracle and
  second fold polynomial before α₁, the final polynomial before the queries,
  certificate `j` before final challenge `j`.
* `block_local`, `masked_sent`, `masked_truth` and `final_local` prove that
  `strategyOf` of the constant prover at each challenge reads only those
  fields, for every AIR `A`.
* A decoded rule (`decodedSubmit layout sample dec`) designates, for each
  challenge slot (thirteen block stages, `n` masked rounds, `f` final rounds),
  the log entry of that challenge. The answer of that entry supplies the
  slot's coins. The decoder `dec`, applied to the log before the entry and to
  the entry's key, returns a representative submission. The representative
  has the same public input, the same fields absorbed before the challenge
  and the same earlier coins (`Agree`). `bookDec` runs the decoder and
  returns the strategy value of the representative's constant prover.
* `decoded_restoration` proves `GenRestoration` for `decodedSubmit` and
  `bookDec`, for every decoder. No property of the decoder is assumed.

[Closed.lean](Discharge/Closed.lean) composes this with the headline theorem.
`registered_non_interactive_decoded` and its `_verifier` and `_declared`
variants have `transfer` as their only hypothesis outside the model
parameters, `Scope` and the budget. The declared variant needs no
`Declared.Accepted` hypothesis, because `declared_degree a` gives
`MaskDegree (declaredZk a)` for every placement. `fib_decoded` gives
`< 1/2^133` and `pay2_decoded` gives `< 1/2^133`, for one submission with
no other reads.

## Trace transfer

For a decoded rule, `transfer` requires that on a clean lift of a trace
with `E t`, there is a submission such that

1. at every challenge slot the log holds the challenge entry, its answer gives
   the submission's coins, and the decoder reads from the log before the entry
   a representative that agrees with the submission;
2. the Merkle roots are absorbed at copy, θ and the second fold, and the
   opened leaves are in the log (`GenPaths`);
3. the IOP decision accepts and the straight-line extractor gets no valid
   witness.

[Reader.lean](Discharge/Reader.lean) defines `Rust.dec` for both seed
formats. A key supplies the current payload. The reader follows its
predecessors in the prior log and takes the designated coordinate from
each earlier round. The copy and equality stages each have one grouped
sample. The record at OOD supplies the opening claims. The record at κ
supplies the inactive claim, including when the weights are disabled.
`full` completes the three trees from the prefixes at root absorption.

[Extract.lean](Discharge/Extract.lean) defines `Failure` on a byte trace
with fixed AIR identifier and magic. The verifier returns a receipt with
the roots, affine coefficients, two fold challenges and final message.
`verifyInner` discards the receipt. `byteExtract` uses it and the byte log.
By `extract_congr` no other message or coin affects extraction once the
leaves and final message agree. `history_log` accounts for repeated reads.
`lift_tree` identifies every tree reply in both logs by excluding squeeze
requests by length. `recover_eq` then identifies the extractor with the one
in `genWin` on clean lifts with the three absorbed roots.

[ByteBound.lean](Discharge/ByteBound.lean) fixes the event, book, decoder,
layout, packing and scan. Its theorem `transfer` applies
[`accepts_iop`](Discharge/AcceptsIOP.lean), then
[`decoded_positions`](Discharge/Decoded.lean), then `win_of_receipt`.
The first identifies the submitted packet and its authenticated paths.
The second supplies a position for each of the 13 block stages, n masked
rounds and f final rounds. The third identifies the negative extraction
clause using the same receipt.

For `ordinary_bound`, the description, registration proof, scope,
identifier, magic, user and budgets are model parameters. `ScheduleFits`
bounds both the number of calls and the price of every possible request
sequence. The probability uses uniform digest words in the same classical
random-oracle model as the payment theorem. The reduction accounts for
unclean logs in the error term. Callers supply neither log cleanliness
nor a separate verifier implication.

[`visible_agree`](Discharge/VisibleAgree.lean) proves agreement for the
concrete representative. The frame at the current key gives its payload
and commitment prefix. Only earlier replies contribute coins. At a round,
`sem_causal` and the corresponding certificate calculation restore the
polynomial from the initial value, payloads through the current round and
coins strictly before it. `played_positions` carries this invariant over
absorptions, empty rows, initialisation and counter advances.
[`ordered_check`](Discharge/OrderedCheck.lean) uses `ordered_residual`
to give the zero weighted sum in the verifier's first-occurrence order.

The following statements isolate parts of this construction.

| Result | Inputs and conclusion |
|---|---|
| [`accepts_paths`](Discharge/AcceptedPaths.lean) | `Registered` and `Accepts` give the three byte-log openings for every merged key with a query position. The proof uses `canonical_leaves`, `collect_sorted`, `children_spec` and `walk_path`. |
| [`verified_paths`](Discharge/AcceptedPaths.lean) | Matching absorbed roots and query order on a clean lift give `GenPaths` for the completed leaves. |
| [`past_coins`](Discharge/ReadCoins.lean) | Once the earlier frames and their grouped samples are identified, `readTape` agrees on every earlier stage. |
| [`grouped_outside`](Discharge/Outside.lean) | Given the served draws, successful retries give the scheduled circle points in order and pairwise distinct parameters. |
| [`round_value` and `cert_value`](Discharge/RoundValue.lean) | The wire update equals evaluation of the restored polynomial at the challenge, for any semantic degree and for each quadratic certificate step. |
| [`wire_claim`](Discharge/BatchValue.lean) | Horner evaluation down columns followed by the affine batch agrees with affine batching across claims followed by evaluation in κ. |
| [`cert_input`](Discharge/LastClaim.lean) | Given the query scalar, the grouped affine coefficients and the corresponding payloads, the row 49 pair decodes to the IOP certificate input. This uses [`encoded_pair`](Discharge/Encoded.lean) on both G values. |
| [`execution_rows`](Discharge/ExecutionRows.lean) | A successful `checkedRows` gives the semantic read, OOD sampling, opening draws, geometric checks, both scalar comparisons and the certificate loop on the same proof and receipt. |
| [`slot_sample`](Discharge/SlotSample.lean) | For a given answer, `CoinsAt` is equivalent to the coordinate equations in `slotValue`. At each masked and final round the equation uses just the round's coordinate. |
| [`grouped_affine`](Discharge/FieldRows.lean) | For served pairs the sample at column tag j+1 equals affine coin j. The list has one entry per column, including the initial one. |
| [`semantic_endpoint`](Discharge/Endpoint.lean) | Given the payloads and six semantic coin groups from a successful loop, the running sum at the last row equals the terminal of the packet under `coefficientAir (logicalRows reg)`. |
| [`ordered_residual`](Discharge/Residual.lean) | For served query blocks and their grouped coin, the powers of ρ in list order give the left residual, query claim and query weight at each tail coefficient. |
| [`fold_leaves`](Discharge/FoldLeaves.lean) | With absorbed roots and the query order, a successful scan and merged Merkle check on a clean lift determine the opening length and all three leaf inputs per query. |
| [`first_fold`](Discharge/FirstFold.lean) | With these leaf inputs, checked geometry and matching affine coefficients, both fold input identities hold. The difference of the compared values equals the left residual at ρ. The second cubic gives the query claim. |
| [`opening_checks`](Discharge/OpeningChecks.lean) | The comparison and row 49 payload give a zero residual and identify the certificate input with the last claim. |
| [`query_weight`](Discharge/QueryWeight.lean) | For the checked geometry, query order and final coins, the paired product loop evaluates the query polynomial at the final point. |
| [`certificate_check`](Discharge/WeightSum.lean) | With the certificate input, payloads, final coins and ordered geometry, the last running sum condition is equivalent to the wire multiplication using the evaluated dual fold as table weight. |

Earlier in this note, `restore_empty`, `win_empty` and `transfer_empty_iff`
(Obligations.lean) show that both hypotheses can be met by the empty rule,
in which case the conclusion follows from `registered_uncovered` alone.

## Seed formats and mask modes

[ModeData.lean](Discharge/ModeData.lean) instantiates the same verifier loop
and receipt for each seed and mask mode. `unbound_frame` uses the zero
binding byte, public byte count, public slices and C1 root. The bound
variant includes the 32-byte identifier after a one byte.
`ordinary_iff` identifies `modeFailure` for the bound, disabled case
with `Failure`. `builtin_bound` takes the mode from the description.
For prefix, interval and run gates, the code in `result` uses the
registered intervals. Each power enters the matrix at its position
in the final n(dR+1) coefficients. There is no boundary term in this case.

For a decoded declared suffix `declared_bound` takes `Declared.Accepted`.
The boundary sum expands the groups of 16-bit words. The paired case
expands the power in each half of a pair (`pair_power`). Both table and
paired indices use `Declared.index`. [MaskIndex.lean](Discharge/MaskIndex.lean)
proves that the positions fit the coefficient domain. At each coefficient
`mask_at` identifies the reindexed weight with the sum over assigned
powers. `declared_boundary` reads the bit at the coefficient index.
`payment_bound` uses `Payment.compact_registered` and specialises the
single-submission inequality to the compact v2 suffix in either seed
format. [Modes.lean](Discharge/Modes.lean) derives all three bounds from
`mode_transfer`. [ModeTable.lean](Discharge/ModeTable.lean) proves the
table and certificate identities for each layout. The constant coefficient
is the inactive weight, and the power at the mask slot is κ^(1+nOpen).
`mask_matrix` sums the terms with a given pair of low digits against the
equality table. `matrix_dot` proves that this sum after both folds equals
the cube evaluation at the final point.

### Payment events

| Statement | Failure event |
|---|---|
| `Rust.payment_bound` | An accepted public input and proof on this byte trace have no valid extracted AIR witness for the registered payment v2 relation. |
| [`starkFailure_le_nk`](../../../nkmodel/GameNK.lean#L207) | Some settled spend q has no offer i and witness w with both `authorised s q i` and `extracted s i w`. |

The AIR statement covers verifier acceptance without a settlement step
and uses a fixed magic, seed format and registered description. It gives
a bound on failed AIR extraction under `ScheduleFits`.
The pinned theorem gives the probability bound for authorised payment
extraction under the campaign law, the schedule budget and `hAuth`, with
the verifier reduction proved for its fixed reader. It concerns spends
in that execution. The AIR relation alone gives no authorisation or
settlement conclusion.

## Instances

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

[Instances.lean](Discharge/Instances.lean), with one submission and no other
adversary reads (`Q = 0`, `k = 1`, `L ≤ verifierCalls d`):

| Description | `maxFieldCount` | OOD points | `stageCount` | `verifierCalls` | copy price | bound on `genError d 0 1 L` |
|---|---:|---:|---:|---:|---|---|
| Fibonacci `(10,13,21)` | 10 | 2 | 24 | 1,623 | 0 (no links) | `< 2^-133` |
| payment v2 | 58 | 3 | 24 | 1,369 | `≤ 2^-270` | `< 2^-133` |

[FibonacciPrice.lean](Discharge/FibonacciPrice.lean) bounds the Fibonacci
error on a fresh tape by 0.8 · 2⁻¹³³. Payment uses `current_bound`, below
0.701 · 2⁻¹³³. In both cases `repeated_eq` groups the extra rounds by
their individual prices. [One submission](Discharge/PER-PROOF.md) gives
the exact registration comparison and the difference between natural
counts and the fixed-width AIR fields.

`fib_single` and `pay2_single` apply the headline theorem with these
bounds; they keep `restore` and `transfer` as hypotheses. `fib_decoded`
and `pay2_decoded` (Closed.lean) keep only `transfer`. `fib_uncovered`
is the instance of `registered_uncovered` and has neither.

The registered chain is `Fixtures.Chain.d`. The evaluator example
`chainDesc` in Bytecode/Instances.lean has a different column layout.

## Compiles

All compiles ran on BUILD_HOST with the recipe of `bytecode-check.sh`: one
`lake env lean -j1 -M7000 -DElab.async=false` per file under `timeout 900`
in its own `systemd-run --user --scope -p MemoryHigh=6G -p MemoryMax=8G
-p MemorySwapMax=0`, one at a time, each started only with at least 10 GiB
available. Lean 4.36.0-rc2, Aeneas Lean backend `0d21a9ec`, Mathlib
`9d581dff`. The workspace held the `lean436`, `lean436/Priv`,
`bchlink/vendor` and `starkgen` sources of this branch and an empty object
directory. Compiled ArkLib and CompPoly objects were read from the earlier
bytecode workspace through the search path, and only where the module's key
(SHA-256 of its source and the keys of its imports) matched; every other
module, including all of `Sound`, `P4` to `P10` and `StarkGen`, was compiled
in the new object directory. A first attempt that also read `Sound` and
`P7` objects from that workspace stopped at `Sound/Copy` and `P7/Air`
(exit 1, `object file … does not exist`): Lean resolves a top-level package
in the first search-path root containing its directory, so one package
cannot be split across two roots.

[runs.tsv](Discharge/runs.tsv) has one row per invocation (target, exit
status, elapsed seconds, peak RSS KiB, swaps, source SHA-256): 322 rows,
1163.88 s summed, peak 5,255,524 KiB (`Bytecode/PaymentRegistered.lean`),
zero swaps, no timeouts. The snapshot closure of `Soundness.lean` (291
invocations) ran in 826 s wall time. The four snapshot files compiled
unchanged with exit 0:

| Target | Exit | Wall s | Peak RSS KiB | Swaps |
|---|---:|---:|---:|---:|
| `FiatShamir/Grammar.lean` | 0 | 5.76 | 3,274,164 | 0 |
| `FiatShamir/Schedule.lean` | 0 | 6.72 | 3,881,604 | 0 |
| `FiatShamir/Restoration.lean` | 0 | 3.94 | 3,872,104 | 0 |
| `FiatShamir/Soundness.lean` | 0 | 3.31 | 3,886,684 | 0 |
| `Discharge/Parameters.lean` | 0 | 1.93 | 3,886,084 | 0 |
| `Discharge/Obligations.lean` | 0 | 2.18 | 3,882,940 | 0 |
| `Discharge/Numbers.lean` | 0 | 2.34 | 3,888,528 | 0 |
| `Discharge/Instances.lean` | 0 | 2.52 | 3,900,164 | 0 |

The rows with exit 1 for `Numbers.lean` (an OOD condition of 63 that made
the inflation inequality false) and `Instances.lean` (notation and
recursion-depth errors) are development edits. [axioms.tsv](Discharge/axioms.tsv)
holds the 62 `#print axioms` results of the eight files above; each is
`propext, Classical.choice, Quot.sound`.

### Compiles for Prover.lean, Restore.lean and Closed.lean

All ran on BUILD_HOST with the recipe above, one file at a time, each under
`timeout 900` in a scope with MemoryHigh 6G, MemoryMax 8G and no swap, in a
new object directory that reused only the ArkLib and CompPoly objects.
[runs-restore.tsv](Discharge/runs-restore.tsv) has one row per compile
(target, exit status, wall seconds, peak RSS in KiB, swaps, source SHA-256):
324 rows, 1292.68 s in total, peak 5,252,904 KiB, no swaps. The five rows
with exit status 1 are the failed attempts at Restore.lean and Closed.lean
before the final versions; one row is a diagnostic file `Scratch.lean` that is
not committed. The final Prover.lean, Restore.lean and Closed.lean compile
with exit status 0. The fifteen `#print axioms` results for these files are
appended to [axioms.tsv](Discharge/axioms.tsv); all are
`[propext, Classical.choice, Quot.sound]` or `[propext]`.

## Ordinary AIR-bound acceptance

The byte event `E` pairs acceptance on a byte trace with failure to
extract a valid witness. [Acceptance.lean](Discharge/Acceptance.lean) defines
`Rust.Accepts d airId magic pub proof trace` for ordinary mode. For a
registered scoped description with disabled masking, the verifier must
complete the calls below with the hash lookup in the trace. The opening
and semantic checks run on the same proof bytes. The reference is
`crates/solmath-stark/src` at `d13ac37aa2b`. Lean models the successful
branch with mathematical field operations and collapses failure to
`none`. Allocation and diagnostic output are outside the predicate.
The correspondence table is for subsequent Charon/Aeneas refinement.

| Step of `verify_inner` | Rust file and function | Lean |
| --- | --- | --- |
| layout and canonical words | `verify.rs` `parse_and_scan`, `scan_words_canonical` | `layout`, `parseAndScan`, `scanWordsCanonical` |
| seed with public input and C1 root | `semantic.rs` `seed` | `seed`, `seed_frame` |
| semantic rows, challenges, running sum | `semantic.rs` `read_semantic`, `read_row`, `parse_record` | `readSemantic`, `readRow`, `parseRecord`, `record_frame`, `roundEval` |
| constraint evaluation at the claims | `evaluator.rs` `ConstraintEvaluator::evaluate` | `evaluate`, `checkPublics`, `termEnv` and `result` from the `airOf` terminal |
| out-of-domain points from the claims record | `transcript.rs` `sample_ood` | `sampleOOD`, `drawOOD`, `circlePoint` |
| opening transcript initialisation | `transcript.rs` `Transcript::new` | `Rust.newInput`, `Rust.tNew` |
| row absorption | `transcript.rs` `Transcript::absorb` | `Rust.absorbInput`, `Rust.tAbsorb`; `absorb_prev`, `absorb_row`, `absorb_length`, `absorb_openFramed` |
| scalar draws | `transcript.rs` `block`, `scalar_f`, `scalar_g` | `scalarF`, `scalarG`, `ordinarySampleF`, `ordinarySampleG` |
| affine batch, query indices | `transcript.rs` `sample_affine_g`, `queries` | `sampleAffineG`, `queries`, `queryLoop`, `scanBlock` |
| batched claim | `verify.rs` `batch_claim` | `batchClaim` |
| fold geometry, projections | `fold.rs` `checked_geometry`, `projected`; `weights.rs` `powers_f` | `checkedGeometry`, `projected`, `powersF` |
| first fold consistency | `fold.rs` `joint_base_g`, `line_sums_and_cubic_g`, `finish_relation_round_g` | `jointBaseG`, `lineSumsAndCubicG`, `finishRelationRoundG` |
| final sumcheck | `fold.rs` `final_rounds_g`, `equality_tables`, `final_message_at_g` | `finalRoundsG`, `equalityTables`, `finalMessageAtG` |
| final relation weights | `weights.rs` `PointWeights::new`, `at_table_g`; `fold.rs` `query_weight_mle_pairs` | `pointWeights`, `atTableG`, `queryWeightMlePairs` |
| Merkle openings of the three trees | `merkle.rs` `merged_merkle`, `walk_tree` | `mergedMerkle`, `walkTree`, `parentLevel`, `mergeLeaves` |
| verifier | `verify.rs` `verify_inner` | `verifyInner`, `Accepts` |

Verifier conventions

1. The claims at the opening points are absorbed before the out-of-domain
   draw: `sample_ood` takes the claims record.
2. The inactive claim (`boundary`) is absorbed before κ.
3. The opening phase is one transcript of rows 30 to 35 (affine batch, κ,
   α₀, α₁, queries, ρ), then `Transcript::resume` at the stored opening state
   for the final sumcheck, whose first row is `ROW_CLAIMS`. The interactive
   model draws ρ (`residual`) and the final-batch scalar λ as separate stages;
   the Rust verifier batches the query residuals with the powers of ρ and the
   two final claims with λ.
4. The Rust verifier checks the first fold through `line_sums_and_cubic_g`
   (`lhs1 = rhs1`) and the final relation as `f_at · combined = current`.
   `wire_decision` proves `IOP.Accept` by combining `opening_checks`,
   `packet_accept_iff` and `mode_certificate`.

5. S1 requires a mask slot even in ordinary mode. Disabled weights give
   zero functionals. The verifier reads the total, extra claim set and
   40-byte boundary in this mode. The caller supplies the eight magic
   bytes separately because `Description` omits them.
6. `Hash` is partial. Missing replies stop the run. The field decoder
   reduces a digest modulo p⁵ and reads five base-p digits in increasing
   order. The payment functions `readF` and `readG` decode proof words.
   `point_parameter` recovers the parameter from a successful OOD point.
7. Queries retain first-occurrence order. Rust tests for completion before
   processing each word. If word eight fills the sample and another block
   is available, the verifier reads and advances that block before stopping.
   The OOD advance includes the accepted counters in draw order.

8. `checkedGeometry` uses the exponent formula in `domain.rs`. The fold
   arithmetic combines both halves of G and expands the XOR weight products.
   `both_folds` applies the payment lemma `fourth` twice. Given the starting
   claim, the two reconstructed polynomials have the required fold inputs.
9. Merkle verification sorts by the fibre index and the position in the
   proof. Folded indices drop two bits after sorting. Duplicate indices
   require equal hashes. Each tree has the full depth and zero padding.
   `mergedMerkle` checks C1 and C2 separately with equal slot lengths
   against the same trace. Rust interleaves their calls. A proof about
   scheduling verifier calls must account for that interleaving.

### Predecessor chains

[Predecessors.lean](Discharge/Predecessors.lean) defines `Edge` for
semantic and opening absorptions, opening initialisation and advances
(including the OOD counters). For a registered scoped description,
`edge_prev` identifies the previous digest both as the parser's predecessor
and as a reference of the current key. `ToSeed` records the calls on a
path to a seed anywhere in the completed log. On a clean log,
`readBack_eq` recovers the exact cells, including their prior logs and
answers, from the log before the current call and the current key.
`chain_unique` gives equality of any two recorded paths. The reader calls
`P5.Predecessor.ancestors` with the prior log length plus one.
`linked_length` derives this limit from `beforeCall`, so the reader needs
no fixed payment length. An arbitrary oracle request can reference a
digest without a producer. Existence of the recorded path comes from
the verifier's transcript.

### Query order and batching

The comparison uses [Schedule.lean](Schedule.lean) with
[Grammar.position](Grammar.lean), [Rust.packing](Discharge/Packing.lean)
and the Rust sources at `d13ac37aa2b` in `crates/solmath-stark/src`.
The rows below follow `semantic.rs`, `transcript.rs`, `verify.rs` and
`fold.rs`. Indices start at zero except the explicit affine columns.
F reads the digest as eight little-endian u32 words, least significant
word first, reduces modulo p⁵ and takes five base-p digits low first.
G takes two F draws in low, high order. These are the coordinates of
`fieldEnum`, `ordinarySampleF` and `ordinarySampleG`. The comparison concerns
the specified packing. `genEncodable` alone proves only existence.

| Stage | Model order | Rust order | Result |
|---|---|---|---|
| copy | ((F₀,F₁),F₂,F₃) | semantic 0,1,2,3 [1] | same |
| theta | F₀ | 4 [1] | same |
| equality | Fⱼ | 5+j [1] | same |
| mu | F₀ | n+5 [1] | same |
| eta | F₀ | n+6 [1] | same |
| masked | Fⱼ | n+7+j [1] | same |
| OOD | point j, attempt c | 2n+7 [1,j,c], c restarts at 0 | same |
| affine batch | 1 then G from slots 2(j−1)+k | opening 30 [1,j,k], j=1…cols−1, k=0,1 | same |
| kappa | F₀ | 31 [1] | same |
| fold₀ | G from F₀,F₁ | 32 [1,0] then [1,1] | same |
| fold₁ | G from F₀,F₁ | 33 [1,0] then [1,1] | same |
| queries | 8b+i, first occurrences | 34 [1] per block b, words i=0…7 | corrected |
| residual | F₀ | 35 [1] | same |
| final batch | F₀ | 49 [1] | same |
| final rounds | Fⱼ | 50+j [1] | same |

OOD uses the first eligible parameter per point within the attempt budget.
Rust checks distinct points after sampling, then advances once with
[2,c₀,…] in point order. This guard may reject a draw. It does not reorder
or resample points. `extension_pair` and `affine_pair` identify the two
limbs for the folds and each affine coefficient.
[Attempts.lean](Discharge/Attempts.lean) proves the slot identity
`ood_slot`, the generic retry comparison `retry_spec`, the concrete
decoder equation `circle_draw` and the field packing formula `field_draws`
for every count.

[ScanOrder.lean](Discharge/ScanOrder.lean) proves `scan_read` for the
four bytes at offset 4i. The old index b+B·i and the corrected index
8b+i agree for every word exactly when B=1 for positive block counts.
`fib_scan` preserves the regression for Fibonacci (10,13,21), with B=8
and 64 draws. Swapping raw positions 0 and 3 leaves the old sample set
unchanged on distinct labels but changes the byte sample. `fib_order`
also separates two residual checks on one set at ρ=0.

[QueryLoop.lean](Discharge/QueryLoop.lean) proves `loop_eq` by block and
word induction. Each duplicate consumes one draw. The first q distinct
low-bit labels stay in arrival order. A short list fails the length guard
(`loop_complete`). At an eighth-word boundary Rust reads and advances
another block if available before testing the stop condition. `Served`
compares exactly the executed block replies. `served_tape` constructs
such a tape from the partial oracle. `grouped_indices` identifies the
successful list with `IOP.index` when those replies come from the grouped
answer. The line number is 4·parent+lane. `query_served` identifies the executed
replies in the lifted log.

The query coin now pairs its set with a permutation of its enumeration.
`IOP.order` applies that permutation. `book_indices` identifies the indices after prefix extension. The decision
and the decoded book both use `IOP.index` through the residual, query claim and final weights
in [AirModel.lean](../AirModel.lean) and [StrategyDefs.lean](../StrategyDefs.lean).
`ordered_charge` projects the set for the hit test. The pinned interactive
game fixes the identity permutation. `count_fixed` extends its row events
over the permutation factor before counting.

[Ordered.lean](Discharge/Ordered.lean) proves `ordered_checks` and
`split_final` for the recorded tests outside cancellation. The two
residual polynomials and linear final test already cost 2(q−1)a and a,
respectively, where a=ceil(2²⁵⁶/p⁵)/2²⁵⁶. The total is 41a at q=21 before
inflation. This accounting uses the same order in both tests and the book.

### Bound comparison

For N possible labels the point bound changes from 1/C(N,q) per set
to 1/(C(N,q)·q!) per ordered sample by `scan_densityN`. The product
with the corresponding cardinality is 1 in both cases. Rejection mass
is included without conditioning. The set charge, `genFactor`,
`genReadLimit`, `genAllowance`, J and `genError` are unchanged for all
budgets. For both instances the largest row cost is exactly
C(25487,21)/C(2097152,21). [ordered_bounds.py](Discharge/ordered_bounds.py)
evaluates the rational expressions before rounding, with Q=0, k=1 and
L set to the full verifier budget.

| Description | L | Old and new genFactor − 1 | Old and new genReadLimit | Old and new genError |
|---|---:|---:|---:|---:|
| Fibonacci (10,13,21) | 1623 | 3.94427160307974e−30 | 5.95565006160177e−41 | 7.30112211195787e−41 |
| Payment v2 | 1369 | 2.28767752978625e−29 | 5.95565006160177e−41 | 8.87636988900777e−41 |

## Coordinates and indexing

The successful path of `verify_inner` at `d13ac37aa2b` was compared
with the byte functions in Discharge and the IOP decision. The table
covers 32 comparisons. Three rows change the correspondence with the
IOP. The other 29 use the same indexing, including the first-occurrence
query order at `b8a6075c849`. This is a source comparison. The Lean
results below identify the equations used in the transport.

| # | Rust location | Rust convention and Lean counterpart |
|---:|---|---|
| 1 | layout.rs, verify.rs | Eight magic bytes, variant, seven zeros. Semantic data at byte 16, then OOD, boundary, fold 0, folded root, fold 1, final message, openings, three slots, certificates and hints as in `layout`. |
| 2 | field.rs, fold.rs | Little-endian 32-bit words, five limbs per F, low then high F per G. `readF`, `readG`, `encodeG` use offsets 20i+4j and 40i+20h+4j. |
| 3 | semantic.rs, interface.rs | Seed domain, binding byte, optional identifier, little-endian byte count, consecutive public slices and C1 root as in `seedPrefix`. |
| 4 | air.rs, eval.rs | Small publics precede extensions. Bit and scalar p use 4p. Extension p starts at 4s+20(p−s) for s small publics, as in `publicValue`, `publicBit` and `pubsOk`. |
| 5 | semantic.rs, layout.rs | C1 at 0, C2 at 32+5·4+5, total on row n+6, first round n+7, claims 2n+7. `semShape` and `readSemantic` count five bytes per record header. |
| 6 | eval.rs | `chOf` numbers two λ,χ pairs at 0–3, θ at 4, ζ at 5 through n+4, μ and η at n+5 and n+6. |
| 7 | semantic.rs | Each round has c₀ then c₂ through c_d. `roundEval` restores c₁ from the running sum. Challenges enter α in round order. |
| 8 | eval.rs | Opening-major claims at o·cols+j. `ldcol` and `ldcols` read one column or consecutive columns, `ldchs` consecutive challenges. |
| 9 | eval.rs, sparse.rs | `selprodAt` and `eqRow` use the high bit first. Groups split a row into block and low offset. `runGate` uses half-open intervals in logical order. |
| 10 | eval.rs | `pack4` uses powers 0–3 of X. LANES reads the selected sources before writing. DOTS writes the scalar products then the optional source sum in `step`. |
| 11 | poseidon.rs | `pos2Out` packs consecutive groups 4g through 4g+3 for g below 6 and puts the auxiliary residual at 6. Selectors group as 0, (1,9,10), (2–5), (6–8). |
| 12 | logup.rs | `logupOut` uses increasing window lanes from λ¹, producers before consumers, then repetition order. `registered_logup` compares expanded runs. |
| 13 | eval.rs | `combine` assigns θ⁰ to the first emitted lane. The S9 suffix uses h₁, (1−act)h₁, h₂, (1−act)h₂ in μ powers 1–4. `helperTerm` reads the sources before the suffix. |
| 14 | points.rs | `openPt` uses α₀ as the high bit. Next carries from the low end. XOR bit k changes coordinate n−1−k. |
| 15 | weights.rs | **Corrected.** `coefficientAir` reads all ordinary slots at the logical row of the coefficient. `openingTerm` uses τ₀, τ₁ then bit 2τ[2+i/2]+i%2. Shared XOR terms reuse unchanged factors. |
| 16 | masking.rs | **Corrected.** The same change applies to mask and inactive weights. The dual folds take slots j%4 and (j/4)%4, followed by equality index j/16. |
| 17 | masking.rs | PREFIX, INTERVAL and ACTIVE_RUNS use j=2ⁿ−nw+iw+l, w=dR+1, and zero boundary. `maskIndex` maps j to logical order once. Disabled weights are zero. |
| 18 | masking.rs, declared.rs | `Declared.index` reads table entry iw+l or slot l%(w/2) in block b+l/(w/2). `boundaryBit` selects dictionary word groups[j/16], bit j%16. |
| 19 | verify.rs, weights.rs | `combined` starts with the boundary at κ⁰, openings at κ¹, mask at κ^(1+nOpen), then OOD. Only column maskCol of the extra set enters `terminal`. |
| 20 | transcript.rs, weights.rs | `pointWeights` uses OOD draw order. Digit 0 is (1,y,x,xy), later pairs start with the first double of x. `coefficientAir` leaves these basis slots fixed. |
| 21 | verify.rs, fold.rs | `word`, `cw` and `colValue` use base, C2 helpers, C1 mask. Column 0 has coefficient 1, column j>0 uses drawn pair j−1. |
| 22 | transcript.rs, domain.rs | `line_index` is u=4·parent+lane. `fibreExp` uses the bit reversal of u at depth L−2, L=n+logBlowup. The sorted order is confined to authentication. |
| 23 | merkle.rs | `leafInput` uses hex tags 1071, 10f1, 1072. Four point-major values per tree, with the two 32-byte salts after C2 and the third after the four folded G values. |
| 24 | merkle.rs | `mergedKeys` sorts 256u+i before shifting u right two bits for the folded tree. `mergeLeaves` compares duplicate digests. |
| 25 | merkle.rs | `parentLevel` consumes missing siblings by ascending position per level, low bit first, even child on the left. Prefix 5202 in hex. `walkTree` checks zero padding. |
| 26 | merkle.rs | `pathBits` reads from root to leaf, high bit first. All three heights are L−2, including the two leading zeros for u/4. |
| 27 | fold.rs | **Corrected.** `leafLayout` receives u and lane s for C1 and C2. The wire contains raw values. `invCircle` expects the polynomial numerator at t(u,s). |
| 28 | fold.rs | `checkedGeometry` uses inverses in order cx, cy, lx, ly, z with lx from 4·parent, ly from 4·parent+3 and z=2lx²−1. |
| 29 | fold.rs | `channels4` pairs lanes 0,1 and 2,3 with differences 0−1 and 3−2. `projected` stores channel k at kq+i and scales by ρⁱ/4 times 1, 1/y, 1/x, 1/(xy). |
| 30 | fold.rs | `lineSumsAndCubicG` reads halves 2s+h. The right side selects s=u%4. Both differences use their own inverse, channels 2 and 3 also use 1/z. |
| 31 | fold.rs, weights.rs | `foldRound` reads 0,1,2,3,5,6 and restores c₄=claim/4−c₀. Primal powers run 0,1,2,3. `dual` uses 0,3,2,1 in each digit, first a then b, dividing by 16 overall. |
| 32 | verify.rs, fold.rs | Row 49 contains claim then query sum. `finalRoundsG` reads c₀,c₂ on rows 50+i. `equalityTables` pairs r[2i] low with r[2i+1] high. `Cube.evaluate` eliminates adjacent entries first. `queryWeightMlePairs` starts at double(z). |

### Model corrections

Let P(j) be `logicalIndex d j`. The columns of the decoded witness
at logical row r come from coefficient P⁻¹(r). The constraint program
and the registered relation still use logical rows. In [Reindex.lean](Reindex.lean)
the transport of the semantic sum uses a change of variables in each
opening dot product. The copy layout reads the same logical trace.

| Row | Description | Previous value | Corrected value | Bound term |
|---:|---|---|---|---|
| 15 | Payment v2, τ=[3,4,2,0,1] | Current opening at row j, contribution 0 in the test below | Row P(j), P(1)=64, contribution 1/16 | None |
| 16 | Compact payment v2, first paired block 4 at coefficient 64 | Mask and boundary looked up at j, first mask power at 1 | Lookup at P(j), first mask power at 64 | None |
| 27 | Fibonacci (10,13,21) and payment v2 | C1 and C2 decoders received bytes and lane only | Also supply u and multiply by (1+t(u,s)²)^512 for n=10. Folded values stay raw | None |

Each row preserves the configuration, stage counts and oracle calls.
The old and new values of the bound terms are in [Bound comparison](#bound-comparison).

### Opening coordinates at accepts_iop

[Digits.lean](Discharge/Digits.lean) gives the registered, scoped
`Payment.paymentV2` description with disabled mask weights and
τ = [3,4,2,0,1]. Its first coefficient after the constant is logical
row 64. Set α to the Boolean point of row 64, fold challenges to 1 and 0,
the six final coordinates to zero and κ to one. The current opening alone
contributes 1/16 on the wire. At the same tail vertex `air_fold` gives
zero for AIR slot zero, since row 64 would have tail index 4. This is
the coefficient of κ in the combined weight. The inactive term has degree
zero and later slots begin at degree two. The query contribution is
independent of κ for fixed inputs. `payment_digit_order` compares these
terms, without asserting acceptance of any proof.

[Coordinates.lean](Discharge/Coordinates.lean) proves `direct_coordinates`.
The necessary and sufficient rule for direct identification of all
coefficient and row indices is τ[i]=i for all i<n/2, by testing index
4^i for each i. The permutation checks in `shapeOk` allow other orders.
`fib_coordinates` proves direct identification for Fibonacci (10,13,21).
[Vertex.lean](Discharge/Vertex.lean) uses the inverse row permutation
at Boolean points. In the same example the corrected fold and the wire
both give 1/16.

The pinned payment uses `booleanRows` in P8/Boolean.lean and
`v2ScaledLayout` in GeomDec/ScaledLayout.lean. The general
[leaf decoder](Discharge/LeafLayout.lean) uses the variable fibre,
lane and row count. After decoding, the factor cancels the denominator
in `invCircle`. The extractor scans in increasing fibre number and
returns logical rows.

### Endpoint and fold compile receipts

The Lean source revision is `05dfa9e2f82235344527383b2298df9c2ff0ba41`.
The verifier reference is `d13ac37aa2b`.
[runs-endpoint.tsv](Discharge/runs-endpoint.tsv) records target, exit
status, wall seconds, peak RSS in KiB, swaps and source SHA-256.
For each of 290 targets the last invocation exited 0 and its hash matched
the source. These invocations took 828.67 s in total, with a peak of
4,546,728 KiB in P6/Noise.lean. The 21 new files took 90.06 s in their
final invocations, peak 3,835,996 KiB in CertificateRows.lean. All 50
`#print axioms` results in [axioms-endpoint.tsv](Discharge/axioms-endpoint.tsv)
use only `propext`, `Classical.choice` and `Quot.sound` or a subset.

Each focused invocation on BUILD_HOST ran separately under
`timeout 900 lake env lean -j1 -M7000 -DElab.async=false` with
`MemoryHigh=6G`, `MemoryMax=8G` and `MemorySwapMax=0`. All 314 invocations
took 947.00 s in total, with zero swaps and zero wall timeouts.
There were 20 exits with code 1. In FibreGeometry, elaboration reached
the heartbeat limit while matching the inverse list. We kept the list
from the row and rewrote lane 3 before lane 0. In ExecutionRows,
simplification of the entire loop reached the step limit. We used
`Option.bind_eq_some_iff` on each successive read. The other edits
corrected types, induction steps and rewrites.

### Coordinate, byte and mask compile receipts

The source revision is `653c18f1d77b44e35393cffe13023a80b7982650`.
The last row of [runs-coordinates.tsv](Discharge/runs-coordinates.tsv)
for each of 362 targets has exit 0 and matches its source SHA-256.
The columns are target, exit status, elapsed seconds, peak RSS in KiB,
swaps and SHA-256. Those rows total 1533.85 s. The peak was 5,253,952 KiB
in PaymentRegistered.lean. The 30 changed Lean files took 93.49 s in
their final invocations, peak 3,924,660 KiB in MaskIndex.lean. The 130
results in [axioms-coordinates.tsv](Discharge/axioms-coordinates.tsv)
cover those files plus Soundness, Closed and Instances. All use only
`propext`, `Classical.choice` and `Quot.sound` or a subset.

The focused runs used the toolchain and BUILD_HOST scope above, one
`timeout 900 lake env lean -j1 -M7000 -DElab.async=false` invocation
at a time. Only matching ArkLib and CompPoly dependencies were reused
from the object cache. All 410 invocations together took 1719.84 s,
with zero swaps and zero wall timeouts. There were 23 exits with code 1.
The first ZK/Uniform invocation required the Compat source. In Merge,
case analysis on a concrete digest exhausted elaboration heartbeats.
`singleton_child` now generalises the digest and projects the product
equality. In Acceptance and Extract, elaboration reached its heartbeat
limit after type mismatches in the trace and geometry. The replacements
specify the byte list and IOP geometry and use the symbolic support
equality. The other edits corrected type, induction and rewrite errors.

### Ordered query compile receipts

The final source revision is `3524dd16365b5ab6744c019960f8743102b28a07`.
[runs-ordered.tsv](Discharge/runs-ordered.tsv) records each target,
exit code, wall seconds, peak RSS in KiB, swaps and source SHA-256.
The last row for each of 341 targets matches the revision and has exit 0.
Those rows total 1102.85 s, peak 5,255,732 KiB in PaymentRegistered.lean.
[axioms-ordered.tsv](Discharge/axioms-ordered.tsv) records 208 results.
Each uses only `propext`, `Classical.choice` and `Quot.sound` or a subset.
The checks used the toolchain above on BUILD_HOST with one
`timeout 900 lake env lean -j1 -M7000 -DElab.async=false` at a time
in separate scopes with MemoryHigh 6G, MemoryMax 8G and MemorySwapMax 0.

All 385 invocations total 1288.58 s with zero swaps and no timeouts.
Of these, 353 exited 0 and 28 development edits exited 1. The main
elaboration costs were expanding the product charge, unpacking the
dependent query slot and reducing a concrete finite enumeration during
the V2 inclusion. The replacements use `ordered_charge`, `pack_one`,
`unexplained_row` and `false_row`. The last two obtain the charged row
before specialising to V2.

Four OOD proof attempts were stopped manually as RSS grew (exit 143,
peak 6,733,872 KiB). Direct induction over the concrete retry loop and
specialisation of the retry comparison both expanded large concrete
terms. The replacement factors the loop in Draws.lean as `retry` and
keeps the induction generic in `retry_spec`, with `circle_draw` proved
separately. Attempts.lean then exited 0 in 2.84 s at 3,849,808 KiB.

### Compiles for Transcript.lean

Same recipe on BUILD_HOST in a new object directory:
[runs-accept.tsv](Discharge/runs-accept.tsv) has 45 rows, 69.03 s in total,
peak 3,291,672 KiB, no swaps. The one row with exit status 1 is the first
attempt at Transcript.lean; the final version exits 0. The four
`#print axioms` results are appended to [axioms.tsv](Discharge/axioms.tsv).

### Ordinary acceptance compile receipts

The final ten rows of [runs-ordinary.tsv](Discharge/runs-ordinary.tsv)
are the closure of the ten changed Lean files at
`5c47bab32049707fb35f3b0747e3b24efc8d5e1c`. Each source SHA-256 matches
that revision. All ten exited 0, with 16.78 s summed wall time, peak
3,870,224 KiB in ScanOrder.lean and zero swaps. The 44 results in
[axioms-ordinary.tsv](Discharge/axioms-ordinary.tsv) use only `propext`,
`Classical.choice` and `Quot.sound` or a subset.

The run used the toolchain and scope above on BUILD_HOST, one
`timeout 900 lake env lean -j1 -M7000 -DElab.async=false` invocation
per file with its own target and output path. The workspace reused
matching ArkLib and CompPoly objects. The full record of focused
compiles has 224 rows with target, exit code, wall seconds, peak RSS
in KiB, swaps and source SHA-256. Total time was 617.75 s, peak
4,556,472 KiB in P6/Noise.lean, no swaps and no timeouts.

Ten development invocations exited 1. In Predecessors.lean a broad
congruence step in `digest_suffix` exhausted elaboration heartbeats.
The proof now uses `congrArg` on `finFunctionFinEquiv`. The other edits corrected
local type and rewrite errors in ProofBytes, Draws, Semantic, Acceptance,
Ordered and ScanOrder. The scan comparison uses the symbolic
`collect_fresh` lemma instead of reducing the 64 recursive steps.

### Ordinary table, transcript and decision

[table_weight](Discharge/TableWeight.lean) evaluates the folded polynomial
at the final sumcheck point. The proof uses the logical row permutation
for openings and the scaled circle basis for the outside points. The
disabled mask occupies its slot in the powers of κ. `ordinary_certificate`
combines this equality with the ordered query weights and the equality
table for the final message.

[served_digest](Discharge/LocateValue.lean) uses uniqueness of the byte
input at a proposed coordinate to handle repeated reads. The copy
coordinates belong to the seed, the equality coordinates to semantic row
five, and the query blocks to opening row 34. [sem_draw](Discharge/SemanticRoute.lean)
and [query_draw](Discharge/LoopChain.lean) follow the successive advances.
[frame_sizes](Discharge/FrameSizes.lean) identifies the root and the
following round in the same 272-byte absorption. [semantic_rows](Discharge/SemanticRows.lean)
computes the offset of the second root from the four empty records.

[accepts_iop](Discharge/AcceptsIOP.lean) takes ordinary byte acceptance, a
clean lift and scope. It produces a receipt, three completed Merkle paths,
and the IOP decision on the messages read from the proof. Its
[Played](Discharge/Played.lean) conclusion retains the actual states,
payloads and draws for the prefix decoder.

### Focused Lean receipts for the ordinary decision

Each row in the run files identifies the target, exit status, wall seconds,
peak RSS in KiB, swaps and source SHA-256. On BUILD_HOST each invocation
used `timeout 900 lake env lean -j1 -M7000 -DElab.async=false` in a
separate scope with `MemoryHigh=6G`, `MemoryMax=8G` and `MemorySwapMax=0`.
All final invocations exited 0. The totals for the changed files below
use the last invocation of each file. All invocations recorded zero swaps
and no wall timeouts. The axiom outputs use subsets of `propext`,
`Classical.choice` and `Quot.sound`.

| Source revision | Runs | Changed files | Seconds | Peak KiB | Axiom outputs |
|---|---|---:|---:|---:|---:|
| `436c1ab0a8641540726515f6febf54079520a5de` | [table](Discharge/runs-table.tsv) | 6 | 16.57 | 3704208 | [15](Discharge/axioms-table.tsv) |
| `9ab8afdd7aaf8901d889064f93f3b06d5fe8a159` | [routes](Discharge/runs-routes.tsv) | 20 | 38.23 | 3687760 | [92](Discharge/axioms-routes.tsv) |
| `6678cb94e2adf582bc54e41683980233d8f151ce` | [decision](Discharge/runs-iop.tsv) | 4 | 13.71 | 3735024 | [6](Discharge/axioms-iop.tsv) |

With imports and development attempts, the table took 715.42 s in 304
invocations, peak 4367092 KiB. Ten exited 1. The first dependency checks
in Sound/Copy and P7/Air used a partial cache. Building their local imports
in dependency order resolved those failures. The remaining changes
corrected elaboration and rewrites. The transcript took 102.99 s in 46
invocations, peak 3687760 KiB, with 22 development exits of 1. Matching
the concrete theta bundle exhausted elaboration heartbeats. Rewriting
its owner before comparing it with the grouped digest avoided reducing
the bundle. The decision took 41.93 s in 15 invocations, peak 3735024 KiB.
The first WireDecision compile exited 0 but failed the axiom check.
Writing the grouped log type explicitly in the section binder removed
the elaboration placeholder. The final source hash is
`70460c513b7d1d36764f77993a37f06dba16bf00ed636e8227ee1f888911cc2d`.

### Decoder, byte bounds and mask modes

The run columns below include imports and development attempts. The last
column links to the declarations checked at each source revision.

| Source revision | Runs | Invocations | Exits of 1 | Seconds | Peak KiB | Axiom outputs |
|---|---|---:|---:|---:|---:|---:|
| `f1e2c7816baef2425700536904d785517dd7a1e9` | [decoder](Discharge/runs-decoder.tsv) | 107 | 6 | 680.33 | 5068360 | [37](Discharge/axioms-decoder.tsv) |
| `290cba7c6ae80e127cad77b86894dfafcb20b966` | [byte bounds](Discharge/runs-bound.tsv) | 3 | 0 | 5.09 | 3728448 | [7](Discharge/axioms-bound.tsv) |
| `8c0acb141853a98f7e17245c0cd361c0193ed8bc` | [mask modes](Discharge/runs-modes.tsv) | 31 | 6 | 100.99 | 3732860 | [39](Discharge/axioms-modes.tsv) |
| `ba4e62b6ac35eb74e3580fcbd393e1e2e8810cef` | [ordered residual](Discharge/runs-decision.tsv) | 4 | 0 | 15.03 | 3732756 | [11](Discharge/axioms-decision.tsv) |
| `8453371453c5773538d4cf6023121af04de14041` | [equality row and dependents](Discharge/runs-final.tsv) | 23 | 0 | 69.87 | 3739764 | [81](Discharge/axioms-final.tsv) |

The decoder fixes made the slot notation local to its users, supplied
the description in the challenge type and corrected tactics in the rank,
packet and prefix proofs. Moving `candidate` to `VisibleAgree` lets both
the decoder and the receipt use it without an import cycle. The mode
proofs required explicit polynomial evaluation rewrites and the digit sum
identity with its index types specified.

Across all eight run files, the last invocation of each of the 429
targets exited 0. These invocations took 1424.47 s in total, with peak
RSS 5068360 KiB in `PaymentRegistered.lean`. The 55 changed Lean files
accounted for 146.55 s with peak RSS 3739764 KiB. Their source hashes
match the run records. All 533 invocations recorded zero swaps and zero
timeouts. The final `#print axioms` outputs for `ordinary_bound`,
`fibonacci_bound` and `payment_bound` each list `propext`,
`Classical.choice` and `Quot.sound`.

## Work and submission prices

The submission price proofs at `88cc3a1b77c` took 14.71 s for eight
final invocations with peak RSS 3,736,100 KiB. The results and arithmetic
are in [One submission](Discharge/PER-PROOF.md).
[Work.lean](Discharge/Work.lean) combines `all_reads` and the three
byte-event bounds. See [section 4](NON-INTERACTIVE.md#4-what-the-theorems-state)
for the statement and [run](Discharge/runs-work.tsv) and
[declarations](Discharge/axioms-work.tsv) for the checked source and output.

## Execution probe for the differential test

Code emission by the Lean compiler for the verifier was tested at
`034d7249d93` using the focused compile command on `Probe.lean` as input.

```lean
import StarkGen.FiatShamir.Discharge.Acceptance
open StarkGen.FiatShamir.Discharge.Rust
def run := @verifyInner
```

`lake env lean -j1 -M7000 -DElab.async=false -R src -o lib/Probe.olean src/Probe.lean`
gave the following diagnostic.

```text
src/Probe.lean:3:4: error(lean.dependsOnNoncomputable): failed to compile definition, consider marking it as 'noncomputable' because it depends on 'verifyInner', which is 'noncomputable'
```

A second probe used the same import and namespace, opened
`V2.Sound.RO.Exchange.Strict.Sequential` and applied the same test
to six dependencies. All six gave `lean.dependsOnNoncomputable`.
These are compile tests. No SHA-256 verdicts or acceptance witnesses
follow from them.

| File | Exit | Seconds | Peak KiB | Swaps | Source SHA-256 |
|---|---:|---:|---:|---:|---|
| Probe.lean | 1 | 1.25 | 3603800 | 0 | `5b86f633465913f9359f5c0c8cc6a32420b7f16749839f43d19d48be5f7f1353` |
| ProbeFields.lean | 1 | 1.24 | 3604464 | 0 | `21f5d7579c6fa3eebc0523a0c941e0551dd20f987a0753d12a063ac01c7be1a0` |

The call path in [Acceptance.lean](Discharge/Acceptance.lean) runs from
`verifyInner` through `verifyReport` and `verifyWith` to `checkedRows`.
The underlying fields in `lean436/Sound/Field.lean` use two
`AdjoinRoot` constructions. `fieldEnum` in ProofBytes and `readF` and
`readG` in P9/Packet use the inverse power-basis equivalences in
P6/Payload. `circlePoint` tests membership in the image of all base
field elements, and `finishRelationRoundG` evaluates a polynomial
over the second extension. Changing the section annotation alone would
leave these dependencies in the program.

The smallest independent test implementation can keep the existing
statements and byte layout. Add an executable companion to the
acceptance path using five canonical M31 limbs with X⁵ = X + 6, and a
pair of these with i² = −1. Use radix-p digits for field draws, limb
equality, a zero test on limbs 1 through 4 for base-field membership,
and Horner evaluation for the fold. Use binary powering for
`fibrePoint` because P9/Node.power recurses once per exponent unit.
Pass real SHA-256 through the `Hash` argument. To transfer a positive
test to the existing predicate, prove agreement of the companion with
`verifyInner` under the limb equivalences and record the hash reads
for `Accepts`.

## Chain and default templates

The five namespaces below are in `StarkGen.FiatShamir.Discharge.Fixtures`.
Each has a decoded description `d`, a kernel-checked walk `certified`,
and four results in the linked file.

| Namespace | Instruction count | Queries | Columns | Verifier calls |
|---|---:|---:|---:|---:|
| [Chain](Discharge/ChainBounds.lean) | 173 | 21 | 29 | 1736 |
| [Preimage](Discharge/PreimageBounds.lean) | 53 | 19 | 30 | 1312 |
| [Allowlist](Discharge/AllowlistBounds.lean) | 167 | 19 | 30 | 1312 |
| [Claim](Discharge/ClaimBounds.lean) | 219 | 19 | 32 | 1316 |
| [RangeCheck](Discharge/RangeCheckBounds.lean) | 289 | 19 | 39 | 1330 |

* `registered` proves `Registered d ∧ Scope d`.
* `margin` proves `fits128 d`, including the additional charges and J.
* `per_proof` bounds the probability of `modeFailure` by 2⁻¹²⁸ for a
  schedule with Q = 0 and k = 1.
* `work` gives the bound (1 + 2⁻⁹²) · L / 2¹²⁸ + J(L) for every adaptive
  user and every L. Both statements allow either seed format and use
  the built-in mode of the description.

[FixturePrice.lean](Discharge/FixturePrice.lean) fixes the shared geometry
by proving the two consecutive square inequalities for the threshold.
It reduces each query price to the 19-query comparison by monotonicity.
The registration proofs substitute the three projections of
`Cert.result` for the program walks. In particular the claim table is
checked with its two entries and its LOGUP and sum instructions.

### Reproducing the descriptions

Use the Lean workspace described above, with the working directory at
the root containing `StarkGen` and the [fixture files](Discharge/fixtures).
[FixtureHints.lean](Discharge/FixtureHints.lean) reads the pinned byte
strings using the Lean wire readers. It checks all eight section lengths,
the end of input, and all Poseidon constants and shifts against
`Payment.params`. The conversion from these bytes to literals is a
reproducibility test. The Lean theorems concern the literal descriptions.

```sh
base=StarkGen/FiatShamir/Discharge
systemd-run --user --scope -q -p MemoryHigh=6G -p MemoryMax=8G -p MemorySwapMax=0 \
  timeout 900 lake env lean -j1 -M7000 -DElab.async=false "$base/FixtureHints.lean" > fixture.log
python3 "$base/make_fixtures.py" --check fixture.log
```

Omitting `--check` writes the five walks. Each step uses `Cert.certify`
to check a proposed table of ten degree coordinates per written register
and the clean tags used as shortcuts. `Cert.join` combines those steps.
The generator checks the instruction counts and rejects a walk that
uses a general simplifier or arithmetic decision tactic. The final
[run records](Discharge/runs-fixtures.tsv) include the executable reader,
the common calculation and the five walks and bridges. The reader
produces data. The [declaration outputs](Discharge/axioms-fixtures.tsv)
cover the other eleven files.

### Focused compile receipts for the prices and instances

| Source revision | Final targets | Exit | Wall seconds | Peak KiB | Swaps | Declarations |
|---|---|---:|---:|---:|---:|---:|
| `88cc3a1b77cfa09ddc17371dce2ab217d89f8b65` | [8](Discharge/runs-single.tsv) | 0 | 14.71 | 3736100 | 0 | [36](Discharge/axioms-single.tsv) |
| `af76462f6ee0bebc2c46bf6278c319316045a5ce` | [1](Discharge/runs-work.tsv) | 0 | 1.40 | 3729352 | 0 | [3](Discharge/axioms-work.tsv) |
| `9314259fca61faa78bdc7f9a86dccd447c0ce33a` | [12](Discharge/runs-fixtures.tsv) | 0 | 269.81 | 5186440 | 0 | [29](Discharge/axioms-fixtures.tsv) |
| `6d6992047463c0ad4bb9ec3fd91bfc0cebffcfea` | [9](Discharge/runs-headline.tsv) | 0 | 12.92 | 3731864 | 0 | [30](Discharge/axioms-headline.tsv) |

The 9 headline targets in [runs-headline.tsv](Discharge/runs-headline.tsv)
(`FitsInteger`, `FitsBridge`, `FitsVectors`, `Registered128`, `QuerySide`,
`Headline`, `Millionths`, `Certified`, `Shipped`) cover every module in the
transitive import closure of `Headline.lean` and the eight `certified128`
instances that did not already have a matching SHA-256 exit-0 receipt in the
earlier run tables. `FitsVectors.lean` ran against `fits-input.txt` generated
by `python3 StarkGen/FiatShamir/Discharge/fits128_ref.py --lean fits-input.txt`
(SHA-256 `1a80c9f4c572fa679ee9617ea39320b82f44ce2ce1b3a0f30a6e572cab681aea`,
360 matching prices and decisions). All 30 `#print axioms` outputs in
[axioms-headline.tsv](Discharge/axioms-headline.tsv) — including
`registered_proof_bound`, `registered_work_bound`, `fits128Int_iff_valid`,
`ok128_of_int`, `test_without_side`, `fibonacci128`, `payment128_v1`,
`payment128_v2`, and `Fixtures.{Chain,Preimage,RangeCheck,Claim,Allowlist}.certified128`
— depend only on `propext`, `Classical.choice`, and `Quot.sound` (or a subset).

The 21 earlier source hashes and 9 headline source hashes match the committed
files. All 68 earlier declaration outputs and all 30 headline declaration
outputs list only `propext`, `Classical.choice` and `Quot.sound`. Each Lean
invocation used a separate user scope with MemoryHigh=6G, MemoryMax=8G and
MemorySwapMax=0, one at a time, under `timeout 900 lake env lean -j1
-M7000 -DElab.async=false`. The [complete run log](Discharge/runs-focused.tsv)
includes missing imports, development passes and the two execution
probes. The 458 invocations took 1591.30 s in total with peak RSS
5,186,440 KiB in FixtureClaim, zero swaps and zero timeouts. Seven
invocations exited 1. Three were intermediate arithmetic proofs and
two were the probes. The reader used an ambiguous failure identifier
and the first preimage bridge resolved scope names as walk states.
Returning `none` explicitly and qualifying the Bytecode checks resolved
the latter two errors. All 446 targets outside the probes exited 0 on
their last invocation.

## Executable verifier differential TEST (not a theorem)

This section records a **differential TEST (not a theorem)** comparing an
executable Lean companion (`TestVerifier.lean`) against the unmodified Rust
release verifier (`prove_air verify`) on 18 concrete proof inputs across all
three masking modes. Passing a differential test on 18 byte strings does not
prove equivalence of the Rust binary with the Lean model for all inputs.

### What `TestVerifier.lean` is

Because `Rust.verifyInner` and `Rust.modeReport` operate over the
noncomputable `AdjoinRoot` fields `V2.Sound.F` and `V2.Sound.G` (see the
execution probe above), [TestVerifier.lean](Discharge/TestVerifier.lean)
combines:

1. **Proved model definitions imported and run directly** (no re-statement):
   every byte parser, layout calculator, canonicality check, transcript framer,
   Merkle verifier, query sampler, and mode/seed dispatcher that does not
   depend on `AdjoinRoot` is imported and executed verbatim from the proved
   model.
2. **Executable re-statements on `Cost.Field` limbs (`F5`, `G10`)**: every
   function that computes in `F` or `G` is re-stated in
   [TestField.lean](Discharge/TestField.lean) and
   [TestVerifier.lean](Discharge/TestVerifier.lean) using `V2.Cost.F5` and
   `V2.Cost.G10` (five canonical M31 limbs with `X^5 = X + 6`, and pairs with
   `i^2 = -1`, plus array materialization for Poseidon2 states, LogUp side
   tables, and `jointBaseGA`). Every re-stated function in `TestField.lean` and
   `TestVerifier.lean` is proved structurally equal to its model definition in
   [TestEquivField.lean](Discharge/TestEquivField.lean) and
   [TestEquiv.lean](Discharge/TestEquiv.lean) under `F5.toF` and `G10.toG`, up
   to `verifyInner_eq`, `modeReport_eq`, and `modeInner_eq`.
3. **Unproved test-only components**: [TestHash.lean](Discharge/TestHash.lean)
   supplies a concrete executable `sha256` function to instantiate the abstract
   `Hash` parameter during `#eval` testing; [TestCases.lean](Discharge/TestCases.lean)
   supplies `maskedFib` as a test description constructor for the built-in
   prefix-masked Fibonacci case. Neither is a proved theorem.

#### Imported and run directly from the proved model

| Source module | Imported definitions run directly in `TestVerifier.lean` |
|---|---|
| `StarkGen.FiatShamir.Discharge.Rust` (`Acceptance`, `Draws`, `Folding`, `ModeData`, `ProofBytes`, `Semantic`, `Verifier`) | `slice`, `digest`, `parseRecord`, `scanWordsCanonical`, `checkPublics`, `publicBit`, `layout`, `semShape`, `parseAndScan`, `mergedMerkle`, `seed`, `unboundInput`, `startFor`, `retry`, `queries`, `queryLoop`, `scanBlock`, `Geometry`, `perm`, `maskPosition`, `semanticInput`, `absorbInput`, `newInput` |
| `StarkGen.Bytecode` (`Checks`, `DeclaredLayout`, `DeclaredPayment`, `Fibonacci`, `Types`, `VM`) | `Description`, `State`, `Env`, `Instr`, `SRef`, `BRef`, `Gate`, `Opening`, `Poseidon2`, `Table`, `Entry`, `lane`, `gateOpen`, `Declared.Layout`, `Declared.index`, `Declared.boundaryBit`, `Payment.paymentV2`, `Payment.compact`, `Fibonacci.vector` |
| `V2.Cost` (`Cost/Field.lean`) | `F5`, `G10`, `F5.{zero,one,ofM,ofVec,toVec,addM,subM,mulM,mulMM}`, `G10.{zero,one,ofM,ofF5,addM,subM,mulM,mulMM}` (with homomorphism proofs `F5.toF_*`, `G10.toG_*` in `Cost/Field.lean`) |
| `V2.Sound.RO` | `octets`, `le32`, `Exchange.Payload.word` |

#### Re-stated definitions in `TestField.lean` and `TestVerifier.lean` (all proved equal)

Every executable re-statement in `TestField.lean` and `TestVerifier.lean` has a
machine-checked equality theorem against the corresponding proved model
definition in [TestEquivField.lean](Discharge/TestEquivField.lean) or
[TestEquiv.lean](Discharge/TestEquiv.lean) (axioms in
[axioms-test.tsv](Discharge/axioms-test.tsv): only `propext`,
`Classical.choice`, `Quot.sound`):

| File / Definition(s) | Proved model counterpart | Equality theorem |
|---|---|---|
| `TestField`: `binary` | `HPow.hPow` (`Monoid`) | `binary_eq` |
| `TestField`: `F5` instances (`Zero`, `One`, `Add`, `Sub`, `Mul`, `NatCast`, `OfNat`, `Pow`, `Div`) | `V2.Sound.F` field ops | `toF_zero`, `toF_one`, `toF_add`, `toF_sub`, `toF_mul`, `toF_natCast`, `toF_ofNat`, `toF_pow`, `toF_div` |
| `TestField`: `G10` instances (`Zero`, `One`, `Add`, `Sub`, `Mul`, `NatCast`, `OfNat`, `Pow`, `Div`) | `V2.Sound.G` field ops | `toG_zero`, `toG_one`, `toG_add`, `toG_sub`, `toG_mul`, `toG_natCast`, `toG_ofNat`, `toG_pow`, `toG_div` |
| `toF`, `toG` | `Rust.toF`, `Rust.toG` | `toF_eq`, `toG_eq` |
| `readF`, `readG`, `encodeG` | `Sequential.readF`, `Sequential.readG`, `Rust.encodeG` | `readF_eq`, `readG_eq`, `encodeG_eq` |
| `ordinarySampleF`, `ordinarySampleG` | `Rust.ordinarySampleF`, `Rust.ordinarySampleG` | `ordinarySampleF_eq`, `ordinarySampleG_eq` |
| `sumL`, `prodL` | `Finset.sum`, `Finset.prod` | `sumL_range_toF`, `prodL_range_toF`, `sumL_finRange_toF`, `prodL_finRange_toF`, `sumL_range_toG`, `sumL_finRange_toG` |
| `VM.State.{init,set,setBlock}` | `Bytecode.State.{init,set,setBlock}` | `VM.State.init_eq`, `VM.State.set_eq`, `VM.State.setBlock_eq` |
| `VM.{pack4,pick,eqRow,selprodAt,combine,sref,bref}` | `Bytecode.{pack4,pick,eqRow,selprodAt,combine,sref,bref}` | `VM.pack4_eq`, `VM.pick_eq`, `VM.eqRow_eq`, `VM.selprodAt_eq`, `VM.combine_eq`, `VM.sref_eq`, `VM.bref_eq` |
| `VM.{sbox,m4,m4AtA,extLA,intLA,fullStepA,packedA,rcIA,rcFA,rcN,posLeadA,posC₁A,posC₂A,posFullA,posQA,intRoundA,posEA,posOA,posDblA,pos2OutA}` | `Bytecode.{sbox,m4,m4At,extL,intL,fullStep,packed,rcI,rcF,rcN,posLead,posC₁,posC₂,posFull,posQ,intRound,posE,posO,posDbl,pos2Out}` | `VM.sbox_eq`, `VM.m4_eq`, `VM.m4AtA_eq`, `VM.extLA_eq`, `VM.intLA_eq`, `VM.fullStepA_eq`, `VM.packedA_eq`, `VM.rcIA_eq`, `VM.rcFA_eq`, `VM.rcN_eq`, `VM.posLeadA_eq`, `VM.posC₁A_eq`, `VM.posC₂A_eq`, `VM.posFullA_eq`, `VM.posQA_eq`, `VM.intRoundA_eq`, `VM.posEA_eq`, `VM.posOA_eq`, `VM.posDblA_eq`, `VM.pos2OutA_eq` |
| `VM.{windowValue,condVal,entryVal,sideV,logupFinal,logupOut}` | `Bytecode.{windowValue,condVal,entryVal,sideV,logupFinal,logupOut}` | `VM.windowValue_eq`, `VM.condVal_eq`, `VM.entryVal_eq`, `VM.sideV_eq`, `VM.logupFinal_eq`, `VM.logupOut_eq` |
| `VM.{step,run,eqZeta,eqAt,below,runGate,result}` | `Bytecode.{step,run,eqZeta,eqAt,below,runGate,result}` | `VM.step_eq`, `VM.run_eq`, `VM.eqZeta_eq`, `VM.eqAt_eq`, `VM.below_eq`, `VM.runGate_eq`, `VM.result_eq` |
| `succPt`, `openPt`, `termEnv` | `Bytecode.{succPt,openPt,termEnv}` | `succPt_eq`, `openPt_eq`, `termEnv_eq` |
| `decodeFSlice`, `publicValue`, `evaluate` | `Rust.{decodeFSlice,publicValue,evaluate}` | `decodeFSlice_eq`, `publicValue_eq`, `evaluate_eq` |
| `scalarF`, `scalarG`, `sampleAffineG`, `circlePoint`, `drawOOD`, `sampleOOD` | `Rust.{scalarF,scalarG,sampleAffineG,circlePoint,drawOOD,sampleOOD}` | `scalarF_eq`, `scalarG_eq`, `sampleAffineG_eq`, `circlePoint_eq`, `drawOOD_eq`, `sampleOOD_eq` |
| `roundEval`, `readRow`, `readSemanticFrom`, `readSemantic` | `Rust.{roundEval,readRow,readSemanticFrom,readSemantic}` | `roundEval_eq`, `readRow_eq`, `readSemanticFrom_eq`, `readSemantic_eq` |
| `batchClaim`, `power`, `fibrePoint`, `doubleX`, `checkedGeometry` | `Rust.batchClaim`, `Domain.power`, `Rust.{fibrePoint,doubleX,checkedGeometry}` | `batchClaim_eq`, `power_eq`, `fibrePoint_eq`, `doubleX_M_eq`, `doubleX_F_eq`, `doubleX_iter_F_eq`, `checkedGeometry_eq` |
| `powersF`, `projected`, `colValue`, `channels4`, `jointBaseGA`, `jointBaseG`, `cubicG`, `lineSumsAndCubicG` | `Rust.{powersF,projected,colValue,channels4,jointBaseG,cubicG,lineSumsAndCubicG}` | `powersF_eq`, `projected_eq`, `colValue_eq`, `channels4_F_eq`, `channels4_G_eq`, `jointBaseG_eq`, `cubicG_eq`, `lineSumsAndCubicG_eq` |
| `finishRelationRoundG`, `finalRoundsG`, `equalityTables`, `finalMessageAtG`, `queryWeightMlePairs` | `Rust.{finishRelationRoundG,finalRoundsG,equalityTables,finalMessageAtG,queryWeightMlePairs}` | `finishRelationRoundG_eq`, `finalRoundsG_eq`, `equalityTables_eq`, `finalMessageAtG_eq`, `queryWeightMlePairs_eq` |
| `pointWeights`, `scaleG`, `openingPoint`, `openingTerm`, `wideTerm`, `atTableG` | `Rust.{pointWeights,scaleG,openingPoint,openingTerm,wideTerm,atTableG}` | `pointWeights_eq`, `scaleG_eq`, `openingPoint_eq`, `openingTerm_eq`, `wideTerm_eq`, `atTableG_eq` |
| `maskMatrix`, `withMask`, `tableFor` | `Rust.{maskMatrix,withMask,tableFor}` | `maskMatrix_eq`, `withMask_eq`, `tableFor_eq` |
| `checkedRows`, `verifyWith`, `verifyReport`, `verifyInner`, `modeReport`, `modeInner` | `Rust.{checkedRows,verifyWith,verifyReport,verifyInner,modeReport}` | `checkedRows_eq`, `verifyWith_eq`, `verifyReport_eq`, `verifyInner_eq`, `modeReport_eq`, `modeInner_eq` |

#### Unproved / test-only definitions (equality not proved)

| File / Definition | Status |
|---|---|
| `TestHash.lean`: `sha256` (and private helpers `roundK`, `rot`, `block`) | Re-stated executable SHA-256 for testing only, **equality not proved** (checked against two FIPS 180-4 `#guard` vectors and Rust `sha2` via the 18 differential cases; the Lean soundness theorems quantify over an arbitrary `Hash` / `Trace`). |
| `TestCases.lean`: `maskedFib` | Test-only `Description` builder for the built-in prefix-masked Fibonacci (`n = 10, b = 13, q = 21`) differential vector, **not proved registered**. |

### Differential TEST verdicts (18 cases, 0 disagreements)

Three accepted proofs covering all three masking modes and five single-bit
proof mutations per mode were checked with both the unmodified Rust release
verifier (`prove_air verify` via [check_verifier.py](Discharge/check_verifier.py))
and the Lean executable companion ([TestCases.lean](Discharge/TestCases.lean)):

1. **Ordinary (disabled mask)**: `fixtures/fibonacci{,.public,.proof}` (`Fibonacci.vector 10 13 21`, `suffix = none`, `d.masked = false`).
2. **Declared compact mask**: `fixtures/payment-compact.{air,public,proof}` (`Payment.paymentV2`, `suffix = some Payment.compact`, generated by the unmodified Rust release test (source repository, not included here) `aspis-stark-prover-payment-tests --test declared_vectors -- --ignored --nocapture` emitting `own0/{air,public,proof}.bin`; AIR SHA-256 `01742ba47002e98d0dc0879b7c82b09210f41c557a2685493eab1445a975737f`).
3. **Built-in prefix mask**: `fixtures/masked-fib.{air,public,proof}` (`maskedFib 10 13 21`, `suffix = none`, `d.masked = true`, generated by `prove_air demo masked-fib 10 13 21` and `prove_air prove`; AIR SHA-256 `d755afa7c345917da800a5ad78ec7996e39cd89a7873a695f63c485a801c0113`).

| Case | Mode | Proof SHA-256 | Rust verdict | Lean verdict |
|---|---|---|---|---|
| `fib_n10_b13_q21` | Ordinary | `b0e3bddee41bd11d2b25c26d4267e2735155380e598ef73e81073a0db5154fbe` | `true` | `true` |
| `fib-flip-0` | Ordinary (mutation) | `dbb3185cb17c73a9ec71c361e5c8d0b2a992f788a9d3fa56df3b503ba06a1997` | `false` | `false` |
| `fib-flip-9` | Ordinary (mutation) | `7bebfc43f8ad59ab9cc436de9481e5d2235f5aeb3cfd770fd4762c8a265e7878` | `false` | `false` |
| `fib-flip-4` | Ordinary (mutation) | `1dbf61221dbb17278436a127092ca7ff5ed5d278d62a9bc0e472e715a3a841aa` | `false` | `false` |
| `fib-flip-1` | Ordinary (mutation) | `f60b7016c82ee68d31c8e11a4b2a19c75adc2495b3660954e1bc1da94e0ce03d` | `false` | `false` |
| `fib-flip-32` | Ordinary (mutation) | `d4630660443c611dc8a8ae94d3debf76819db7de2922b46f792654dd8b8433a4` | `false` | `false` |
| `payment_v2_compact` | Declared compact mask | `4e3e8629694cfccfad75fa78f32bc96de9c068560954766e08483db30e99b925` | `true` | `true` |
| `pay-flip-header` | Declared (mutation) | `60f5fdcd5ef64ecaa18168cceb1c31374491be4b47aca32ad95fbfb1d088e9b0` | `false` | `false` |
| `pay-flip-semantic` | Declared (mutation) | `9bda547c719acba5fcba39ad6b048dc462faed2b7e9e04276723e0f79f48b60f` | `false` | `false` |
| `pay-flip-opening` | Declared (mutation) | `f4722d0294745008ab450aae882bfa6cb76effe1c312eed7c2bd48ce9e11cd30` | `false` | `false` |
| `pay-flip-merkle` | Declared (mutation) | `5ffa76226c80ac9320e2fa63abc85701422feccdafad22592c6103d8cb47f428` | `false` | `false` |
| `pay-flip-geometry` | Declared (mutation) | `b05127d49da8e1eac67b0961513896bd57b3c8b4151fffe7e441ae5639040398` | `false` | `false` |
| `masked_fib_n10_b13_q21` | Built-in prefix mask | `9be8316b9cf2f689b9b892aaae9e9cb5672007a64effbd5bb402a1d8e829f437` | `true` | `true` |
| `mfib-flip-header` | Built-in (mutation) | `8c320ecd8261f40cb06823cbfc53af15724fa34b7dde3e822966f1ea177fa6f7` | `false` | `false` |
| `mfib-flip-semantic` | Built-in (mutation) | `582cde22ea1eea4ee5e1fe68cd43dff7e164533f5982dc4c331063d1c2d4dee5` | `false` | `false` |
| `mfib-flip-opening` | Built-in (mutation) | `c5fe759858121341b2b13f4b65624c6830e26e5057f8a6b8ff9548fdffb31d5b` | `false` | `false` |
| `mfib-flip-merkle` | Built-in (mutation) | `516351fbdf0bee9c982618ac23dedc6605a01ef328b0e336e54d42a10f4ed43c` | `false` | `false` |
| `mfib-flip-geometry` | Built-in (mutation) | `b8092ff8a05392af1bda9cf440c0c8042f17c78168977f784d86a16acadbf7cf` | `false` | `false` |

Disagreements: **0 / 18**.

### Differential TEST commands, wall times and peak RSS

All Lean invocations ran one at a time under
`systemd-run --user --scope -q -p MemoryHigh=6G -p MemoryMax=8G -p MemorySwapMax=0 timeout 900 lake env lean -j1 -M7000 -DElab.async=false`.
Full receipts and `#print axioms` outputs are recorded in
[runs-test.tsv](Discharge/runs-test.tsv) and
[axioms-test.tsv](Discharge/axioms-test.tsv).

| Step / Target | Command | Exit | Wall s | Peak RSS KiB | Swaps | Source SHA-256 |
|---|---|---:|---:|---:|---:|---|
| Payment compact vector generation (source repository; not included here) | `STARK_INPUTS=vecs/declared_out cargo test --locked --offline --release -j2 --manifest-path rust/aspis-stark-workspace/Cargo.toml -p aspis-stark-prover-payment-tests --test declared_vectors -- --ignored --nocapture` | 0 | 104.77 | 562300 | 0 | `01742ba4…` (AIR), `4e3e8629…` (proof) |
| Rust verifier (18 cases) | `python3 StarkGen/FiatShamir/Discharge/check_verifier.py target/release/examples/prove_air` | 0 | 0.05 | 17424 | 0 | — |
| `TestField.lean` | `lake env lean -j1 -M7000 -DElab.async=false … TestField.lean` | 0 | 1.28 | 3132424 | 0 | `47d77eb34c95854cb0b98da991eff86a1e1dfe0088a84a94575d3587b9685d8b` |
| `TestHash.lean` | `lake env lean -j1 -M7000 -DElab.async=false … TestHash.lean` | 0 | 1.34 | 3068212 | 0 | `8fb6a515c967d6b5283004843665a30ffcff4c1f545f5f508723defab96ec5c6` |
| `TestVerifier.lean` | `lake env lean -j1 -M7000 -DElab.async=false … TestVerifier.lean` | 0 | 2.62 | 3737628 | 0 | `a77997f217d525c1fc6748dbfce1c555cd8629da4b301120908633b3ddb7afe3` |
| `TestEquivField.lean` | `lake env lean -j1 -M7000 -DElab.async=false … TestEquivField.lean` | 0 | 13.35 | 3770404 | 0 | `6011ae51107e5083c074210a59a9981c0126e6fec51b203122653c13f42495eb` |
| `TestEquiv.lean` | `lake env lean -j1 -M7000 -DElab.async=false … TestEquiv.lean` | 0 | 5.15 | 3751552 | 0 | `bee13f64cda7fb2f0bb37c3234c8f25626f27b9c911c635c29cb5c0524e393c2` |
| `TestCases.lean` (18 cases `#eval`) | `lake env lean -j1 -M7000 -DElab.async=false … TestCases.lean` | 0 | 27.68 | 3689488 | 0 | `40231908c2138b170fd4725327e9bb666fb60cc6b476c1845024a15c3d7a4204` |
