# Soundness of decoded AIR descriptions

`Model.lean` proves `registered_concrete` for every description satisfying
`Registered d` and `Scope d`. For fixed public values, public bits, packing
element ξ, scan and prover, the probability of `IOP.Unexplained` on one
fresh ideal verifier tape is at most **2⁻¹²⁸**. The event means acceptance
for which there is no pair of a solution and a valid extracted trace
agreeing on all base columns. See `IOPExtraction.lean`. The extractor uses
the identity permutation on logical rows. The statement concerns the
registered relation, including its gates. It quantifies over public functions
directly.

At `72ef1c6e6bd` this includes all three masked layouts with the S9
tail check of Rust `9f251841626`. At `8574f9269a0` the same theorem
statement uses the stronger `Scope` below. The column comparison supplies
the injective placement used by the fixed-tape hiding proof. The soundness
proof for the earlier scope already covers both flags.

## Which hypotheses are supplied

| Input to `registered_sound_scope` | How the concrete theorem obtains it |
|---|---|
| `Registered d` and `Scope d` | Premises for a decoded description. The three Fibonacci instances and both frozen payments prove both. |
| A fixed `p` and `∀ r, IOP.ProtocolFields … p …` | `registered_error` builds `IOP.strategyOf` from the prover and applies `IOP.guarantee_scoped` directly. `IOP.strategy_oracles`, `strategy_final`, `strategy_opening`, `endpoint_of_weight`, `strategy_semantic` and the optional `strategy_copy` supply `IOP.ScopedTests`. This bypasses `ProtocolFields`. A caller choosing an arbitrary strategy in `registered_sound_scope` must still provide that record. |
| `IOP.Codes` and `Fintype.card I₂ = (configOf d).N₂` | `StarkGen.Domain.description_codes d reg` proves the two conjuncts for `Domain.geometry` at `Domain.depthOf d reg`, using `registered_codes`. Other geometries require their own proofs. |
| `MaskDegree zk` | `Bytecode.verifier_degree` uses `prefix_degree` or the zero functional. `Payment.mask_payment` proves degree 27 for `paymentZk`. A caller supplying other weights must bound their coordinate slices. |
| `Nat.card E = p⁵`, `Nat.card K = p¹⁰` with `p = 2³¹ − 1` | `V2.Sound.card_f` and `V2.Sound.field_tower.2` for the concrete quintic and decic fields. |
| `m.card = p`, nonempty outside and sample types | `V2.Sound.Record.excluded_size` for `excluded`, the scoped instance from `P4/Exact.lean`, and `StarkGen.Domain.sample_exists d reg` for the last domain. |

`registered_error` bounds the event by `ErrorBound (cfgOf d)`.
`registered_model` uses `Config.ok128_sound` to replace that bound by
2⁻¹²⁸. Both accept arbitrary geometry, mask and fields with the corresponding
proofs in the table. The separate interface `registered_sound_scope` in
`Scoped.lean` uses `tests_of`. Its `ProtocolFields` contains the oracle
recordings, both residuals, final pair and final sumcheck, opening tests,
semantic recordings and copy trials.

## Decoded registration and version 2

The integrated reference is `solmath-stark-air` at `9f251841626`, AIR-FORMAT sections
3.1, 5, 6 and appendix A. `Registered` in `Registered.lean` conjoins
`validOk`, `scopeOk` (S1–S7) and `(configOf d).withM31.ok128`.
`Scope` in `Checks.lean` adds S8–S11. Rust checks S11 in `validate` and
S8–S10 in `scope_lanes` with the column comparison below as a separate addition. The general theorem starts after decoding. The frozen payment
theorems also check the one-table wire grammar. Domain contents and the
static compute ceiling belong to the Rust interface.

* `formatOk` admits version 1 with no flags and version 2 with a nonempty
  subset of PREFIX (1), LANES (2), RUNS (4), INTERVAL (8) and ACTIVE_RUNS
  (16). The last two require PREFIX and exclude each other. RUNS compresses
  copy entries independently. The seed length is 1–160.
  All slot sizes are positive and the first two are equal. `Config.WFc`
  includes `6 ≤ dF` and `f = n − 4`.
* `Schedule.lean` proves `lanes_expansion` on the entire post-instruction
  state. It reads all sources first, selects each source or zero using the
  public bit, multiplies by the scalar and sums. `lanes_sum` and
  `lanes_linc` give the ungated special cases. The LANES flag tracks exact
  occurrence. `operandOk` includes the unsigned 64-bit accumulator bound.
* With RUNS, `registered_schedule` gives exact equality to
  `d.tables.map compileRuns`. The sort key is
  `(side, lo, window, cond, condPub, block)`. Adjacent equal first five
  components form one run of block and tag-delta pairs. `compile_entries`
  proves a permutation on expansion. `side_eq` and `registered_logup` give
  equality of the two side sums and the final output. `tampered_schedule`
  rejects a changed schedule for a fixed table. In Rust the runs encode the
  table itself. Binding a particular table to its frozen bytes requires the
  AIR identifier.
* With PREFIX, `prefixOk` reserves the last three columns, checks total
  and channel capacities and places every expanded copy entry on an active
  row. XOR offsets must fit a power-of-two block aligned at every endpoint.
  `intervals` selects [0,N/2), [0,A) or one to eight disjoint nonempty
  [l,h) with strict gaps and h < N. A single run starting at zero uses
  INTERVAL. `padding_iff`, `below_bool`, `run_bool` and `gate_bit` identify
  the active rows. `airOf.rows` and helper contributions vanish on padding.
  `relOf` checks the clean lanes there by zero extension. `cell_empty`,
  `one_copy` and `copy_equations` restrict the copy argument to active rows.
* `result` multiplies both sums by ∑[l,h) (below h − below l). The mask
  claim is added outside the gate. `below_step` gives the bit recursion.
  `below_degree` charges g(A,i) = 0 when 2^(n−i) divides A and 1 otherwise.
  `run_degree` takes the maximum over endpoints. `result_degree` adds
  that charge to max(cdeg+1,sdeg) coordinate by coordinate. `below_half`,
  `prefix_result` and `prefix_charge` recover 1 − x[0] and a charge only
  at coordinate zero. S11 excludes saturation.
* `interval_air` identifies the registered AIR with the single-cut AIR.
  `interval_total`, `interval_contraction`, `interval_summand_degree` and
  `interval_terminal` give its mask total, Boolean sum, degree and endpoint.
  The general proof uses `boolean_total`, `summand_degree` and
  `terminal_value` for both interval and run lists. The numeric projection
  in `configOf`, `withM31` and `cfgOf` uses the declared degree and counts.
  The layout affects the checks on those inputs.
* `Prefix.lean` assigns the final `n(dR+1)` coefficient positions of D
  through `logicalIndex` and `maskIndex`. For the resulting polynomials
  pᵢ, `mask_contraction` gives ∑ᵢ pᵢ(xᵢ). Under `scopeOk` and the quintic
  cardinality, `prefix_total` gives
  `Air.maskTotal = 2^(n−1) · ∑ᵢ (pᵢ(0) + pᵢ(1))`. `verifier_inactive`
  gives a zero boundary functional.

The additional S9 rule assumed here reads exactly

> h_1 and h_2 are loaded at identity from two different helper columns

`helperPair` compares the two column tags at LOGUP, before the write to
the destination registers. `LogupRec.separate` preserves the Boolean
verdict for `s9`. The other S9 checks are in `tailOk`. Rust at
`9f251841626` checks the individual identity loads and C2 bounds in
`register.rs::scope`. Its `scope_lanes` checks the tail and register
aliases. The additional comparison concerns column numbers, including
when two different registers loaded the same column.

S9 permits the last multiply to overwrite a helper register before
`EMITSUM`. For example, at μ = 0 this can replace one by zero.
`beforeTail` takes the operands before the seven-instruction suffix.

## Author-declared mask placement

[DECLARED.md](DECLARED.md) gives the registration checks for flag 32
and the compact payment. `registered_declared` uses the same concrete
tape and event as `registered_concrete` for arbitrary logical positions
and a Boolean boundary. `Declared.accepted_bound` specialises the result
to the decoded dictionary and either position format.

## Circuits without a copy table

S1 still requires the mask slot and one C1 column. With no table,
`no_table_count` and `no_links` give zero helpers and links. Operand
validity rules out LOGUP, S8 requires all lanes clean and S9 rules out
EMITSUM. The proof uses `IOP.SumcheckLaws` and the zero-link alternative
of `IOP.ScopedTests`. Only the nonempty branch constructs
`IOP.LogUpSlots` via `airLaws_of`.

`Fibonacci.lean` defines the decoded five-lane program `vector n b q`.
Each theorem below concludes `Registered (vector n b q) ∧ Scope (vector n b q)`.
The first two fixtures are under `solmath-stark/tests/vectors` and the third
under `solmath-stark-prover/tests/vectors` at the AIR revision above.

| Fixture | n, b, q | Theorem in `Bytecode.Fibonacci` |
|---|---|---|
| `fib_n10_b13_q21` | 10, 13, 21 | `registered_10_13` |
| `fib_n10_b14_q19` | 10, 14, 19 | `registered_10_14` |
| `fib-n12-b13` | 12, 13, 21 | `registered_12_13` |

## Split-nullifier-key payment

The hand AIR uses 27 base columns, H₁, H₂ and D, 33 lanes, four helper
sums and 139 links. `HandArithmetic.lean` defines the 24 packed equations
over claims, selectors, public inputs and ξ. They cover the schedule,
absorption, path direction, value ranges, conservation, occupancy, digests,
frontier and scalar checks. `PackedProof.lean` proves register preservation.
The four `PackedBlock` modules and `PackedEquality.lean` prove
`Hand.arithmetic_eq` for every environment. Run
`python3 packed_proof.py --check` in this directory to check those five
files against the instructions in `PaymentData.lean`.

`handLanes` adds seven Poseidon outputs and two LogUp outputs.
`hand_width` gives 31 witness lanes. `handLogical` uses logical rows
and producer order. `hand` applies `toNK`, using the involution `tau`
with digits [3,4,2,0,1] and the tag permutation `linkOrder` (producer
zero has tag delta 15). `expanded_eq_hand` proves equality of all nine
AIR fields. Registration supplies the link permutation. `hand_logical`
and `hand_bridge` identify the interpreter with these presentations
under registration, scope and the quintic cardinality.

`Payment.payment_sound` uses `handRelation` and the payment-specific
kind-4 weights of `paymentZk`. `coefficient_mask` identifies their
coefficient order. `payment_concrete` supplies the concrete domain and
cardinalities. Both take `Registered payment_description` and
`Scope payment_description` as premises. `PaymentData.lean` contains the
version-1 split-key program. At the AIR revision above, `payment_air_v1`
is the reference for the optimized `payment_air`. The general verifier's
`verifierZk` selects zero weights on an unmasked description.

| Circuit | Proved bound | Proof |
|---|---|---|
| Original, 133 links | `ErrorBound v2 ≤ (7/10) · 2⁻¹³³` | `original_bound` |
| Split key, 139 links | `ErrorBound (cfgOf payment_description) < (701/1000) · 2⁻¹³³` | `current_bound`, `errorBound_nk_lt_701` |

`NKConfig.lean` and `NKBound.lean` adapt the NK configuration and
arithmetic from `54472b8793a`. The copy increment in the common
configuration is `469 · (3892² − 3724²) · atom²`. `payment_config` gives
the tighter derived caps 30488541178539, 22956078063841 and 5807341176865.
`current_bound` uses monotonicity in these three caps. `nk_ok128`
checks the NK numerical configuration. `payment_ok128` transfers the bound
to the derived caps.

### Frozen payment bytes

In `PaymentHelpers.lean`, `Payment.frozen_s9_v1` and
`Payment.frozen_s9_v2` pair the exact wire decodes with the strengthened S9 check.
At the pre-LogUp states `W1.s254` and `W2.s253`, registers 77 and 78
hold column tags 27 and 28 respectively, both at identity opening zero.
The active-row model accepts both frozen vectors. The payment, equality,
hand-equation and Fibonacci theorem statements and proofs are unchanged.

`PaymentFrozen.lean` proves `payment_v1_sound` and `payment_v2_sound`.
Both include `Wire.Decodes`, the 2⁻¹²⁸ inequality and the strict
(701/1000) · 2⁻¹³³ inequality for `IOP.Unexplained`. The arguments are
public values, public bits, ξ, a scan and the prover. There are no
registration, scope, field, domain, code or strategy-law premises.
`hand_bounds` closes `payment_concrete` for the separate hand equations
with `paymentZk`. The bytes used by the program select disabled weights
in `Air::weights`. Both frozen theorems therefore use `verifierZk`.

| Vector | Lean value | Instructions | Bytes | SHA-256 / AIR identifier |
|---|---|---:|---:|---|
| [v1](vectors/payment.v1) | `Payment.bytes1` | 295 | 9260 | `1c386467c2b5096496652074dffb083c70db93e5f9b1784d5a6c9cb599bb5e64` |
| [v2](vectors/payment.v2) | `Payment.bytes2` | 294 | 8967 | `b87c089acef7d705451c9f1ce277fcbf8742c351832ccaddc7b7d9d436fe2e08` |

At `ee499bb2e6038a0dc83ceae25e98e026aee71af3`, the vector writer is
`aspis-stark-air-payment-tests/tests/payment_diff.rs::payment_air_is_valid` (source repository; not included here).
It calls `encode` on `payment_air_v1()` and `payment_air()` from
`tests/payment/mod.rs`. The latter is also the call in
`aspis-stark-program/src/bin/write_inputs.rs::payment::inputs`.
`frozen_source.py` extracts the builder, constants, encoder and run compiler
from an export of that revision. Its standalone driver checks byte equality
of the v2 builder and `payment_air_v1().to_v2()`. The hashes above are
file measurements. The Lean constants are the full byte lists.

1. Pass the exported root to `frozen_source.py`, compile its stdout as
   Rust 2021 with optimization and run in an empty directory. Compare
   the two outputs to `vectors/payment.v1` and `vectors/payment.v2`.
2. Run `python3 freeze.py --check` here to verify both hashes and the
   generated wire fragments, table partitions, sort tree and run proofs.
3. Capture the output of the focused `PaymentHints.lean` invocation.
   Run `python3 payment_walk.py HINTS --check` with that log. Both scripts
   regenerate their own files when run without `--check`. The hints are
   candidates checked by `Cert.certify`.

`decode_v1` and `decode_v2` in `PaymentDecode.lean` compose
suffix-preserving record reads, including directory and exact lengths.
For RUNS the relation checks a canonical preimage via `compileRuns`.
The v2 certificate covers 136 runs and 278 entries. `Cert.result`
projects the joined instruction certificates onto all three walks.
`PaymentRegistered.lean` supplies the four registration and scope proofs.
`Fusion.packed_eq` tracks the deleted selection in register 173 until
the gated LANES sum at 203. The other seven conversions use `lanes_linc`.
`Fusion.run_same`, `same_helper` and `same_layout` give `same_air`.
`to_v2_relation` proves equality of the entire relation, including lane
embedding and copy polynomials, for either choice of weights.

## Active-row witness masking

`StarkGen.Zk.Prefix.witness_masking` in `PrefixMessages.lean` equates
PMFs on one fixed passing tape. It concerns a registered PREFIX description.
The frozen payment programs above have PREFIX clear. The statement and
public rendering functions are shared by the two witnesses.

* `Maps.Guard` uses full range of the free base map over M and the
  non-mask spare map over F, and a nonzero determinant of the U,V
  multipliers in the quadratic basis. For [0,A) free rows start at A+e.
  In `sparse.rs::reserve_next`, e is one for any successor opening or
  for the implicit or explicit half interval, and zero otherwise.
  For runs the free rows complement the union of [l,h+e). In
  `prefix.rs::prove` these are the rows overwritten in ordinary base
  and helper columns. U,V,D use all N rows.
  `Maps.compatible` identifies base observations lifted to F.
  `Maps.ext_onto` obtains every extension fibre from the base unit
  fibres by F-linearity. `padding_onto` takes the product over ordinary
  columns. The M dimension is 5(o+1+k)+4q for the intended quintic.
* `Packing` specifies the constant-first positions of D, zero spare
  contribution there and the last observation row. `Semantic` identifies
  the first o observations with ordinary openings. `observe_mask`,
  `observe_mix` and `batch` prove the projection identity. The batch
  weights in `Tape.weights` are coordinates in the U,V multiplier basis.
* `Balanced` requires a zero gated Boolean sum for each satisfying witness
  and every padding draw. The ordinary helper offset is fixed given the
  witness. `proverOf` selects bounded polynomial representatives for the
  actual gated bytecode summand. `interpolate` uses `result_degree`
  and S11. `endpoint` computes the final constraint from ordinary
  openings. `honest_levels`, `finish_mask` and `endClaim` give the terminal
  identity. `masked_slices` and `wire_honest` identify the initial sum,
  all positive coefficients, running claims and the transmitted constant.
* The quintic cardinality gives 2 ≠ 0. Registration gives n ≥ 4, so
  there is a first mask constant. The half-cube and suffix scales are
  nonzero powers of two. `simulated` applies `StarkGen.Zk.fixedTape`.
  `distribution_eq` identifies its real law with the direct messages.
  The independent draws are ordinary padding, mask coefficients, spare
  entries and two hiding columns.
* `Messages` includes the mask sum, compressed rounds, semantic and OOD
  claims, mask openings, fibre openings, zero boundary, both fold
  polynomials, folded openings, final vector, certificate and geometry
  inverses. `Public` supplies deterministic fibre and fold functions.
  Fixed public framing and challenges condition the experiment. It
  excludes hashes, salts, timing, rejection events and seed expansion.

### Registered tape and honest helpers

The following results use format 2 with `FLAG_PREFIX`. Rust references
below use revision `9f251841626`. Paths start in `crates`.
Lean declarations are in `StarkGen.Zk.Prefix`. A file name before a
declaration below identifies its source.
The model takes the opening challenges, OOD coordinates, corrected line
nodes, U,V multipliers and the batch weights expressed in that basis as
inputs to `Draw`. Registration constrains the description. The definition
of `tape reg a` fixes how those inputs determine observations and writes.

* `PrefixOrder.coefficient_permutation`
  proves bijectivity of the base-four reordering used by
  `solmath-stark-prover/src/poly.rs::row_of`. Write N = 2ⁿ and dR for the
  round degree. `PrefixWrites.reserved` gives space for the last three
  columns U,V,D and puts D last. `position` places coefficient j of
  round i at N − n(dR+1) + i(dR+1) + j. `mask_write` puts the constant
  first. `spare_zero`, `weight_selected` and `weight_spare` give the
  disjoint writes and weights αᵢʲ and zero from `prefix.rs::mask_weights`.
  `PrefixDraws.uniform_D` joins the two independent pieces into a uniform
  column. `uniform_overwrite` translates uniform free overwrites into
  additive padding for any fixed original column and continuation.
* `PrefixTape.packing` uses registration and the flag. `semantic` follows
  from registration and the definition of the ordinary observations by
  `openW`. `simulate_balanced` uses scope for the degree and endpoint
  argument. The concrete embedding follows by uniqueness from M31.
* `free_weight` gives zero weight on every free row at active Boolean
  evaluations. A successor can read the exclusive right endpoint. `clean_rows` uses S8. `balanced_empty` gives balance
  for every valid witness with no tables. In `masking_empty` the remaining
  inputs are public parameters, registration, scope, the flag, the passing
  guard, absence of tables and two valid witnesses.
* For a table, `Placement` supplies a ready site and two distinct ordinary
  helper columns loaded at identity. `helper_solve` identifies the affine
  solve with the difference of the two sums of contributions away from
  poles. `helper_total_zero` cancels enabled pairs by witness validity.
  `lookup_result`, `term_pair` and `balanced_table` give balance for all
  padding draws. `registered_simulation` identifies the resulting law
  with a common simulator. `passing_masking` compares two witnesses on
  the same tape, with `safeAt` for each witness separately.
* `PrefixPlacement.source_column` relates the two provenance walks. It
  proves each helper is loaded at identity from a column at least base
  and strictly below cols−3. `hasPlan` combines this with `ready_site`
  and `HelperColumns.scope_distinct`, which derives `distinctHelpers` from
  `Scope d` at the unique LogUp site. `checked_masking` constructs the plan internally.
  It asks for pole avoidance only when a table is present.

In `solmath-stark-prover/src/air.rs::RowMachine::run` the slope of
`solmath-stark-air/src/logup.rs::logup` in h is act · DP² · DC².
DP and DC multiply χ − vᵢ over the producer and consumer slots.
`PrefixSolve.slope` proves that the slope vanishes exactly when act = 0
or χ equals a slot fingerprint. The Rust solver returns zero in that
case. `solved` proves the cleared row equation even then. A pole can
change the global helper sum, which can trigger `Unsatisfied` in
`sumcheck.rs::prove_rounds` before the guard. The pole test depends on
the witness through the fingerprint. `noPoles` conservatively excludes
χ = 0 and every source and destination fingerprint at λ in both repetitions,
including disabled links. Empty slots contribute the zero fingerprint.

`PrefixExamples.paired_pole` computes the local sum at χ = 1. Two
producers with fingerprints (x,0) share a row and their consumers occupy
separate rows. The sum is 0 at x = 0 and −1 at x = 1. Separately,
`alias_conflict` gives incompatible solves 1/χ for distinct nonzero
challenges on one row. These are examples for the cleared equations.
A second write to the same column in `air.rs::build_helpers` would
replace the first. The column comparison in S9 rules out this alias.

### Guard probability

`solmath-stark-prover/src/prove.rs::prove_inner` calls
`prefix.rs::Mask::guard` after sampling queries. It takes the last two
C2 multipliers starting at base_cols + c2_ext_cols − 2, checks the
determinant and calls `ranks`. `PrefixColumns.columnGuard` tests that
determinant and the two spans of unit columns. `prefix.rs::padding` and
`ranks` take free indices j with `freeRow d (rowIdx (order reg j))`. Spare indices precede the mask block.
For o ordinary openings, k OOD points and q queries the heights are
5(o+k+1)+4q over M and o+k+4q over F. The mask observation occurs
only in the first matrix. `pointWeight` uses the doubled OOD x factors
for j/2 and multiplies odd columns by y. `fibreWeight` uses the doubled
line node for j/4 in channel j mod 4. `columns_iff` and `guard_iff` prove
equivalence to `Maps.Guard` at these mathematical inputs.
`IntervalMasking.runs_columns` uses the image of the entire free index set,
so reversing the iteration order preserves the span. `free_interval`,
`interval_columns` and `interval_guard` specialise this to the threshold
A+e. `interval_masking` applies `checked_masking` with the same pole
condition. `interval_guard_count` specialises `weighted_guard_count`.
For the retained `runs_can_leave_the_mask_observation_fixed` example
[128,255) at N=256, the selected indices [160,256) miss every free row.
The mask observation vanishes on free directions. The guard always fails.

`failure_probability` gives 1 − passRank · passBasis for two independent
nonempty finite uniform spaces. `weighted_guard_count` counts failures
on Ω × Digest⁴. Divide by |Ω| B⁴ for B = 2²⁵⁶. Each rank input is weighted
by its preimage count under `read` on Ω. Each multiplier coordinate
with residue i has multiplicity ⌊B/f⌋ + [i < B mod f] by
`reduce_frequency`, for f = (2³¹−1)⁵. To condition on successful public
sampling, take Ω to be the accepted streams including their unused blocks.
This counts the guard on external tapes even when execution stops earlier.
For independent uniform field components, `basis_count` gives
(f²−1)(f²−f) passing quadruples. No random matrix assumption enters.

### One attempt and a campaign

`PrefixIdeal.ideal` takes a public frame or a public sampler rejection.
It rejects on a failing guard and otherwise draws the common algebraic
messages and a fresh independent forest of labels. `ProofView` contains
the messages, three roots, positions, salts and unmerged sibling paths.
The folded tree uses index u/4 and the same depth as C1 and C2.
`commit.rs::commit_folded` pads to the full fibre count with salted
zero leaves. The depth correction at `e9b91cf9092` adds the last two
siblings to each folded path. `same_fold` proves repeated indices share
salts and paths. `ideal_eq` is exact equality with the external prover
under ideal commitments on a safe frame. `one_ideal` permits arbitrary
behaviour at a pole, including an early visible error, and a common
randomised continuation on good frames. It counts poles before any
filtering. A public guard or sampler rejection reproduced by the simulator
costs zero in that comparison.

`PrefixCampaign.one_proof` bounds the difference in acceptance probability
of every randomised Boolean test under the stated execution equalities
and wiring. With C = (cols−3)|FreeIndex d|+3N, l = cfg.links and
ρ = ⌈B/f⌉/B, the bound `loss` is

    ε = (s² + g(1+a+t))/B
      + (n² + m(a+q))/B
      + C ((B mod f)/B)^256
      + 2(2l+1)ρ.

Here n and q denote oracle budgets, separate from the row exponent and
query count above. The V2 references below are under `proofs/v2/lean436`.

| Comparison | Hypotheses and cost | V2 result |
|---|---|---|
| Private expansion | Fresh uniform 32-byte seed, one shared classical random oracle, causal secret batch. s labels contribute s²/B for collisions. g protected indices contribute g/B for zero checks and g(a+t)/B for guesses in a prior reads and t suffix reads. | `Priv/P10/Secret.lean`, `Lazy.Secret.one` and `cost`, with the entropy and oracle model in `proofs/v2/TRUST-V2.md` |
| Salt hiding and programming | `Lazy.Wiring` identifies the hidden word of every protected request and saved answers of public requests. n labels cost n²/B for collisions. m slots cost m(a+q)/B for guesses including unopened salts, with q suffix reads. | `P5/Session.lean`, `Lazy.rare`, `Lazy.agreement`. Payment instances include `Priv/P14/Measure.lean` (`report8_indep_unopened_salt`, `campaignPrivacy`) and `Priv/P16/SimOracle.lean`. |
| Private field sampler | Independent blocks for 256 counters per cell. `sampler_bound` charges C times the single-cell exhaustion probability. | `ZK/Sampler.lean`, `once`, generalised in `PrefixSampler` |
| Helpers | `atomLaw` bounds each event χ = g(λ) by ρ. `block_atoms` proves it for a uniform space splitting off each χ digest separately. Two repetitions each have 2l+1 targets. | `P4/Blocks.lean`, `RO.reduction`, `Sound/Numbers.lean`, `atom`, and `ZK/Composition.lean`, `union` |

The first term is V2’s seed-expansion distinguishing bound in the oracle
model. V2 uses a separate HKDF PRF assumption of 4(t+q)/2¹²⁸ for wallet
key derivation in `proofs/v2/compose/Withdrawal.lean`. That assumption
has no role in this proof sampler. `Source.fresh_campaign` bounds Q
steps by Qε via `compose` and V2's mixture lemma. It requires fresh
draws and the same budgets at every finite history, including the
retained oracle state. A statement-only simulator uses one public law,
frame generator and continuation common to all witnesses. The Lean
interface takes these as parameters. Its type alone cannot enforce how
the caller selected them.

## Rust-to-model refinement obligations

[AGREEMENT.md](AGREEMENT.md) maps the rule numbers and Lean definitions
to Rust at `9f25184162605bb57dbcc1c13e82cc3fd24a7229`.
`Differential.checks_iff` justifies the cached numerical decision on
the original 6,144 examples. All 3,114 accepts and 3,030 rejects match.
Both frozen payment descriptions register with 33 constraints and degree 27.

`Differential.full_iff` uses the numeric check on each parsed input of
[vectors/active.tsv](vectors/active.tsv). Of the 440 layout and flag
variants, both sides accept 142 and reject 298. Of the 11 LogUp cases,
the pin accepts 5 and Lean accepts 2. The three differences are
448 (both loads of column 28), 449 (both loads of column 27) and
450 (register 77 twice at LOGUP and in the tail). Across all 451, the pin
matches `Differential.pinned` exactly (147 accepts, 304 rejects). The pin
with only the S9 comparison inserted in the runner matches `full` exactly
(144 accepts, 307 rejects). Both versions match the original corpus.
These are differential tests. The refinement obligations are as follows.

1. **Bytes and registration.** Relate `view`, `decode`, `decode_instr`,
   `table_view`, `table_entries` and `encode` to the decoded fields and
   canonical encoding. Show that successful `register` via `validate`,
   `check_rowset`, `check_table`, `check_entry`, `check_runs`, `scope` and
   `scope_lanes`, including the additional S9 comparison, supplies
   `validOk`, `scopeOk` and `Scope`. For compressed copy runs, use
   the decoded order (side, lo, block) for entries, prove the grouped
   bytes agree with `compile_runs` and transport the result to `compileRuns`.
2. **Numerical check.** Show that `config_params`, `stark_config`,
   `model_params`, `ok128::derive`, `config_wf`, `wf_side`, `upper128` and
   `config_ok128` compute the same counts, ceilings, thresholds, field
   bounds and comparison as `cfgOf` and `Config.ok128`. Include the
   finite-width computations in `ok128::upper_le_pow2`.
3. **Interpreter.** Relate `check_publics`, `load_pub`, `pub_bit`,
   `scalar`, `run`, `lanes`, `selprod`, `rowsel`, `selsum`, `dots`,
   `do_pos2`, `do_logup`, `combine`, `evaluate` and `evaluate_pieces`
   to the environment, step, output lists and gated result. Prove the
   accumulator and reduction invariants for `window_values`, `side_sums`,
   `side_sums_runs`, `fraction` and `logup` against the field identities.
4. **Builders and public statement.** Match `fib_air` and `fibonacci`
   with each decoded `air.bin`. Match `payment_air_uncounted`,
   `payment_air_v1`, `copy_table`, `active_rowset`, `poseidon_params` and
   `Desc::fill_counts` with the fixture. For these two outputs,
   `to_v2_relation` supplies the equation in Lean. Relate the Rust
   `Desc::to_v2` liveness and stability checks to `upgrade`. Connect
   `validate_transition`, `encode_publics`, `publics_bytes` and
   `challenges_from_wide` to the public functions, ξ and challenges.
   Relate `terminal_f5w24` and `accum_inactive_and_mask_f` to the
   split-key reference equations and payment weights.
5. **Row order and weights.** Connect `Air::weights`, `Air::active_rows`,
   `AirWeights::accumulate`, `PointWeights::at_table_g`, `fibre_point`,
   `line_node` and `checked_geometry` to the coefficient permutation,
   `verifierZk`, mask contraction, query order and `Domain.geometry`.
6. **Acceptance and sampling.** Relate `verify`, `verify_inner`,
   `parse_and_scan`, `read_semantic`, `parse_record`, `round_eval`,
   `batch_claim`, `joint_base_g`, `line_sums_and_cubic_g`,
   `finish_relation_round_g`, `final_message_at_g` and `merged_merkle`
   to the ideal messages and acceptance predicate. Bind the frozen AIR
   identifier and public bytes in `seed`. Account for `Transcript::absorb`,
   `scalar_f`, `scalar_g`, `sample_affine_g`, `queries` and `sample_ood`,
   including bounded attempts and rejection. Transferring a fresh-tape
   result to Fiat–Shamir also needs the commitment and transcript security
   argument.
7. **Helper placement.** Relate the Rust S9 column comparison to
   `helperPair` on the pre-instruction tags. Account for
   early sumcheck failure at poles with `one_ideal`.
8. **Guard.** [SEEDED.md](SEEDED.md#a-guard-bound-from-selected-columns)
   selects the minors, gives the field and node degree calculations
   and shows the conditional atom bounds. For independent blocks given
   public sampler success, the calculation bounds guard failure by
   0.62337% for the two original demos and 0.27976% for the original
   1,024-row allowlist. `Minors.demo` and `Minors.allowlist` prove the
   implications from the stated `Descent` and cost hypotheses. The
   mask determinant is one by `Minors.mask_det`. The base and spare
   evaluations use `minors.rs`. Constructing `Descent` requires
   the specific conditioned block space, corrected nodes, embeddings
   and cleared determinant polynomial. Transfer to Rust requires
   `GuardInput` agreement and correctness of `rank`.
9. **Seeded source.** [SEEDED.md](SEEDED.md) maps the hash inputs,
   column order, transcript, guard, errors and publication to Rust
   at `cb5639c359f`. The module names below refer to declarations in
   `StarkGen.Zk.Prefix.Seeded`.
   * `SeededTrace.shared_execution` proves `Source.execution` for the
     joint cached model under `formatted`. `SeededExpansion.expansion`
     proves `Source.expansion` for the private batch. `SeededCoins.challengeLaw`
     proves the challenge law on the uniform public stream.
   * `SeededSession.programmed` proves `Source.programming` for the
     column session given `Lazy.Wiring`. `SeededSession.filled_law`
     produces independent base digits and full extension entries.
     `SeededProof.rendering` reduces the rendering equality to
     `frameAt` on good streams and keeps the actual response on poles.
   * `SeededFilled.filled_one` and `filled_campaign` specialise the
     comparison to the table-free half layouts and remove the pole
     allowance. [The numerical terms](SEEDED.md#exact-distance-for-the-shared-cache-model)
     use the prior and suffix read budgets at every history.
   * `Arrays.direct_one` fixes the slot layout and converts a pointwise
     session comparison on the two input arrays to `renders`.
     `Arrays.draw_campaign` composes the comparison for fresh proofs
     with a first-exhaustion sampler and a history parameter. The masked
     entry point returns Guard on rank failure even inside the retry
     wrapper (`Control.rank_abort`). See [the source obligations](SEEDED.md#refinement-required-for-the-rust-statement)
     for the remaining transcript, observation and history equalities.

## Compilation evidence

The paired files in [receipts](../../receipts/) give module, exit code,
elapsed seconds, peak RSS in KiB, swap count, source SHA-256 and the
printed axioms. Times here sum the individual commands including earlier
failures. The final invocation of each active-row target exited zero. The only dependencies
reported by the axiom queries are subsets of `propext`, `Classical.choice`
and `Quot.sound`.

| Receipt | Source commit | Invocations | Elapsed s | Peak KiB | Swaps |
|---|---|---:|---:|---:|---:|
| clean | `c18cf9a92d7` | 420 | 885.35 | 4559040 | 0 |
| format2 | `4625f9c78d8` | 51 | 138.21 | 3845916 | 0 |
| table-free | `a2a7830e384` | 13 | 35.00 | 3870140 | 0 |
| payment | `b0dc702e140` | 22 | 72.49 | 3872000 | 0 |
| frozen | `93ceacf19dc` | 348 | 1964.10 | 6237248 | 0 |
| prefix | `7bb98acd067` | 154 | 351.72 | 3834000 | 0 |

### Payment replay and clean closure

The [focused model run](../../receipts/model-runs.tsv) at `c05f0e2b7bd`
checked the changed modules and importers since `9103de6afe3`, including
`PaymentRegistered`, `PaymentEquality`, `PaymentFrozen`, `hand_bounds`,
all three Fibonacci registrations and `Differential`. All 534 commands
exited zero in 1950.65 s summed, peak 5196608 KiB and zero swaps.

The [clean closure](../../receipts/closure-runs.tsv) at the same source
revision started with an empty object directory. All 212 StarkGen modules
and their local dependencies compiled once, 541 modules in total.
The final [headline queries](../../receipts/closure-headlines.txt)
ran against those objects. The complete run exited zero in 1683.74 s
wall time, peak 5204564 KiB and zero swaps. The 11 headline lines in
[closure-axioms.tsv](../../receipts/closure-axioms.tsv) each give
`propext`, `Classical.choice` and `Quot.sound`. In both runs the
6,144-row and 451-row differential outputs matched the committed files.

### Focused seeded comparisons

The [seeded run](../../receipts/seeded-runs.tsv) at `e9b91cf9092`
postdates the clean run. It includes the folded path correction and
its importers. The 26 final commands exited zero in 67.76 s summed,
peak 3841292 KiB and zero swaps. The [axiom lines](../../receipts/seeded-axioms.tsv)
cover the new comparisons and the dependent masking and campaign results.
The [receipt guide](../../receipts/README.md) records the earlier edits
and the optimised determinant check.

### Active-row build

The [Lean invocations](../../receipts/active-runs.tsv) are ordered by
execution. The source hash on each row identifies the exact input, including
development attempts. The final compiles of the 252 targets
total 769.86 seconds with peak 4,547,296 KiB and zero swaps. The 322
invocations including 16 exit-1 attempts total 929.34 seconds. Each
compile used `timeout 900 lake env lean -j1 -M7000 -DElab.async=false` in
a separate scope with MemoryHigh 6 GiB, MemoryMax 8 GiB and MemorySwapMax 0.
The [862 printed results](../../receipts/active-axioms.tsv) use only
subsets of `propext`, `Classical.choice` and `Quot.sound`. The
[original scope results](../../receipts/active-gate-axioms.tsv) preserve
the 14 prints for Model and IntervalMessages before adding the comparison.

| Rows | Change | Source | Exits 0 / 1 | Wall s | Peak KiB | Swaps |
|---|---|---|---:|---:|---:|---:|
| 1–222 | Active gates | `72ef1c6e6bd` | 212 / 10 | 520.90 | 4547296 | 0 |
| 223–270 | Helper columns | `8574f9269a0` | 46 / 2 | 118.27 | 3856296 | 0 |
| 271–314 | Masking | `0ff408ed21b` | 40 / 4 | 98.44 | 3841308 | 0 |
| 315–322 | Differential and payment hints | `1235ff4bd60` | 8 / 0 | 191.73 | 3276840 | 0 |

| Focused Lean target | Exit | Wall s | Peak KiB | Swaps |
|---|---:|---:|---:|---:|
| Bytecode.Model before S9 addition | 0 | 2.42 | 3850796 | 0 |
| Bytecode.Model with S9 addition | 0 | 2.92 | 3856296 | 0 |
| Bytecode.ActiveGate | 0 | 1.78 | 3250896 | 0 |
| Bytecode.Total | 0 | 3.18 | 3265460 | 0 |
| Bytecode.ActiveRows | 0 | 3.15 | 3248592 | 0 |
| Zk.IntervalMessages | 0 | 5.19 | 3585020 | 0 |
| Bytecode.HelperColumns | 0 | 1.25 | 3233416 | 0 |
| Bytecode.PrefixColumns | 0 | 2.14 | 3560124 | 0 |
| Bytecode.PrefixRank | 0 | 3.74 | 3552660 | 0 |
| Bytecode.PrefixFrequency | 0 | 1.61 | 3569040 | 0 |
| Bytecode.PrefixPlacement | 0 | 2.72 | 3841308 | 0 |
| Bytecode.IntervalMasking | 0 | 1.98 | 3821376 | 0 |
| Bytecode.Differential | 0 | 161.53 | 3235712 | 0 |

Earlier failures include missing compiled import companions and
`P10.Secret`, resolved by supplying the matching cache files and source.
The proof edits include an explicit finite instance for `FreeIndex`,
a direct image-of-range proof for `runs_columns` and an explicit final
inequality in `scope_distinct`. All final target exits are zero. No
invocation reached the timeout. The focused payment checks covered
`WalkCertificate`, `PaymentV2`, `PaymentHints`, both Rust fixtures and
`--check` for `payment_walk.py`, `freeze.py` and `packed_proof.py`.
The clean closure above includes the full frozen payment chain on this model.

The [Rust invocations](../../receipts/active-rust.tsv) used the same caps
and timeout. `differential_source.py` emitted a standalone registration
runner with SHA-256
`970ce8e6f2f8461b651781eaa36e2207700a007b92883d61c8a92be87d4c239a`.
`rustc --edition=2021 -O -C codegen-units=1` exited 0 in 1.58 s at
179036 KiB. The comparison exited 0 in 0.04 s at 6688 KiB. Both had zero
swaps. See [AGREEMENT.md](AGREEMENT.md) for the corpus hashes and formats.

### Earlier builds

The [prefix runs](../../receipts/prefix-runs.tsv) used the same caps,
thread count and timeout as the frozen receipts. The checks reused the
compiled dependency cache and built missing modules individually.
The final invocations of all 121 targets exited zero in 247.91 s total.
The 24 new source files account for 57.13 s with a peak of 3829544 KiB.
Their 58
[printed results](../../receipts/prefix-axioms.tsv) each list
`propext`, `Classical.choice` and `Quot.sound`. The 30 earlier exit-1
rows include a missing `Sound.Semantic` import resolved from the prior
closure. Definitional comparison in `columns_iff` exhausted the heartbeat
budget after 21.29 s. Rewriting by the two pointwise column equalities
under function extensionality replaced that comparison.

The frozen receipts cover focused invocations with `lake env lean -j1`,
`timeout 900`, a 6 GiB high watermark, an 8 GiB limit and no swap.
They include missing imports, development attempts and the temporary
sort diagnostic `Probe.lean` (exit 1). The last successful invocations
of the 297 source modules total 1389.27 s and peak at 5187080 KiB.
The 842 printed results are in [frozen-axioms.tsv](../../receipts/frozen-axioms.tsv).
Module hashes in [frozen-runs.tsv](../../receipts/frozen-runs.tsv) identify
the corresponding source versions.

| Focused target | Source commit | Exit | Seconds | Peak KiB | Swaps |
|---|---|---:|---:|---:|---:|
| PaymentDecode | `9103de6afe3` | 0 | 22.53 | 3367744 | 0 |
| PaymentRegistered | `9103de6afe3` | 0 | 74.94 | 5187080 | 0 |
| PaymentEquality | `9103de6afe3` | 0 | 9.26 | 3676992 | 0 |
| PaymentFrozen | `9103de6afe3` | 0 | 2.18 | 3891056 | 0 |
| Differential | `a95b0308e2c` | 0 | 18.54 | 3240024 | 0 |
| PrefixMessages | `93ceacf19dc` | 0 | 1.74 | 3560264 | 0 |

The first v1 lookup walk was interrupted after 53.02 s at 6237248 KiB.
`Cert.restored` proves the packed block preserves registers below 167.
A balanced join for that block exceeded the heartbeat limit. Matching
the block association reduced the lookup checks to 9.12 s and 13.17 s.
Direct reduction of the library sort and a single large entry-list join
failed. The fuel-based sort certificate and compositional `Wire.Sequence`
proofs replace them. The table check uses tag partitions. Comparing
concrete layouts by reduction exhausted the heartbeat limit after
85.24 s. `layout_eq` compares tables and fingerprint functions symbolically.
The PMF comparison uses a common finite function instance via `drawMasks`.

The Rust vector driver compiled in 1.10 s at 162988 KiB after adding
the entry record's copy derives. The comparison runner compiled in
2.12 s at 171636 KiB and executed in 0.03 s at 6336 KiB. These optimized
commands exited zero with zero swaps.

The clean closure had 418 successful modules in 883.09 s. The first
`P4.Honest` attempt lacked the ZK sources. Adding them allowed a resume
from the existing objects. `Bytecode.Headlines` added the remaining
axiom queries. Subsequent targets reused checked imports. The Fibonacci
bound rewrites `Nat.choose_two_right` before numeric comparison. Comparing
the full payment records reached the recursion limit. Proving the nine
projections separately and simplifying the helper sum resolved it.

## Exact theorem statements

The following are the declaration headers from the indicated files,
with the relevant section variables and local notation. Names are in
`StarkGen.Bytecode` unless indicated otherwise.

### Scoped.lean and Model.lean

```lean
open V2.Sound StarkGen.IOP
variable {B E K I₂ : Type} [Field B] [Field E] [Field K]

theorem registered_sound_scope (d : Description) (hreg : Registered d) (scope : Scope d)
    [Fintype E] [Fintype K] (pub : ℕ → E) (bit : ℕ → Bool) (ξ : E) [Fintype I₂]
    (D : IOP.Geometry (cfgOf d) I₂ B E K) (zk : ZkWeights (cfgOf d) E K)
    (m : Finset E) [Nonempty (Outside m)] [Nonempty (StarkGen.Sample (cfgOf d) I₂)]
    (p : Strategy (IOP.Game (cfgOf d) D m)) (scan : IOP.Scan I₂)
    (P : IOP.Prover (cfgOf d) D m)
    (C : IOP.Codes (cfgOf d) D) (mask : MaskDegree zk)
    (protocol : ∀ r, IOP.ProtocolFields (cfgOf d) D (airOf d pub bit ξ D zk) m
      (IOP.run (cfgOf d) D m P r) r p (rowBits (dim hreg.1)).symm (layoutOf d bit))
    (len : Fintype.card I₂ = (configOf d).N₂)
    (hf : Nat.card E = (2 ^ 31 - 1) ^ 5) (hg : Nat.card K = (2 ^ 31 - 1) ^ 10)
    (hm : m.card = 2 ^ 31 - 1) :
    prob (event fun r : IOP.Coins (cfgOf d) D m =>
      IOP.Unexplained (cfgOf d) D (airOf d pub bit ξ D zk) m (IOP.run (cfgOf d) D m P r) r scan
        (Equiv.refl _) (relOf d pub bit ξ D zk)) ≤ 1 / 2 ^ 128

theorem registered_error (d : Description) (hreg : Registered d) (scope : Scope d)
    [Fintype E] [Fintype K] (pub : ℕ → E) (bit : ℕ → Bool) (ξ : E) [Fintype I₂]
    (D : Geometry (cfgOf d) I₂ B E K) (zk : ZkWeights (cfgOf d) E K)
    (m : Finset E) [Nonempty (Outside m)] [Nonempty (StarkGen.Sample (cfgOf d) I₂)]
    (scan : Scan I₂) (P : Prover (cfgOf d) D m)
    (C : Codes (cfgOf d) D) (mask : MaskDegree zk)
    (len : Fintype.card I₂ = (configOf d).N₂)
    (hf : Nat.card E = (2^31-1)^5) (hg : Nat.card K = (2^31-1)^10)
    (hm : m.card = 2^31-1) :
    prob (event fun r : Coins (cfgOf d) D m =>
      Unexplained (cfgOf d) D (airOf d pub bit ξ D zk) m (IOP.run (cfgOf d) D m P r) r scan
        (Equiv.refl _) (relOf d pub bit ξ D zk)) ≤ ErrorBound (cfgOf d)

theorem registered_model (d : Description) (hreg : Registered d) (scope : Scope d)
    [Fintype E] [Fintype K] (pub : ℕ → E) (bit : ℕ → Bool) (ξ : E) [Fintype I₂]
    (D : Geometry (cfgOf d) I₂ B E K) (zk : ZkWeights (cfgOf d) E K)
    (m : Finset E) [Nonempty (Outside m)] [Nonempty (StarkGen.Sample (cfgOf d) I₂)]
    (scan : Scan I₂) (P : Prover (cfgOf d) D m)
    (C : Codes (cfgOf d) D) (mask : MaskDegree zk)
    (len : Fintype.card I₂ = (configOf d).N₂)
    (hf : Nat.card E = (2^31-1)^5) (hg : Nat.card K = (2^31-1)^10)
    (hm : m.card = 2^31-1) :
    prob (event fun r : Coins (cfgOf d) D m =>
      Unexplained (cfgOf d) D (airOf d pub bit ξ D zk) m (IOP.run (cfgOf d) D m P r) r scan
        (Equiv.refl _) (relOf d pub bit ξ D zk)) ≤ 1 / 2^128

open V2.Sound.Record (excluded excluded_size)
open scoped V2.Sound.Concrete
open StarkGen.Domain
section
variable (d : Description) (reg : Registered d)
local notation "I" => Last (depthOf d reg)
local notation "D₀" => geometry (cfgOf d) (depthOf d reg)

theorem registered_concrete (scope : Scope d) (pub : ℕ → F) (bit : ℕ → Bool) (ξ : F)
    (scan : IOP.Scan I) (P : IOP.Prover (cfgOf d) D₀ excluded) :
    prob (event fun r : IOP.Coins (cfgOf d) D₀ excluded =>
      IOP.Unexplained (cfgOf d) D₀ (airOf d pub bit ξ D₀ (verifierZk d)) excluded
        (IOP.run (cfgOf d) D₀ excluded P r) r scan (Equiv.refl _)
        (relOf d pub bit ξ D₀ (verifierZk d))) ≤ 1 / 2^128
end
```

### Active-row gates and interval specialisation

From `ActiveGate.lean`, `Total.lean`, `ActiveRows.lean`, `Prefix.lean` and
`StarkGen/Zk/IntervalMessages.lean`. The section variables below include
the charge and interval bounds only where the declaration uses them.

```lean
namespace StarkGen.Bytecode
variable {B E K I₂ : Type} [Field B] [Field E] [Field K] {d : Description} {n : ℕ}
local notation "cfg" => cfgOf d

theorem below_step (A : ℕ) (h : A < 2^(n+1)) (x : Fin (n+1) → E) :
    below A x = stepBit (A.testBit n) (x 0)
      (below (A % 2^n) (fun i : Fin n => x i.succ))

theorem below_half (x : Fin (n+1) → E) : below (2^n) x = 1 - x 0

theorem below_degree (A : ℕ) (ha : A ≤ 2^n) (x : Fin n → E) (i : Fin n) :
    Slice (g A i) (fun t => below A (Function.update x i t))

theorem run_degree (rs : List (ℕ × ℕ)) (ok : orderedRows n rs = true)
    (x : Fin n → E) (i : Fin n) (m : ℕ) (charge : aligned rs (n-i.val) = false → 1 ≤ m) :
    Slice m (fun t => runGate rs (Function.update x i t))

theorem below_bool (A j : ℕ) (ha : A ≤ 2^n) (hj : j < 2^n) :
    below A (bitPt n j : Fin n → E) = if j < A then 1 else 0

theorem run_bool (rs : List (ℕ × ℕ)) (ok : orderedRows n rs = true)
    (j : ℕ) (hj : j < 2^n) :
    runGate rs (bitPt n j : Fin n → E) = if containsRow rs j then 1 else 0

variable {F : Type} [Field F]

theorem unused_opening (hv : validOk d = true) (hm : d.masked = true)
    {x y : ℕ} (hx : containsRow (intervals d) x = true) (hy : freeRow d y)
    (lt : y < 2^d.shape.n) (i : ℕ) (hi : i < d.shape.nOpen) :
    eqAt d.shape.n (openPt _ (d.openingAt i) (bitPt _ x)) y = (0:F)

theorem padding_iff (hm : d.masked = true) (r : IOP.Row cfg) :
    padding d r = false ↔ containsRow (intervals d) (rowIdx r) = true

theorem interval_charge (A : ℕ) (hm : d.masked = true) (hi : intervals d = [(0,A)])
    (i : Fin d.shape.n) : gateDegree d i.val = g A i

theorem interval_result (A : ℕ) (hm : d.masked = true) (hi : intervals d = [(0,A)])
    (e : Env E) : result d e = intervalResult A d e

theorem prefix_result (hv : validOk d = true) (hm : d.masked = true)
    (hi : d.interval = false) (hr : d.activeRuns = false) (e : Env E) :
    result d e = (1 - e.alpha 0) *
      (eqZeta d e * combine (e.ch d.protocol.thetaIndex) (run d e).cs + (run d e).ss.sum)

theorem prefix_charge (hm : d.masked = true) (hi : d.interval = false)
    (hr : d.activeRuns = false) (i : Fin d.shape.n) :
    gateDegree d i.val = if i.val = 0 then 1 else 0

variable (A : ℕ) (ha : 0 < A ∧ A < 2^(cfgOf d).n)
    (pub : ℕ → E) (bit : ℕ → Bool) (ξ : E)
    (tr : IOP.Trace (cfgOf d) E) (z : IOP.Challenges E) (θ : E)
    (ζ : Fin (cfgOf d).n → E) (μ η : E) (D : IOP.Geometry (cfgOf d) I₂ B E K)

theorem interval_air (hm : d.masked = true) (hi : intervals d = [(0,A)]) :
    airOf d pub bit ξ D (prefixZk d) = intervalAir A d pub bit ξ D (prefixZk d)

theorem interval_total [Fintype E] (hf : Nat.card E = (2^31-1)^5)
    (hs : scopeOk d = true) :
    let p := maskPoly (d := d) (tr ⟨_,mask_column hs⟩)
    (intervalAir A d pub bit ξ D (prefixZk d)).maskTotal tr =
      (2:E)^((cfg).n-1) * ∑ i, (p i 0 + p i 1)

include ha in
theorem interval_summand_degree (hv : validOk d = true) (h11 : s11 d = true)
    (charge : ∀ j : Fin (cfg).n,
      max ((walk d).cdeg j.val + 1) ((walk d).sdeg j.val) + g A j ≤ (cfg).dR)
    (x : Fin (cfg).n → E) (i : Fin (cfg).n) :
    Slice (cfg).dR (fun t => intervalSummand (d := d) (K := K)
      A pub bit ξ tr z θ ζ μ η (Function.update x i t))

include ha in
theorem interval_contraction (hv : validOk d = true) (hs : scopeOk d = true)
    (h8 : s8 d = true) (h9 : s9 d = true) :
    let H := intervalAir A d pub bit ξ D (prefixZk d)
    let rows := fun b => (ofFn (cfg).lanes (H.rows z tr ((rowBits (dim hv)).symm b))).eval θ
    (∑ b : IOP.Bits cfg, intervalSummand (d := d) (K := K)
      A pub bit ξ tr z θ ζ μ η (boolPt b)) =
      H.maskTotal tr + (ofFn ((cfg).helpers + 1) (Fin.cons
        (contract ζ rows (cfg).n (fun _ => false)) (H.sums tr))).eval μ * η

theorem interval_terminal (hs : scopeOk d = true)
    (x : Fin (cfg).n → E) (pts : Fin (cfg).k → E) :
    let H := intervalAir A d pub bit ξ D (prefixZk d)
    intervalSummand (d := d) (K := K) A pub bit ξ tr z θ ζ μ η x =
      H.terminal z θ ζ μ η x (trueClaims cfg D H tr x pts)
end StarkGen.Bytecode
```

The abstract tape instance takes the two surjections and the terminal
and batch identities as inputs. The registered instance below constructs
them from the column ranks and the valid witnesses.

```lean
namespace StarkGen.Zk
open V2.ZK
variable {M F Y : Type} [Field M] [Field F] [Fintype M] [Fintype F]
variable {n d a e l h p q : ℕ}
local notation "I" => Fin n
local notation "J" => Fin d
local notation "X" => Fin (2^n) → F
local notation "O" => Fin (p+4*q) → F
local notation "P" => (Fin l → Fin (2^n-a-e) → M) × (Fin h → Fin (2^n-a-e) → F)
local notation "A" => Fin (l+h) → O
local notation "S" => Fin (2^n-n*(d+1)) → F
local notation "D" => Fin (p-1+4*q) → F
local notation "R" => Rounds F I J
local notation "Z" => Masks F I J
local notation "Q" => X × X
local notation "c" => (2:F)^(n-1)
local notation "b" => fun i : I => (2:F)^(n-1-Fin.val i)

theorem interval_fixedTape (hn : 0 < n) (ha : 0 < a ∧ a+e < 2^n)
    (hp : 1 ≤ p) (two : (2:F) ≠ 0)
    (u v w y : F) (det : u*y ≠ v*w)
    (pad : P →+ A) (active : A) (offset : P → I → J → F)
    (spare : S →+ D) (selected : Z → D) (mask : Z → F)
    (T : X →+ O) (other : P → Z → S → Q)
    (terminal : A → R → F) (aggregate : A → D → F → O × O)
    (render : View A R D F O Q → Y)
    (paddingRank : Function.Surjective pad) (spareRank : Function.Surjective spare)
    (endClaim : ∀ r m, mask m = terminal (pad r + active)
      (roundMap c b m + (0, offset r)))
    (batch : ∀ r m s, project T (uvBasis u v w y det) (other r m s) =
      aggregate (pad r + active) (spare s + selected m) (mask m)) :
    real pad active c b offset spare selected mask T (uvBasis u v w y det) other render =
      simulate T (uvBasis u v w y det) terminal aggregate render
end StarkGen.Zk
```

### HandPayment.lean and PaymentSound.lean

```lean
namespace Payment
local notation "pay" => payment_description
local notation "cfg" => cfgOf payment_description
variable {B E K I₂ : Type} [Field B] [Field E] [Field K]
section
variable (pub : ℕ → E) (bit : ℕ → Bool) (ξ : E) (D : IOP.Geometry cfg I₂ B E K)
    (zk : ZkWeights cfg E K)

theorem expanded_eq_hand (reg : Registered pay) :
    expanded pub bit ξ D zk reg = hand pub bit ξ D zk reg

theorem hand_bridge [Fintype E] (hf : Nat.card E = (2^31-1)^5)
    (reg : Registered pay) (scope : Scope pay) :
    NKBridge pub bit ξ D zk reg (hand pub bit ξ D zk reg)
end

theorem original_bound : ErrorBound v2 ≤ 7/10 * unit133

theorem current_bound : ErrorBound cfg < 701/1000 * unit133

theorem payment_sound (reg : Registered pay) (scope : Scope pay)
    [Fintype E] [Fintype K] (pub : ℕ → E) (bit : ℕ → Bool) (ξ : E) [Fintype I₂]
    (D : IOP.Geometry cfg I₂ B E K)
    (m : Finset E) [Nonempty (Outside m)] [Nonempty (StarkGen.Sample cfg I₂)]
    (scan : IOP.Scan I₂) (P : IOP.Prover cfg D m)
    (C : IOP.Codes cfg D) (len : Fintype.card I₂ = 524288)
    (hf : Nat.card E = (2^31-1)^5) (hg : Nat.card K = (2^31-1)^10)
    (hm : m.card = 2^31-1) :
    prob (event fun r : IOP.Coins cfg D m =>
      IOP.Unexplained cfg D (handLogical pub bit ξ D paymentZk) m (IOP.run cfg D m P r) r scan
        (Equiv.refl _) (handRelation pub bit ξ D paymentZk)) < 701/1000 * unit133

section
variable (reg : Registered pay)
local notation "D₀" => geometry cfg (depthOf pay reg)

theorem payment_concrete (scope : Scope pay) (pub : ℕ → F) (bit : ℕ → Bool) (ξ : F)
    (scan : IOP.Scan (Last (depthOf pay reg))) (P : IOP.Prover cfg D₀ excluded) :
    prob (event fun r : IOP.Coins cfg D₀ excluded =>
      IOP.Unexplained cfg D₀ (handLogical pub bit ξ D₀ paymentZk) excluded
        (IOP.run cfg D₀ excluded P r) r scan (Equiv.refl _)
        (handRelation pub bit ξ D₀ paymentZk)) < 701/1000 * unit133
end
end Payment
```

### Schedule.lean and Prefix.lean

```lean
section
variable {F : Type} [CommRing F] (d : Description) (e : Env F) (s : State F)

theorem lanes_expansion (dst : ℕ) (ts : List (ℕ × SRef × Gate)) :
    step d e s (.lanes dst ts) =
      s.set dst (ts.map fun q => sref e q.2.1 * selected e s q).sum

theorem compile_entries (tb : Table) :
    ((compileRuns tb).flatMap CopyRun.expand).Perm tb.entries

theorem registered_schedule (h : Registered d) (hr : d.runs = true) :
    d.schedule = d.tables.map compileRuns

theorem tampered_schedule (hr : d.runs = true) (bad : d.schedule ≠ d.tables.map compileRuns) :
    ¬ Registered d

theorem registered_logup {tb : Table} {rs : List CopyRun} {j : ℕ}
    (h : Registered d) (hr : d.runs = true) (ht : d.tables[j]? = some tb)
    (hs : d.schedule[j]? = some rs) (z hi lo : ℕ → F) (act lam chi v : F) :
    logupFinal tb (runSide rs (entryVal tb z hi lo lam))
      (runSide rs (fun a => hi a.block * lo a.lo * condVal e a)) act chi v =
      logupOut tb e z hi lo act lam chi v
end

section
variable {B E K I₂ : Type} [Field B] [Field E] [Field K] {d : Description}
local notation "cfg" => cfgOf d

theorem mask_contraction (D : IOP.Row cfg → E) (x : Fin (cfg).n → E) :
    (∑ r, D r * (prefixZk d (K := K)).weight x r) =
      ∑ i, maskPoly (d := d) D i (x i)

theorem prefix_total [Fintype E] (hf : Nat.card E = (2^31-1)^5)
    (hs : scopeOk d = true) (pub : ℕ → E) (bit : ℕ → Bool) (ξ : E)
    (D : IOP.Geometry cfg I₂ B E K) (t : IOP.Trace cfg E) :
    let p := maskPoly (d := d) (t ⟨_,mask_column hs⟩)
    (airOf d pub bit ξ D (prefixZk d)).maskTotal t =
      (2:E)^((cfg).n-1) * ∑ i, (p i 0 + p i 1)
end
```


### Frozen payments in StarkGen.Bytecode.Payment

From `PaymentDecode.lean`, `PaymentHelpers.lean`, `PaymentRegistered.lean` and `PaymentEquality.lean`.

```lean
open Wire
local notation "pay" => payment_description
local notation "cfg" => cfgOf payment_description

theorem length1 : bytes1.length = 9260

theorem length2 : bytes2.length = 8967

theorem decode_v1 : Decodes bytes1 payment_description

theorem decode_v2 : Decodes bytes2 paymentV2

theorem frozen_s9_v1 :
    Wire.Decodes bytes1 payment_description ∧
    helperSources payment_description W1.s254 ∧ s9 payment_description = true

theorem frozen_s9_v2 :
    Wire.Decodes bytes2 paymentV2 ∧
    helperSources paymentV2 W2.s253 ∧ s9 paymentV2 = true

theorem registered_v1 : Registered pay

theorem registered_v2 : Registered paymentV2

theorem scope_v1 : Scope pay

theorem scope_v2 : Scope paymentV2

variable {B E K I₂ : Type} [Field B] [Field E] [Field K]

variable (pub : ℕ → E) (bit : ℕ → Bool) (ξ : E) (D : IOP.Geometry cfg I₂ B E K)
    (zk : ZkWeights cfg E K)

theorem same_air : airOf paymentV2 pub bit ξ D zk = airOf pay pub bit ξ D zk

theorem to_v2_relation : relOf paymentV2 pub bit ξ D zk = relOf pay pub bit ξ D zk
```

From `PaymentFrozen.lean` with the concrete fields and domain.

```lean
open V2.Sound
open V2.Sound.Record (excluded excluded_size)
open scoped Classical V2.Sound.Concrete
open StarkGen.Domain
local notation "pay" => payment_description
local notation "cfg" => cfgOf payment_description
local notation "I" => Last (depthOf pay registered_v1)
local notation "D₀" => geometry cfg (depthOf pay registered_v1)

local instance : Nonempty (Sample cfg I) := sample_exists pay registered_v1

def error (A : IOP.Air cfg I F G) (R : IOP.Relation cfg M F)
    (scan : IOP.Scan I) (P : IOP.Prover cfg D₀ excluded) : ℚ :=
  prob (event fun r : IOP.Coins cfg D₀ excluded =>
    IOP.Unexplained cfg D₀ A excluded (IOP.run cfg D₀ excluded P r) r scan (Equiv.refl _) R)

def Bounds (x : ℚ) : Prop := x ≤ 1 / 2^128 ∧ x < 701/1000 * unit133

variable (pub : ℕ → F) (bit : ℕ → Bool) (ξ : F)
  (scan : IOP.Scan I) (P : IOP.Prover cfg D₀ excluded)

theorem hand_bounds :
    Bounds (error (handLogical pub bit ξ D₀ paymentZk) (handRelation pub bit ξ D₀ paymentZk) scan P)

theorem payment_v1_sound :
    Wire.Decodes bytes1 pay ∧
    Bounds (error (airOf pay pub bit ξ D₀ (verifierZk pay))
      (relOf pay pub bit ξ D₀ (verifierZk pay)) scan P)

theorem payment_v2_sound :
    Wire.Decodes bytes2 paymentV2 ∧
    Bounds (error (airOf paymentV2 pub bit ξ D₀ (verifierZk paymentV2))
      (relOf paymentV2 pub bit ξ D₀ (verifierZk paymentV2)) scan P)
```

### Numeric reuse in StarkGen.Bytecode.Differential

From `Differential.lean`.

```lean
theorem checks_iff (d : Description) (hp : params d = params (Fibonacci.vector 10 13 21)) :
    checks d = true ↔ Registered d ∧ Scope d

theorem full_iff (d : Description) : full d = true ↔ Registered d ∧ Scope d
```

### Fixed tape in StarkGen.Zk.Prefix

From `PrefixMessages.lean`. The descriptions and public parameters are
fixed outside the independent uniform draws.

```lean
open Bytecode
variable {M F : Type} [Field M] [Field F] [Algebra M F]
variable [Fintype M] [Fintype F]
variable {d : Description}
local notation "cfg" => cfgOf d

theorem distribution_eq (hm : d.masked = true) (hf : Nat.card F = (2^31-1)^5)
    (t : Tape d M F) (ok : t.toMaps.Guard) (pack : Packing d t)
    (pub : Public cfg M F) (b : Prover d M F) (w : IOP.Witness cfg M) :
    distribution t ok pub b w = view t ok pub b w

theorem witness_masking {K I : Type} [Field K]
    (reg : Registered d) (scope : Scope d) (hm : d.masked = true)
    (hf : Nat.card F = (2^31-1)^5)
    (input : ℕ → F) (bit : ℕ → Bool) (ξ : F) (D : IOP.Geometry cfg I M F K)
    (t : Tape d M F) (r : Coins cfg F) (ok : t.toMaps.Guard)
    (pack : Packing d t) (sem : Semantic d reg t) (pub : Public cfg M F)
    (build : IOP.Witness cfg M → Helpers cfg → Column cfg F)
    (bal : ∀ w, IOP.Valid cfg (relOf d input bit ξ D (verifierZk d)) w →
      Balanced d input bit ξ t r build w)
    (w w' : IOP.Witness cfg M)
    (hw : IOP.Valid cfg (relOf d input bit ξ D (verifierZk d)) w)
    (hw' : IOP.Valid cfg (relOf d input bit ξ D (verifierZk d)) w') :
    distribution t ok pub (proverOf d input bit ξ t r build) w =
      distribution t ok pub (proverOf d input bit ξ t r build) w'
```

### Registered PREFIX statements in StarkGen.Zk.Prefix

The following are declaration headers with their section parameters.
The shared imports provide the Bytecode and V2 names.

```lean
open Bytecode
variable {d : Description} {M F : Type} [Field M] [Field F] [Algebra M F]
local notation "cfg" => cfgOf d

theorem coefficient_permutation (reg : Registered d) :
    Function.Bijective (fun j : Fin (2^(cfgOf d).n) =>
      (rowOf (logicalIndex d j.val) : IOP.Row (cfgOf d)))

theorem reserved (reg : Registered d) (hm : d.masked = true) :
    (cfg).base + 3 ≤ (cfg).cols ∧ d.protocol.maskCol + 1 = (cfg).cols ∧
    (cfg).n * ((cfg).dR+1) ≤ 2^(cfg).n

theorem position (reg : Registered d) (hm : d.masked = true)
    (i : Fin (cfg).n) (j : Fin ((cfg).dR+1)) :
    ((order reg).symm (maskIndex d i j)).val =
      start cfg + i.val * ((cfg).dR+1) + j.val

variable (reg : Registered d) (a : Draw (cfgOf d) M F)

theorem packing (hm : d.masked = true) : Packing d (tape reg a)

theorem semantic : Semantic d reg (tape reg a)
```

```lean
variable {d : Description} {M F K I : Type} [Field M] [Field F] [Algebra M F] [Field K]
local notation "cfg" => cfgOf d
variable (input : ℕ → F) (bit : ℕ → Bool) (ξ : F)
    (D : IOP.Geometry (cfgOf d) I M F K)
local notation "R" => relOf d input bit ξ D (verifierZk d)

theorem balanced_empty (reg : Registered d) (sc : Scope d) (hm : d.masked = true)
    (emb : D.b = algebraMap M F) (ht : d.tables.length = 0)
    (t : Tape d M F) (z : Coins cfg F)
    (w : IOP.Witness cfg M) (hw : IOP.Valid cfg R w) :
    Balanced d input bit ξ t z 0 w

variable (u : Placement d) (w : IOP.Witness (cfgOf d) M)
local notation "T" => IOP.liftTrace (cfgOf d) D w

theorem balanced_table [Fintype F] (hf : Nat.card F = (2^31-1)^5)
    (reg : Registered d) (sc : Scope d) (hm : d.masked = true)
    (emb : D.b = algebraMap M F) (t : Tape d M F) (c : Coins cfg F)
    (safe : noPoles d bit T c.copy) (hw : IOP.Valid cfg R w) :
    Balanced d input bit ξ t c (helpers bit D u c.copy) w
```

The remaining declarations use V2's concrete M and F.

```lean
open V2.Sound (M F)
open scoped Classical V2.Sound.Concrete
variable {d : Description} {K I : Type} [Field K]
local notation "cfg" => cfgOf d

theorem passing_masking (reg : Registered d) (sc : Scope d) (hm : d.masked = true)
    (input : ℕ → F) (bit : ℕ → Bool) (ξ : F) (D : IOP.Geometry cfg I M F K)
    (a : Draw cfg M F) (z : Coins cfg F) (ok : columnGuard reg a)
    (pub : Public cfg M F) (plan : Plan d) (w w' : IOP.Witness cfg M)
    (hw : IOP.Valid cfg (relOf d input bit ξ D (verifierZk d)) w)
    (hw' : IOP.Valid cfg (relOf d input bit ξ D (verifierZk d)) w')
    (safe : safeAt bit z D plan w) (safe' : safeAt bit z D plan w') :
    let pass := (guard_iff reg a).mp ((columns_iff reg a).mp ok)
    let b := proverOf d input bit ξ (tape reg a) z (builder bit z D plan)
    distribution (tape reg a) pass pub b w = distribution (tape reg a) pass pub b w'
```

From `PrefixPlacement.lean`, with the concrete fields and `cfg` above.

```lean
theorem source_column (reg : Registered d) (hm : d.masked = true) (a : Site) (ha : Ready d a)
    (j : Fin 2) :
    (cfg).base ≤ sourceCol d a j ∧ sourceCol d a j < (cfg).cols - 3 ∧
    ∃ o, d.openingAt o = .identity ∧
      (tags d a.pre).tag (a.reps.getD j.val default).h = .col (sourceCol d a j) o

theorem hasPlan (reg : Registered d) (sc : Scope d) (hm : d.masked = true) : Nonempty (Plan d)

theorem checked_masking {I K : Type} [Field K]
    (reg : Registered d) (sc : Scope d) (hm : d.masked = true)
    (input : ℕ → F) (bit : ℕ → Bool) (ξ : F) (D : IOP.Geometry cfg I M F K)
    (a : Draw cfg M F) (z : Coins cfg F) (ok : columnGuard reg a)
    (pub : Public cfg M F) (w w' : IOP.Witness cfg M)
    (hw : IOP.Valid cfg (relOf d input bit ξ D (verifierZk d)) w)
    (hw' : IOP.Valid cfg (relOf d input bit ξ D (verifierZk d)) w')
    (safe : d.tables.length ≠ 0 →
      noPoles d bit (IOP.liftTrace cfg D w) z.copy ∧
      noPoles d bit (IOP.liftTrace cfg D w') z.copy) :
    let pass := (guard_iff reg a).mp ((columns_iff reg a).mp ok)
    let b := proverOf d input bit ξ (tape reg a) z (builder bit z D (checkedPlan reg sc hm))
    distribution (tape reg a) pass pub b w = distribution (tape reg a) pass pub b w'
```

### Interval guard and masking in StarkGen.Zk.Prefix

From `HelperColumns.lean` and `IntervalMasking.lean`.

```lean
variable {d : Description} {A : ℕ} (reg : Registered d) (a : Draw (cfgOf d) M F)
local notation "cfg" => cfgOf d

theorem scope_distinct (sc : Scope d) : distinctHelpers d

theorem free_interval (layout : intervals d = [(0,A)]) (j : ℕ) :
    freeRow d j ↔ A + (reserveNext d).toNat ≤ j

theorem runs_columns : rankGuard reg a (freeRow d) ↔ columnGuard reg a

theorem interval_columns (layout : intervals d = [(0,A)]) :
    intervalGuard reg a A ↔ columnGuard reg a

theorem interval_guard (layout : intervals d = [(0,A)]) :
    intervalGuard reg a A ↔ (tape reg a).toMaps.Guard

theorem interval_masking {I K : Type} [Field K]
    (reg : Registered d) (sc : Scope d) (hm : d.masked = true)
    (input : ℕ → F) (bit : ℕ → Bool) (ξ : F) (D : IOP.Geometry cfg I M F K)
    (a : Draw cfg M F) (z : Coins cfg F) (layout : intervals d = [(0,A)])
    (ok : intervalGuard reg a A)
    (pub : Public cfg M F) (w w' : IOP.Witness cfg M)
    (hw : IOP.Valid cfg (relOf d input bit ξ D (verifierZk d)) w)
    (hw' : IOP.Valid cfg (relOf d input bit ξ D (verifierZk d)) w')
    (safe : d.tables.length ≠ 0 →
      noPoles d bit (IOP.liftTrace cfg D w) z.copy ∧
      noPoles d bit (IOP.liftTrace cfg D w') z.copy) :
    let pass := (interval_guard reg a layout).mp ok
    let b := proverOf d input bit ξ (tape reg a) z (builder bit z D (checkedPlan reg sc hm))
    distribution (tape reg a) pass pub b w = distribution (tape reg a) pass pub b w'

theorem interval_guard_count (layout : intervals d = [(0,A)]) {Ω B : Type} [Fintype Ω] [Fintype B]
    (reg : Registered d) (read : Ω → B) (draw : B → Draw (cfgOf d) M F)
    {f : ℕ} [NeZero f] (e : Fin f ≃ F) :
    count (fun x : Ω × Blocks4 => ¬ intervalGuard reg { draw (read x.1) with uv := multipliers e x.2 } A) =
      Fintype.card Ω * radix^4 -
        (∑ a, if rankTest reg (draw a) then frequency read a else 0) *
        (∑ u : UV, if basisTest u then
          (multiplicity e u.1.1 * multiplicity e u.1.2) *
          (multiplicity e u.2.1 * multiplicity e u.2.2) else 0)
```

### Rank and counting

```lean
variable {d : Description}
variable (reg : Registered d) (a : Draw (cfgOf d) M F)

theorem columns_iff : columnGuard reg a ↔ guard reg a

theorem guard_iff : guard reg a ↔ (tape reg a).toMaps.Guard

variable {Ω U : Type} [Fintype Ω] [Fintype U]
    (draw : Ω → Draw (cfgOf d) M F) (uv : U → UV)

theorem failure_probability [Nonempty Ω] [Nonempty U] :
    (count (fun x : Ω × U => ¬ guard reg { draw x.1 with uv := uv x.2 }) : ℚ) /
        Fintype.card (Ω × U) =
    1 - (count (fun a => rankTest reg (draw a)) / (Fintype.card Ω : ℚ)) *
        (count (fun u => basisTest (uv u)) / (Fintype.card U : ℚ))

theorem basis_count {L : Type} [Field L] [Fintype L] :
    count (fun x : (L × L) × (L × L) => x.1.1 * x.2.2 ≠ x.1.2 * x.2.1) =
      (Fintype.card L ^ 2 - 1) * (Fintype.card L ^ 2 - Fintype.card L)
```

```lean
open V2.Sound.RO (radix)

theorem weighted_guard_count {d : Description} {Ω A : Type} [Fintype Ω] [Fintype A]
    (reg : Registered d) (read : Ω → A) (draw : A → Draw (cfgOf d) M F)
    {f : ℕ} [NeZero f] (e : Fin f ≃ F) :
    count (fun x : Ω × Blocks4 => ¬ guard reg { draw (read x.1) with uv := multipliers e x.2 }) =
      Fintype.card Ω * radix^4 -
        (∑ a, if rankTest reg (draw a) then frequency read a else 0) *
        (∑ u : UV, if basisTest u then
          (multiplicity e u.1.1 * multiplicity e u.1.2) *
          (multiplicity e u.2.1 * multiplicity e u.2.2) else 0)
```

### Ideal views and conditional comparisons

```lean
open V2.ZK V2.ZK.Hybrid
variable {d : Description}
local notation "cfg" => cfgOf d
variable (reg : Registered d) (input : ℕ → F) (bit : ℕ → Bool) (ξ : F)
variable {I K : Type} [Field K] (D : IOP.Geometry (cfgOf d) I M F K)
  (plan : Plan d) (w : IOP.Witness (cfgOf d) M)

theorem ideal_eq (sc : Scope d) (hm : d.masked = true)
    (hw : IOP.Valid cfg (relOf d input bit ξ D (verifierZk d)) w)
    (s : Option (Frame d)) (hs : good bit D plan w s) :
    external reg input bit ξ D plan w s = ideal reg input bit ξ s
```

```lean
variable {d : Description} {Ω V I K : Type} [Fintype Ω] [Field K]
local notation "cfg" => cfgOf d

theorem one_ideal (reg : Registered d) (sc : Scope d) (hm : d.masked = true)
    (input : ℕ → F) (bit : ℕ → Bool) (ξ : F) (D : IOP.Geometry cfg I M F K)
    (plan : Plan d) (w : IOP.Witness cfg M)
    (hw : IOP.Valid cfg (relOf d input bit ξ D (verifierZk d)) w)
    (law : PMF Ω) (frame : Ω → Option (Frame d)) (post : Ω → Outcome d → PMF V)
    (pole : Ω → PMF V) (coins : Ω → IOP.Challenges F) (ρ : ℝ)
    (agree : ∀ x s, frame x = some s → s.z.copy = coins x)
    (atoms : atomLaw law coins ρ) :
    Close (law.bind fun x =>
        if good bit D plan w (frame x) then
          (external reg input bit ξ D plan w (frame x)).bind (post x)
        else pole x)
      (law.bind fun x => (ideal reg input bit ξ (frame x)).bind (post x))
      (2 * (2 * ((cfg).links : ℝ) + 1) * ρ)
```

```lean
variable {d : Description}
local notation "cfg" => cfgOf d
local notation "U" => V2.Sound.RO.radix

theorem one_proof {Ω V I K : Type} [Fintype Ω] [Field K]
    (reg : Registered d) (sc : Scope d) (hm : d.masked = true)
    (input : ℕ → F) (bit : ℕ → Bool) (ξ : F) (D : IOP.Geometry cfg I M F K)
    (plan : Plan d) (w : IOP.Witness cfg M)
    (hw : IOP.Valid cfg (relOf d input bit ξ D (verifierZk d)) w)
    (law : PMF Ω) (frame : Ω → Option (Frame d)) (post : Ω → Outcome d → PMF V)
    (pole : Ω → PMF V) (coins : Ω → IOP.Challenges F)
    (agree : ∀ x s, frame x = some s → s.z.copy = coins x)
    (atoms : atomLaw law coins (V2.Sound.atom : ℝ))
    {Key State B Z J Y : Type} [Fintype B] [Nonempty B] [Fintype J]
    {n m a q s t f : ℕ} [NeZero f] (decode : Fin f ≃ F)
    (h : Lazy.History Key U a)
    (seed : Lazy.Secret.Batch Key Y U s J) (tail : Lazy.Secret.Tail Key Y V U t)
    (c : Lazy.Circuit Key State V B Z U n m q) (wire : ∀ b, Lazy.Wiring c b)
    (finish : List (Option F) → PMF V)
    (expand : experiment (fun v => tail.result (seed.emit v) h.base) =
      experiment (Lazy.execute h c))
    (program : ((uniformOfFintype B).bind fun b =>
        experiment (Lazy.programmed h (c.publicView (c.observe b)))) =
      rows (draws decode U 256) finish (cells d) [])
    (rendering : rows ((uniformOfFintype F).map some) finish (cells d) [] =
      law.bind fun x =>
        if good bit D plan w (frame x) then
          (external reg input bit ξ D plan w (frame x)).bind (post x)
        else pole x) :
    Close (experiment fun v => tail.result (seed.emit (Lazy.Secret.answers h seed v).1)
        (Lazy.Secret.extended h seed v))
      (law.bind fun x => (ideal reg input bit ξ (frame x)).bind (post x))
      (loss d s (Fintype.card J) t n m a q f)
```

In the nested namespace `Source`, `Run` holds the secret batch, cached
oracle, circuit, continuation and exceptional law. `PublicLaw` holds the
frame law, challenge function and observer.

```lean
variable {d : Description} {K I : Type} [Field K]
local notation "cfg" => cfgOf d
variable {H Ω Key State Y J B Z : Type} [Fintype Ω] [Fintype J] [Fintype B] [Nonempty B]
    {n m a q s t f : ℕ} [NeZero f]
variable (decode : Fin f ≃ F)

theorem fresh_campaign [Fintype H]
    (reg : Registered d) (sc : Scope d) (hm : d.masked = true)
    (input : ℕ → F) (bit : ℕ → Bool) (ξ : F) (D : IOP.Geometry cfg I M F K)
    (plan : Plan d) (w : H → IOP.Witness cfg M)
    (valid : ∀ h, IOP.Valid cfg (relOf d input bit ξ D (verifierZk d)) (w h))
    (actual : H → PMF H) (publicLaw : H → PublicLaw d H Ω)
    (model : H → Run d H Ω Key State Y J B Z n m a q s t)
    (exec : ∀ h, execution (model h) (actual h))
    (expand : ∀ h, expansion (model h))
    (program : ∀ h, programming (model h) decode)
    (render : ∀ h, rendering (model h) (publicLaw h) reg input bit ξ D plan (w h))
    (coins : ∀ h, challengeLaw (publicLaw h))
    (Q : ℕ) (start : H) :
    Close (campaign actual Q start)
      (campaign (fun h => simulateStep (publicLaw h) reg input bit ξ) Q start)
      (Q * loss d s (Fintype.card J) t n m a q f)
```
