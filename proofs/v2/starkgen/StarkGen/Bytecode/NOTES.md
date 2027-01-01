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

## Which hypotheses are supplied

| Input to `registered_sound_scope` | How the concrete theorem obtains it |
|---|---|
| `Registered d` and `Scope d` | Premises for a decoded description. The three Fibonacci instances below prove both. |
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

The reference is `aspis-stark-air` at `9c4e68016db`, AIR-FORMAT sections
3.1, 5, 6 and appendix A. `Registered` in `Registered.lean` conjoins
`validOk`, `scopeOk` (S1–S7) and `(configOf d).withM31.ok128`.
`Scope` in `Checks.lean` adds S8–S11. Rust checks S11 in `validate` and
S8–S10 in `scope_lanes`. The Lean statements start after decoding. Framing,
opcode bytes, domain strings and the static compute ceiling belong to the
Rust interface.

* `formatOk` admits version 1 with no flags and version 2 with a nonempty
  subset of PREFIX (1), LANES (2) and RUNS (4). The seed length is 1–160.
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
* With PREFIX, `prefixOk` reserves the last three columns, checks the
  capacity and digit conditions, bounds XOR offsets and puts both endpoints
  of each link below N/2. `padding_iff` and `gate_bit` identify active rows.
  `airOf.rows` and helper contributions vanish on padding. `relOf` checks
  the clean lanes there by zero extension. `cell_empty`, `one_copy` and
  `copy_equations` restrict the copy argument to the prefix.
* `result` multiplies the combined equality-weighted lanes and helper sum
  by `1 - x[0]`. The mask claim is added outside this gate.
  `result_degree` uses `max (cdeg + 1) sdeg` plus one only on coordinate
  zero when masked. `terminal_value`, `boolean_total` and `summand_degree`
  supply the semantic sumcheck laws. S11 excludes saturated outputs.
* `Prefix.lean` assigns the final `n(dR+1)` coefficient positions of D
  through `logicalIndex` and `maskIndex`. For the resulting polynomials
  pᵢ, `mask_contraction` gives ∑ᵢ pᵢ(xᵢ). Under `scopeOk` and the quintic
  cardinality, `prefix_total` gives
  `Air.maskTotal = 2^(n−1) · ∑ᵢ (pᵢ(0) + pᵢ(1))`. `verifier_inactive`
  gives a zero boundary functional.

S9 permits the last multiply to overwrite a helper register before
`EMITSUM`. For example, at μ = 0 this can replace one by zero.
`beforeTail` takes the operands before the seven-instruction suffix.

## Circuits without a copy table

S1 still requires the mask slot and one C1 column. With no table,
`no_table_count` and `no_links` give zero helpers and links. Operand
validity rules out LOGUP, S8 requires all lanes clean and S9 rules out
EMITSUM. The proof uses `IOP.SumcheckLaws` and the zero-link alternative
of `IOP.ScopedTests`. Only the nonempty branch constructs
`IOP.LogUpSlots` via `airLaws_of`.

`Fibonacci.lean` defines the decoded five-lane program `vector n b q`.
Each theorem below concludes `Registered (vector n b q) ∧ Scope (vector n b q)`.
The first two fixtures are under `aspis-stark/tests/vectors` and the third
under `aspis-stark-prover/tests/vectors` at the AIR revision above.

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
checks the NK numerical configuration. The two decoded payment predicates
also require checking the instruction, table and provenance walks.

## Rust-to-model refinement obligations

The following implications connect the functions at `9c4e68016db` to
the statements here.

1. **Bytes and registration.** Relate `view`, `decode`, `decode_instr`,
   `table_view`, `table_entries` and `encode` to the decoded fields and
   canonical encoding. Show that successful `register` via `validate`,
   `check_rowset`, `check_table`, `check_entry`, `check_runs`, `scope` and
   `scope_lanes` supplies `validOk`, `scopeOk` and `Scope`. For runs, use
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
   `Desc::fill_counts` with the fixture. For `payment_air`, prove
   `Desc::to_v2` preserves emissions, including the liveness and source
   stability checks for deleting a single-use SEL. Connect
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

## Compilation evidence

The paired files in [receipts](../../receipts/) give module, exit code,
elapsed seconds, peak RSS in KiB, swap count, source SHA-256 and the
printed axioms. Times here sum the individual commands including earlier
failures. Each final module invocation exited zero. The only dependencies
reported by the axiom queries are subsets of `propext`, `Classical.choice`
and `Quot.sound`.

| Receipt | Source commit | Invocations | Elapsed s | Peak KiB | Swaps |
|---|---|---:|---:|---:|---:|
| clean | `c18cf9a92d7` | 420 | 885.35 | 4559040 | 0 |
| format2 | `4625f9c78d8` | 51 | 138.21 | 3845916 | 0 |
| table-free | `a2a7830e384` | 13 | 35.00 | 3870140 | 0 |
| payment | `b0dc702e140` | 22 | 72.49 | 3872000 | 0 |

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
