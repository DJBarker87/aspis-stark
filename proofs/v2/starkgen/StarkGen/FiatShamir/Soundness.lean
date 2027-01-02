import StarkGen.FiatShamir.Schedule
import StarkGen.FiatShamir.Restoration
import StarkGen.Bytecode.PaymentRegistered
import StarkGen.Bytecode.Fibonacci

/-!
# General non-interactive Fiat-Shamir soundness for registered scoped AIRs

Proves the non-interactive byte-oracle soundness theorem for every description
`d : Description` satisfying `Registered d ∧ Scope d` (ordinary, prefix,
interval, runs, and declared layouts) and both registered transcript seed
formats (`SeedFormat.bound airId` and `SeedFormat.unbound`), using the exact
classification, predecessor-routing, Merkle-completion, and collision-charging
mechanism of the pinned V2 payment reduction (`nkmodel/StagesNK.lean`,
`P4/Oracle.lean`, `P4/Merkle.lean`, `P4/Restoration.lean`, `P5/Transport.lean`).

Main theorems:
* `gen_stage_bound`: per-stage field error bound `≤ genFactor d * genPrice (cfgOf d) b`.
* `gen_weighted`: causal weighted union bound over a length-`L` grouped tape.
* `gen_missing`: uncovered byte-trace probability `≤ genError d Q k L` under
  `ScheduleFits d fmt u L Q k`.
* `registered_non_interactive`: for any registered scoped `d`, any `zk` with
  `MaskDegree zk`, both `fmt : SeedFormat`, and any byte-oracle prover `u` with
  `ScheduleFits d fmt u L Q k`, the probability of an accepted proof without
  valid witness extraction is at most
  `genError d Q k L = genFactor d * (Q * genReadLimit (cfgOf d) + k * genSubmission d) + J L`.
* `registered_non_interactive_verifier`: specialisation to `verifierZk d`
  (ordinary, prefix, interval, and runs descriptions).
* `registered_non_interactive_declared`: specialisation to `declaredZk a`
  (author-declared placement descriptions).
* `payment_v2_params_eq`: verifies exact agreement of `verifierCalls` (`1369`),
  `maxFieldCount` (`58`), and `genFactor` on `Payment.paymentV2`.
-/

open Finset
open V2.Sound V2.Sound.RO
open V2.Sound.Record (excluded excluded_size)
open StarkGen StarkGen.IOP StarkGen.Bytecode StarkGen.Domain
open scoped Classical V2.Sound.Concrete

noncomputable section
namespace StarkGen.FiatShamir

/-! ## 1. Per-stage byte-oracle soundness bound -/

section StageBound

variable (d : Description) (hreg : Registered d)

local notation "c" => cfgOf d
local notation "I" => Last (depthOf d hreg)
local notation "D₀" => geometry (cfgOf d) (depthOf d hreg)

local instance instSampleSound : Nonempty (StarkGen.Sample c I) := sample_exists d hreg

theorem gen_per_stage (i : Test) (t : (IOP.Game c D₀ excluded i).message) :
    prob (event ((IOP.Game c D₀ excluded i).bad t)) ≤ (c).rowCost i := by
  have wf := (Config.ok128_sound hreg.2.2).1
  have len := (description_codes d hreg).2
  exact StarkGen.local_bound c excluded (D₀).e (D₀).nodes wf
    (prox_circle G wf) (prox_first G wf) (prox_second G wf) len
    (field_atom card_f) (extension_atom field_tower.2 card_f)
    (outside_atom excluded excluded_size card_f) (D₀).e.injective i t

private theorem gen_impossible {A : Type} [Fintype A] :
    prob (event fun _ : A => False) ≤ genFactor d * 0 := by
  rw [mul_zero, prob, show event (fun _ : A => False) = ∅ by ext; simp]
  simp only [card_empty, Nat.cast_zero, zero_div, le_refl]

theorem gen_stage_bound (e : Fin orderF ≃ F)
    (decode : GenPacking (genSchedule d hreg e) (IOP.Game c D₀ excluded))
    (book : Book (IOP.Game c D₀ excluded) Bytes (GenRaw (genSchedule d hreg e)))
    (l : Log Bytes (GenRaw (genSchedule d hreg e))) (b : Key Bytes) :
    prob (event (fault (IOP.Game c D₀ excluded) (genGrouped decode) book l b)) ≤
      genFactor d * genPrice c b := by
  have pos := genFactor_nonneg d
  cases b with
  | ask i n p dig r =>
    have density : Density (genGrouped decode i) (genFactor d) := fun z =>
      (genGrouped_density decode i z).trans
        (div_le_div_of_nonneg_right (genLimits d hreg e i) (Nat.cast_nonneg _))
    exact (RO.transfer density _).trans
      (mul_le_mul_of_nonneg_left (gen_per_stage d hreg i _) pos)
  | leaf _ | parent _ _ | other _ => exact gen_impossible d

end StageBound

/-! ## 2. Causal weighted union bound (`nkmodel/StagesNK.lean::weightedNK`) -/

section Weighted

variable {P X : Type} {L : ℕ} [Fintype X] [Nonempty X]
  (f : Tape X L → Fin L → Key P) (bad : Fault P X) (price : Key P → ℚ)

attribute [-instance] Fintype.decidablePiFintype in
private theorem gen_conditional
    (law : ∀ l k, prob (event (bad l k)) ≤ price k) (ok : Causal f) (i : Fin L) :
    prob (event fun w => ¬ Safe (logAt f w i.val) (f w i) (w i) ∨
      bad (logAt f w i.val) (f w i) (w i).2) ≤
    (∑ w, (price (f w i) + hashCost i.val)) / Fintype.card (Tape X L) := by
  let e := Equiv.piSplitAt i (fun _ => Answer X)
  let z : Answer X := Classical.arbitrary _
  let v := fun r => e.symm (z, r)
  rw [mass_eq]
  apply div_le_div_of_nonneg_right _ (by positivity)
  conv_lhs => rw [← e.symm.sum_comp, Fintype.sum_prod_type, sum_comm]
  conv_rhs => rw [← e.symm.sum_comp, Fintype.sum_prod_type, sum_comm]
  apply sum_le_sum
  intro r _
  let l := logAt f (v r) i.val
  let k := f (v r) i
  have h := RO.step (fun _ _ => bad l k) (fun _ _ => law l k) l k (logAt_size f (v r) i.val)
  rw [mass_eq, div_le_iff₀ (by positivity), mul_comm] at h
  have eq (a : Answer X) (j : Fin L) (hj : j < i) : e.symm (a, r) j = v r j := by
    simp [v, e, Equiv.piSplitAt, hj.ne]
  have here (a : Answer X) : e.symm (a, r) i = a := by simp [e, Equiv.piSplitAt]
  have history (a : Answer X) : logAt f (e.symm (a, r)) i.val = l :=
    logAt_prior f ok _ _ i.val (eq a)
  have key (a : Answer X) : f (e.symm (a, r)) i = k := ok i _ _ (eq a)
  simp only [history, key, here, sum_const, card_univ, nsmul_eq_mul]
  refine le_trans ?_ h
  apply sum_le_sum
  intro a _
  by_cases ha : ¬ Safe l k a ∨ bad l k a.2 <;> simp only [ha, ite_true, ite_false, le_refl]

attribute [-instance] Fintype.decidablePiFintype in
theorem gen_weighted {cap : ℚ}
    (law : ∀ l k, prob (event (bad l k)) ≤ price k) (ok : Causal f)
    (limit : ∀ w, ∑ i, price (f w i) ≤ cap) :
    prob (event fun w => ¬ Clean bad (logAt f w L)) ≤ cap + J L := by
  let fail := fun (i : Fin L) (w : Tape X L) =>
    ¬ Safe (logAt f w i.val) (f w i) (w i) ∨ bad (logAt f w i.val) (f w i) (w i).2
  let c := fun i : Fin L =>
    (∑ w, (price (f w i) + hashCost i.val)) / Fintype.card (Tape X L)
  have total : ∑ i, c i ≤ cap + J L := by
    unfold c
    rw [← sum_div, sum_comm, div_le_iff₀ (by positivity), mul_comm,
      ← nsmul_eq_mul, ← card_univ, ← sum_const]
    apply sum_le_sum
    intro w _
    rw [sum_add_distrib, ← hash_budget, ← Fin.sum_univ_eq_sum_range]
    exact add_le_add (limit w) le_rfl
  refine (cover univ (fun i => event (fail i)) c ?_
    (fun i _ => gen_conditional f bad price law ok i)).trans total
  intro w hw
  rw [occurs] at hw
  by_contra hn
  apply hw
  suffices ∀ n, Clean bad (logAt f w n) from this L
  intro n
  induction n with
  | zero => trivial
  | succ n ih =>
    rw [logAt]
    split
    · rename_i hi
      have clear : ¬ fail ⟨n, hi⟩ w :=
        fun he => hn ⟨⟨n, hi⟩, mem_univ _, occurs.mpr he⟩
      unfold next; split
      · exact ih
      · exact ⟨ih, Classical.byContradiction fun h => clear (.inl h),
          fun h => clear (.inr h)⟩
    · exact ih

end Weighted

/-! ## 3. Main general non-interactive soundness theorems -/

section MainTheorems

variable (d : Description) (hreg : Registered d)

local notation "c" => cfgOf d
local notation "I" => Last (depthOf d hreg)
local notation "D₀" => geometry (cfgOf d) (depthOf d hreg)

local instance instSampleMain : Nonempty (StarkGen.Sample c I) := sample_exists d hreg

/-- A byte trace `trace` is covered if it lifts to a clean grouped log for `d`. -/
def genCovered (fmt : SeedFormat) (e : Fin orderF ≃ F)
    (decode : GenPacking (genSchedule d hreg e) (IOP.Game c D₀ excluded))
    (book : Book (IOP.Game c D₀ excluded) Bytes (GenRaw (genSchedule d hreg e)))
    (u : User) (L : ℕ) (trace : Trace) : Prop :=
  ∃ l, Nonempty (GenLift d hreg fmt e u L trace l) ∧
    Clean (fault (IOP.Game c D₀ excluded) (genGrouped decode) book) l

/-- **Uncovered byte-trace bound (`gen_missing`)**: generalisation of `missing_nk`. -/
theorem gen_missing (fmt : SeedFormat) (e : Fin orderF ≃ F)
    (decode : GenPacking (genSchedule d hreg e) (IOP.Game c D₀ excluded))
    (book : Book (IOP.Game c D₀ excluded) Bytes (GenRaw (genSchedule d hreg e)))
    (u : User) {L Q k : ℕ} (fits : ScheduleFits d fmt u L Q k) :
    prob (event fun y : Words L => ¬ genCovered d hreg fmt e decode book u L (byteRun u L [] y)) ≤
      genError d Q k L := by
  have pos := genFactor_nonneg d
  rw [genBytes d hreg e L u (genOnce (genProposed d hreg fmt e u))
    (fun t => ¬ genCovered d hreg fmt e decode book u L t)]
  have h := sections (Equiv.refl (GenGroup d hreg e L × GenNoise d hreg e L))
    (fun pad => event fun w =>
      ¬ Clean (fault (IOP.Game c D₀ excluded) (genGrouped decode) book)
        (genLiftLog d hreg fmt e u pad w))
    (fun pad => gen_weighted (genReads d hreg fmt e u pad)
      (fault (IOP.Game c D₀ excluded) (genGrouped decode) book)
      (fun b => genFactor d * genPrice c b)
      (gen_stage_bound d hreg e decode book)
      (genCausal d hreg fmt e u pad)
      (cap := genFactor d * genAllowance d Q k)
      (fun w => by
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left (fits.2 (genExposed d hreg fmt e u pad w)) pos))
  apply le_trans _ h
  apply prob_mono
  rintro ⟨w, pad⟩ hw
  rw [occurs, occurs]
  exact fun ok => occurs.mp hw ⟨_, genRealisation d hreg fmt e u pad w, ok⟩

/-- **General non-interactive soundness theorem (`registered_non_interactive`)**:
for every registered scoped description `d`, every masking weight family `zk`
with `MaskDegree zk`, both transcript seed formats (`SeedFormat.bound` and
`SeedFormat.unbound`), and every byte-oracle prover `u` with schedule
`ScheduleFits d fmt u L Q k`, the probability of producing an accepted proof
without valid witness extraction is at most
`genError d Q k L = genFactor d * (Q * genReadLimit (cfgOf d) + k * genSubmission d) + J L`. -/
theorem registered_non_interactive (scope : Scope d) (fmt : SeedFormat) (e : Fin orderF ≃ F)
    (zk : ZkWeights c F G) (mask : MaskDegree zk)
    (decode : GenPacking (genSchedule d hreg e) (IOP.Game c D₀ excluded))
    (book : Book (IOP.Game c D₀ excluded) Bytes (GenRaw (genSchedule d hreg e)))
    (layout : GenLayout c I M F G Bytes) (scan : IOP.Scan I)
    (submit : Log Bytes (GenRaw (genSchedule d hreg e)) →
      GenSubmission d hreg Bytes (GenRaw (genSchedule d hreg e)) → Prop)
    (restore : GenRestoration d hreg zk layout submit (genGrouped decode) book)
    (u : User) {L Q k : ℕ} (fits : ScheduleFits d fmt u L Q k)
    (E : Trace → Prop)
    (transfer : ∀ t l, GenLift d hreg fmt e u L t l → Clean (fun _ _ _ => False) l →
      E t → genWin d hreg zk layout scan submit l) :
    prob (event fun y : Words L => E (byteRun u L [] y)) ≤ genError d Q k L := by
  apply le_trans _ (gen_missing d hreg fmt e decode book u fits)
  apply prob_mono
  intro y hy
  rw [occurs] at hy ⊢
  rintro ⟨l, ⟨v⟩, ok⟩
  exact gen_extractable d hreg scope zk mask layout scan submit (genGrouped decode) book restore
    l ok (transfer _ _ v (gen_unmarked ok) hy)

/-- Specialisation to the verifier's built-in masking modes (`verifierZk d`):
covers ordinary, prefix-masked, interval-masked, and active-runs descriptions
under both AIR-bound and unbound transcript formats. -/
theorem registered_non_interactive_verifier (scope : Scope d) (fmt : SeedFormat)
    (e : Fin orderF ≃ F)
    (decode : GenPacking (genSchedule d hreg e) (IOP.Game c D₀ excluded))
    (book : Book (IOP.Game c D₀ excluded) Bytes (GenRaw (genSchedule d hreg e)))
    (layout : GenLayout c I M F G Bytes) (scan : IOP.Scan I)
    (submit : Log Bytes (GenRaw (genSchedule d hreg e)) →
      GenSubmission d hreg Bytes (GenRaw (genSchedule d hreg e)) → Prop)
    (restore : GenRestoration d hreg (verifierZk d) layout submit (genGrouped decode) book)
    (u : User) {L Q k : ℕ} (fits : ScheduleFits d fmt u L Q k)
    (E : Trace → Prop)
    (transfer : ∀ t l, GenLift d hreg fmt e u L t l → Clean (fun _ _ _ => False) l →
      E t → genWin d hreg (verifierZk d) layout scan submit l) :
    prob (event fun y : Words L => E (byteRun u L [] y)) ≤ genError d Q k L :=
  registered_non_interactive d hreg scope fmt e (verifierZk d) verifier_degree
    decode book layout scan submit restore u fits E transfer

/-- Specialisation to author-declared mask placements (`declaredZk a`),
under both AIR-bound and unbound transcript formats. -/
theorem registered_non_interactive_declared (scope : Scope d) (fmt : SeedFormat)
    (e : Fin orderF ≃ F) (a : Placement c)
    (decode : GenPacking (genSchedule d hreg e) (IOP.Game c D₀ excluded))
    (book : Book (IOP.Game c D₀ excluded) Bytes (GenRaw (genSchedule d hreg e)))
    (layout : GenLayout c I M F G Bytes) (scan : IOP.Scan I)
    (submit : Log Bytes (GenRaw (genSchedule d hreg e)) →
      GenSubmission d hreg Bytes (GenRaw (genSchedule d hreg e)) → Prop)
    (restore : GenRestoration d hreg (declaredZk a) layout submit (genGrouped decode) book)
    (u : User) {L Q k : ℕ} (fits : ScheduleFits d fmt u L Q k)
    (E : Trace → Prop)
    (transfer : ∀ t l, GenLift d hreg fmt e u L t l → Clean (fun _ _ _ => False) l →
      E t → genWin d hreg (declaredZk a) layout scan submit l) :
    prob (event fun y : Words L => E (byteRun u L [] y)) ≤ genError d Q k L :=
  registered_non_interactive d hreg scope fmt e (declaredZk a) (declared_degree a)
    decode book layout scan submit restore u fits E transfer

/-- Unconditional total-query corollary (`L = Q` arbitrary oracle calls, `k = 0`). -/
theorem registered_non_interactive_total_queries (scope : Scope d) (fmt : SeedFormat)
    (e : Fin orderF ≃ F) (zk : ZkWeights c F G) (mask : MaskDegree zk)
    (decode : GenPacking (genSchedule d hreg e) (IOP.Game c D₀ excluded))
    (book : Book (IOP.Game c D₀ excluded) Bytes (GenRaw (genSchedule d hreg e)))
    (layout : GenLayout c I M F G Bytes) (scan : IOP.Scan I)
    (submit : Log Bytes (GenRaw (genSchedule d hreg e)) →
      GenSubmission d hreg Bytes (GenRaw (genSchedule d hreg e)) → Prop)
    (restore : GenRestoration d hreg zk layout submit (genGrouped decode) book)
    (u : User) (Q : ℕ) (E : Trace → Prop)
    (transfer : ∀ t l, GenLift d hreg fmt e u Q t l → Clean (fun _ _ _ => False) l →
      E t → genWin d hreg zk layout scan submit l) :
    prob (event fun y : Words Q => E (byteRun u Q [] y)) ≤
      genFactor d * ((Q : ℚ) * genReadLimit c) + J Q := by
  have h := registered_non_interactive d hreg scope fmt e zk mask decode book layout scan
    submit restore u (all_reads hreg fmt u Q 0) E transfer
  simpa [genError, genAllowance] using h

end MainTheorems

/-! ## 4. Concrete parameter agreement with V2 payment and Fibonacci instances -/

local instance instSampleAny (a : Description) (h : Registered a) :
    Nonempty (StarkGen.Sample (cfgOf a) (Last (depthOf a h))) := sample_exists a h

theorem payment_v2_params_eq :
    transcriptCalls Payment.paymentV2 = 245 ∧
    merkleCalls Payment.paymentV2 = 1124 ∧
    verifierCalls Payment.paymentV2 = 1369 ∧
    maxFieldCount Payment.paymentV2 = 58 ∧
    genFactor Payment.paymentV2 =
      max (max 1 ((atom * base ^ 5) ^ 58)) ((accepted * (base ^ 5 - base)) ^ 3) := by
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem payment_v2_non_interactive (fmt : SeedFormat) (e : Fin orderF ≃ F)
    (a : Placement (cfgOf Payment.paymentV2))
    (decode : GenPacking (genSchedule Payment.paymentV2 Payment.registered_v2 e)
      (IOP.Game (cfgOf Payment.paymentV2)
        (geometry (cfgOf Payment.paymentV2) (depthOf Payment.paymentV2 Payment.registered_v2))
        excluded))
    (book : Book (IOP.Game (cfgOf Payment.paymentV2)
        (geometry (cfgOf Payment.paymentV2) (depthOf Payment.paymentV2 Payment.registered_v2))
        excluded)
      Bytes (GenRaw (genSchedule Payment.paymentV2 Payment.registered_v2 e)))
    (layout : GenLayout (cfgOf Payment.paymentV2)
      (Last (depthOf Payment.paymentV2 Payment.registered_v2)) M F G Bytes)
    (scan : IOP.Scan (Last (depthOf Payment.paymentV2 Payment.registered_v2)))
    (submit : Log Bytes (GenRaw (genSchedule Payment.paymentV2 Payment.registered_v2 e)) →
      GenSubmission Payment.paymentV2 Payment.registered_v2 Bytes
        (GenRaw (genSchedule Payment.paymentV2 Payment.registered_v2 e)) → Prop)
    (restore : GenRestoration Payment.paymentV2 Payment.registered_v2 (declaredZk a)
      layout submit (genGrouped decode) book)
    (u : User) {L Q k : ℕ} (fits : ScheduleFits Payment.paymentV2 fmt u L Q k)
    (E : Trace → Prop)
    (transfer : ∀ t l, GenLift Payment.paymentV2 Payment.registered_v2 fmt e u L t l →
      Clean (fun _ _ _ => False) l →
      E t → genWin Payment.paymentV2 Payment.registered_v2 (declaredZk a) layout scan submit l) :
    prob (event fun y : Words L => E (byteRun u L [] y)) ≤ genError Payment.paymentV2 Q k L :=
  registered_non_interactive_declared Payment.paymentV2 Payment.registered_v2 Payment.scope_v2
    fmt e a decode book layout scan submit restore u fits E transfer

theorem fibonacci_10_13_non_interactive (fmt : SeedFormat) (e : Fin orderF ≃ F)
    (decode : GenPacking (genSchedule (Fibonacci.vector 10 13 21) Fibonacci.registered_10_13.1 e)
      (IOP.Game (cfgOf (Fibonacci.vector 10 13 21))
        (geometry (cfgOf (Fibonacci.vector 10 13 21))
          (depthOf (Fibonacci.vector 10 13 21) Fibonacci.registered_10_13.1))
        excluded))
    (book : Book (IOP.Game (cfgOf (Fibonacci.vector 10 13 21))
        (geometry (cfgOf (Fibonacci.vector 10 13 21))
          (depthOf (Fibonacci.vector 10 13 21) Fibonacci.registered_10_13.1))
        excluded)
      Bytes (GenRaw (genSchedule (Fibonacci.vector 10 13 21) Fibonacci.registered_10_13.1 e)))
    (layout : GenLayout (cfgOf (Fibonacci.vector 10 13 21))
      (Last (depthOf (Fibonacci.vector 10 13 21) Fibonacci.registered_10_13.1)) M F G Bytes)
    (scan : IOP.Scan (Last (depthOf (Fibonacci.vector 10 13 21) Fibonacci.registered_10_13.1)))
    (submit : Log Bytes
        (GenRaw (genSchedule (Fibonacci.vector 10 13 21) Fibonacci.registered_10_13.1 e)) →
      GenSubmission (Fibonacci.vector 10 13 21) Fibonacci.registered_10_13.1 Bytes
        (GenRaw (genSchedule (Fibonacci.vector 10 13 21) Fibonacci.registered_10_13.1 e)) → Prop)
    (restore : GenRestoration (Fibonacci.vector 10 13 21) Fibonacci.registered_10_13.1
      (verifierZk (Fibonacci.vector 10 13 21)) layout submit (genGrouped decode) book)
    (u : User) {L Q k : ℕ} (fits : ScheduleFits (Fibonacci.vector 10 13 21) fmt u L Q k)
    (E : Trace → Prop)
    (transfer : ∀ t l,
      GenLift (Fibonacci.vector 10 13 21) Fibonacci.registered_10_13.1 fmt e u L t l →
      Clean (fun _ _ _ => False) l →
      E t → genWin (Fibonacci.vector 10 13 21) Fibonacci.registered_10_13.1
        (verifierZk (Fibonacci.vector 10 13 21)) layout scan submit l) :
    prob (event fun y : Words L => E (byteRun u L [] y)) ≤
      genError (Fibonacci.vector 10 13 21) Q k L :=
  registered_non_interactive_verifier (Fibonacci.vector 10 13 21) Fibonacci.registered_10_13.1
    Fibonacci.registered_10_13.2 fmt e decode book layout scan submit restore u fits E transfer

#print axioms gen_per_stage
#print axioms gen_stage_bound
#print axioms gen_weighted
#print axioms gen_missing
#print axioms registered_non_interactive
#print axioms registered_non_interactive_verifier
#print axioms registered_non_interactive_declared
#print axioms registered_non_interactive_total_queries
#print axioms payment_v2_params_eq
#print axioms payment_v2_non_interactive
#print axioms fibonacci_10_13_non_interactive

end StarkGen.FiatShamir
