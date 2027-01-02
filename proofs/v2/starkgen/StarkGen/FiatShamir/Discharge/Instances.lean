import StarkGen.FiatShamir.Discharge.Numbers
import StarkGen.FiatShamir.Discharge.FibonacciPrice
import StarkGen.FiatShamir.Discharge.Obligations
import StarkGen.Bytecode.PaymentFrozen

/-!
# Numeric instances

For Fibonacci `(10, 13, 21)` and payment v2, take one submission and no
other reads (`Q = 0`, `k = 1`, `L ≤ verifierCalls d`). Both descriptions
have error below 2⁻¹³³. The repeated rows use their individual prices,
with the copy allowance charged for every verifier call.

Each `…_single` theorem applies the snapshot's headline theorem; its
`restore` and `transfer` hypotheses are passed through unchanged.
`…_uncovered` is the part with no such hypothesis.
-/

open Finset
open V2.Sound V2.Sound.RO
open V2.Sound.Record (excluded excluded_size)
open StarkGen StarkGen.IOP StarkGen.Bytecode StarkGen.Domain StarkGen.FiatShamir
open scoped Classical V2.Sound.Concrete

noncomputable section
namespace StarkGen.FiatShamir.Discharge

local instance instSampleInst (a : Description) (h : Registered a) :
    Nonempty (StarkGen.Sample (cfgOf a) (Last (depthOf a h))) := sample_exists a h

/-! ## Fibonacci `(10, 13, 21)` -/

theorem fib_counts : maxFieldCount fibD = 10 ∧ fibD.protocol.oodPoints = 2 ∧
    stageCount fibD = 24 ∧ verifierCalls fibD = 1623 := ⟨rfl, rfl, rfl, rfl⟩

theorem fib_copy : (cfgOf fibD).rowCost .copy = 0 := by
  have h : (cfgOf fibD).copyDeg = 0 := rfl
  show ((cfgOf fibD).L : ℚ) * (((cfgOf fibD).copyDeg : ℚ) * (cfgOf fibD).a)^2 = 0
  rw [h, Nat.cast_zero, zero_mul, zero_pow two_ne_zero, mul_zero]

theorem fib_single_bound {L : ℕ} (hL : L ≤ 1623) : genError fibD 0 1 L < 1 / 2^133 := by
  exact fib_single_price ((J_mono hL).trans (by unfold J; norm_num [Nat.choose_two_right]))

theorem fib_uncovered (fmt : SeedFormat) (e : Fin orderF ≃ F)
    (decode : GenPacking (genSchedule fibD fibR e)
      (IOP.Game (cfgOf fibD) (geometry (cfgOf fibD) (depthOf fibD fibR)) excluded))
    (book : Book (IOP.Game (cfgOf fibD) (geometry (cfgOf fibD) (depthOf fibD fibR)) excluded)
      Bytes (GenRaw (genSchedule fibD fibR e)))
    (u : User) (Q : ℕ) :
    prob (event fun y : Words Q =>
      ¬ genCovered fibD fibR fmt e decode book u Q (byteRun u Q [] y)) ≤
      (1 + 1 / (2:ℚ)^95) * ((Q : ℚ) * (1 / 2^128)) + J Q := by
  have h := registered_uncovered fibD fibR fmt e decode book u Q
  have wf := (Config.ok128_sound fibR.2.2).1
  have hR : genReadLimit (cfgOf fibD) ≤ 1 / 2^128 := genReadLimit_le_pow128 fibR
  have hF := (genFactor_lt fibD (by rw [fib_counts.1]; decide) (by rw [fib_counts.2.1]; decide)).le
  have := mul_le_mul hF (mul_le_mul_of_nonneg_left hR (Nat.cast_nonneg (α := ℚ) Q))
    (mul_nonneg (Nat.cast_nonneg _) (genReadLimit_nonneg wf)) (by positivity)
  linarith

theorem fib_single (fmt : SeedFormat) (e : Fin orderF ≃ F)
    (decode : GenPacking (genSchedule fibD fibR e)
      (IOP.Game (cfgOf fibD) (geometry (cfgOf fibD) (depthOf fibD fibR)) excluded))
    (book : Book (IOP.Game (cfgOf fibD) (geometry (cfgOf fibD) (depthOf fibD fibR)) excluded)
      Bytes (GenRaw (genSchedule fibD fibR e)))
    (layout : GenLayout (cfgOf fibD) (Last (depthOf fibD fibR)) M F G Bytes)
    (scan : IOP.Scan (Last (depthOf fibD fibR)))
    (submit : Log Bytes (GenRaw (genSchedule fibD fibR e)) →
      GenSubmission fibD fibR Bytes (GenRaw (genSchedule fibD fibR e)) → Prop)
    (restore : GenRestoration fibD fibR (verifierZk fibD) layout submit (genGrouped decode) book)
    (u : User) {L : ℕ} (fits : ScheduleFits fibD fmt u L 0 1) (E : Trace → Prop)
    (transfer : ∀ t l, GenLift fibD fibR fmt e u L t l → Clean (fun _ _ _ => False) l →
      E t → genWin fibD fibR (verifierZk fibD) layout scan submit l) :
    prob (event fun y : Words L => E (byteRun u L [] y)) < 1 / 2^133 := by
  have h := registered_non_interactive_verifier fibD fibR fibS fmt e
    decode book layout scan submit restore u fits E transfer
  have hL : L ≤ 1623 := by have := fits.1; rw [fib_counts.2.2.2] at this; omega
  exact h.trans_lt (fib_single_bound hL)

/-! ## Payment v2 -/

abbrev payD : Description := Payment.paymentV2
theorem payR : Registered payD := Payment.registered_v2
theorem payS : Scope payD := Payment.scope_v2

theorem cfgOf_congr {a b : Description} (hs : a.shape = b.shape)
    (hp : a.protocol = b.protocol) : cfgOf a = cfgOf b := by
  unfold cfgOf configOf
  rw [hs, hp]

theorem pay2_cfg : cfgOf payD = cfgOf Payment.payment_description :=
  cfgOf_congr rfl rfl

theorem pay2_counts : maxFieldCount payD = 58 ∧ payD.protocol.oodPoints = 3 ∧
    stageCount payD = 24 ∧ verifierCalls payD = 1369 := ⟨rfl, rfl, rfl, rfl⟩

theorem pay2_error_bound : ErrorBound (cfgOf payD) ≤ 701 / 1000 * (1 / 2^133) := by
  rw [pay2_cfg]
  exact Payment.current_bound.le

set_option exponentiation.threshold 512 in
theorem pay2_copy : (cfgOf payD).rowCost .copy ≤ 1 / 2^270 := by
  have hc := pay2_cfg.trans Payment.payment_config
  have hL : (cfgOf payD).L = 469 := by rw [hc]; rfl
  have hD : (cfgOf payD).copyDeg = 3892 := by rw [hc]; rfl
  refine (copy_cost_le _ rfl).trans ?_
  rw [hL, hD]
  norm_num

set_option exponentiation.threshold 512 in
theorem pay2_single_bound {L : ℕ} (hL : L ≤ 1369) : genError payD 0 1 L < 1 / 2^133 := by
  have hJ : J L ≤ 1/2^200 := (J_mono hL).trans (by unfold J; norm_num [Nat.choose_two_right])
  have hc := pay2_cfg.trans Payment.payment_config
  have hr := repeated_le payD (n := 1182000) (by rw [hc]; decide)
    (by rw [pay2_counts.2.2.2,hc]; decide)
  apply (upper_single payD payR hJ (add_le_add pay2_error_bound hr)).trans_lt
  norm_num

theorem pay2_single (fmt : SeedFormat) (e : Fin orderF ≃ F)
    (a : Placement (cfgOf payD))
    (decode : GenPacking (genSchedule payD payR e)
      (IOP.Game (cfgOf payD) (geometry (cfgOf payD) (depthOf payD payR)) excluded))
    (book : Book (IOP.Game (cfgOf payD) (geometry (cfgOf payD) (depthOf payD payR)) excluded)
      Bytes (GenRaw (genSchedule payD payR e)))
    (layout : GenLayout (cfgOf payD) (Last (depthOf payD payR)) M F G Bytes)
    (scan : IOP.Scan (Last (depthOf payD payR)))
    (submit : Log Bytes (GenRaw (genSchedule payD payR e)) →
      GenSubmission payD payR Bytes (GenRaw (genSchedule payD payR e)) → Prop)
    (restore : GenRestoration payD payR (declaredZk a) layout submit (genGrouped decode) book)
    (u : User) {L : ℕ} (fits : ScheduleFits payD fmt u L 0 1) (E : Trace → Prop)
    (transfer : ∀ t l, GenLift payD payR fmt e u L t l → Clean (fun _ _ _ => False) l →
      E t → genWin payD payR (declaredZk a) layout scan submit l) :
    prob (event fun y : Words L => E (byteRun u L [] y)) < 1 / 2^133 := by
  have h := registered_non_interactive_declared payD payR payS fmt e a
    decode book layout scan submit restore u fits E transfer
  have hL : L ≤ 1369 := by have := fits.1; rw [pay2_counts.2.2.2] at this; omega
  exact h.trans_lt (pay2_single_bound hL)

#print axioms fib_counts
#print axioms fib_copy
#print axioms fib_single_bound
#print axioms fib_uncovered
#print axioms fib_single
#print axioms cfgOf_congr
#print axioms pay2_cfg
#print axioms pay2_counts
#print axioms pay2_error_bound
#print axioms pay2_copy
#print axioms pay2_single_bound
#print axioms pay2_single

end StarkGen.FiatShamir.Discharge
