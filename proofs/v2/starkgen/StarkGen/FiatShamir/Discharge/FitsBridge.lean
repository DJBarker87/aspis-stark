import StarkGen.FiatShamir.Discharge.FitsInteger
import StarkGen.FiatShamir.Discharge.Margin

open V2.Sound StarkGen.Bytecode
namespace StarkGen.FiatShamir.Discharge
open IntPrice

theorem calls_eq (d : Description) : V d = verifierCalls d := rfl

private theorem large_domain {d : Description} (valid : validOk d = true) :
    2 ≤ d.shape.n + d.protocol.logBlowup := by
  simp only [validOk, Bool.and_eq_true] at valid
  have hs : shapeOk d.shape = true := by tauto
  simp only [shapeOk, Bool.and_eq_true, decide_eq_true_eq] at hs
  omega

theorem fits128Int_iff_valid {d : Description} (valid : validOk d = true) :
    fits128Int d = true ↔ fits128 d := by
  rw [fits128Int, exact_test _ _ _ (domain d (large_domain valid)), fits128, repeated_eq]
  rfl

theorem fits128Int_iff {d : Description} (reg : Registered d) :
    fits128Int d = true ↔ fits128 d :=
  fits128Int_iff_valid reg.1

private theorem nonneg (d : Description) :
    0 ≤ (cfgOf d).upper ∧ 0 ≤ repeated d ∧ 0 ≤ J (verifierCalls d) := by
  have ha := atom_nonneg
  have hc := accepted_bound.1
  refine ⟨?_,?_,?_⟩
  · rw [cfgOf, price]
    positivity
  · rw [repeated_eq]
    positivity
  · unfold J
    positivity

/-- No premise about the previous numerical threshold. -/
theorem upper_of_int {d : Description} (valid : validOk d = true)
    (h : fits128Int d = true) : (cfgOf d).upper ≤ 1/2^128 := by
  obtain ⟨a,b,c⟩ := nonneg d
  apply le_trans _ ((fits128Int_iff_valid valid).mp h)
  exact (le_add_of_nonneg_right b).trans
    ((le_mul_of_one_le_left (add_nonneg a b) (le_add_of_nonneg_right (by positivity))).trans
      (le_add_of_nonneg_right c))

theorem ok128_of_int {d : Description} (valid : validOk d = true)
    (wf : (cfgOf d).WFc) (ht : (cfgOf d).T₁ - 1 ≤ (cfgOf d).N₁)
    (hq : (cfgOf d).q ≤ (cfgOf d).T₁ - 1) (hp : 0 < (cfgOf d).N₁)
    (h : fits128Int d = true) : (cfgOf d).Ok128 :=
  ⟨wf,ht,hq,hp,upper_of_int valid h⟩

set_option exponentiation.threshold 512
private theorem tiny : leastThreshold (121*2^0*2^(0+6)) = 9 := by
  have h : Nat.sqrt 78 = 8 := (Nat.eq_sqrt.mpr ⟨by decide, by decide⟩).symm
  change (if Nat.sqrt 78 * Nat.sqrt 78 = 78 then Nat.sqrt 78 else Nat.sqrt 78 + 1) = 9
  rw [h]
  decide

/-- The numeric comparison alone cannot replace validation of the configuration. -/
theorem test_without_wf :
    ∃ d, fits128Int d = true ∧ ¬ (cfgOf d).WFc := by
  let x := Fibonacci.vector 0 6 64
  let d := { x with protocol := { x.protocol with lanes := 0 } }
  refine ⟨d, ?_, fun h => ?_⟩
  · simp only [fits128Int, configOf, d, x, Fibonacci.vector, tiny]
    decide
  exact (by decide : ¬ 1 ≤ (0:ℕ)) h.2.2.2.1

theorem test_without_side :
    ∃ d, fits128Int d = true ∧ ¬ (cfgOf d).q ≤ (cfgOf d).T₁ - 1 := by
  refine ⟨Fibonacci.vector 0 6 64, ?_, ?_⟩
  · simp only [fits128Int, configOf, Fibonacci.vector, tiny]
    decide
  · simp only [cfgOf, Config.withM31, configOf, Fibonacci.vector, tiny]
    decide

#print axioms test_without_side
#print axioms calls_eq
#print axioms fits128Int_iff_valid
#print axioms fits128Int_iff
#print axioms upper_of_int
#print axioms ok128_of_int
#print axioms test_without_wf
end StarkGen.FiatShamir.Discharge
