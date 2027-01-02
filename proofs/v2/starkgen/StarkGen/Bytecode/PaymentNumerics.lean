import StarkGen.Bytecode.PaymentConfig
import StarkGen.NKBound

open V2.Sound Finset
namespace StarkGen.Bytecode.Payment

/-- Reuse the NK upper bound with the smaller three derived caps. -/
theorem payment_ok128 : (configOf payment_description).withM31.ok128 = true := by
  change (cfgOf payment_description).ok128 = true
  rw [payment_config]
  let c : Config := { nkShape with
    K₀ := 30488541178539, K₁ := 22956078063841,
    K₂ := 5807341176865 }
  have h := of_decide_eq_true (show decide nk.Ok128 = true from nk_ok128)
  obtain ⟨⟨a,b,z,l,o,q,r,f,g,t,x,y,w,s,d,e,u⟩,h₁,h₂,h₃,hu⟩ := h
  apply decide_eq_true
  refine ⟨⟨a,b,z,l,o,q,r,f,g,t,⟨x.1,x.2.1,x.2.2.1,?_⟩,⟨y.1,y.2.1,y.2.2.1,?_⟩,
    ⟨w.1,w.2.1,w.2.2.1,?_⟩,s,d,e,u⟩,h₁,h₂,h₃,?_⟩
  · change 1331 * 1 * 8388608^2 ≤ 3 * 1024 * 30488541178539
    omega
  · change 1331 * 3 * 2097152^2 ≤ 3 * 255 * 22956078063841
    omega
  · change 1331 * 3 * 524288^2 ≤ 3 * 63 * 5807341176865
    omega
  change c.upper ≤ _
  apply le_trans _ hu
  apply sum_le_sum
  intro i _
  cases i
  case affineBatch =>
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg atom)
    exact add_le_add (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (by decide))
      (Nat.cast_nonneg _)) le_rfl
  case fold₀ | fold₁ =>
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg atom)
    exact add_le_add (Nat.cast_le.mpr (by decide)) le_rfl
  all_goals exact le_rfl
#print axioms payment_ok128
end StarkGen.Bytecode.Payment
