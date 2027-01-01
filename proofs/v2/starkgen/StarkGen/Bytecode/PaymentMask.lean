import StarkGen.Bytecode.PaymentBridge
import StarkGen.Bytecode.Scoped

/-! The mask slot of f5w24_weights.rs, kind 4. The active rows are the
ones declared by the 139-link payment builder. -/
open Polynomial
namespace StarkGen.Bytecode.Payment
noncomputable section
local notation "cfg" => cfgOf payment_description
variable {E K : Type} [Field E] [Field K]

def maskPower (j : ℕ) := j%16 + 14*((j/16)%2)
def maskCoord (j : ℕ) : Option (Fin 10) :=
  if h : 64 ≤ j ∧ j ≤ 319 then some ⟨(j-64)/32, by omega⟩
  else if h : 960 ≤ j ∧ j ≤ 1023 then some ⟨8+(j-960)/32, by omega⟩
  else none

def maskSlot (x : Fin 10 → E) (j : ℕ) : E :=
  if j%16 < 14 then
    match maskCoord j with
    | some i => x i ^ maskPower j
    | none => 0
  else 0

def paymentZk : ZkWeights cfg E K where
  weight x r := maskSlot x (rowIdx (tau r))
  inactive r := if rowIdx r ∈ (sets.getD 0 default).rows then 0 else 1

theorem mask_slice (x : Fin 10 → E) (i : Fin 10) (j : ℕ) :
    Slice 27 (fun u => maskSlot (Function.update x i u) j) := by
  unfold maskSlot
  by_cases h : j%16 < 14
  · have hd : maskPower j ≤ 27 := by unfold maskPower; omega
    simp only [h,ite_true]
    cases maskCoord j with
    | none => exact Slice.const 0
    | some k =>
      by_cases he : k = i
      · subst k
        simp only [Function.update_self]
        exact ⟨X ^ maskPower j, by rw [natDegree_X_pow]; exact hd, fun u => by rw [eval_pow,eval_X]⟩
      · simp only [Function.update_of_ne he]
        exact Slice.const _
  · simp only [ite_eq_right h]
    exact Slice.const 0

theorem mask_payment : MaskDegree (paymentZk (E := E) (K := K)) :=
  fun x i r => mask_slice x i (rowIdx (tau r))

/-- In coefficient order the fourth claim reads precisely kind 4. -/
theorem coefficient_mask (x : Fin 10 → E) (r : IOP.Row cfg) :
    (paymentZk (K := K)).weight x (tau.symm r) = maskSlot x (rowIdx r) := by
  simp only [paymentZk,Equiv.apply_symm_apply]

#print axioms mask_payment
#print axioms coefficient_mask
end
end StarkGen.Bytecode.Payment
