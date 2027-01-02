import StarkGen.FiatShamir.Schedule
import StarkGen.Bytecode.Fibonacci

/-! The decoded model uses natural numbers for the slot counts.
The Rust wire format uses three unsigned 16-bit integers. -/
open V2.Sound V2.Sound.RO StarkGen.Bytecode
noncomputable section
namespace StarkGen.FiatShamir.Discharge

def slots (n : ℕ) : Description :=
  { Fibonacci.vector 10 13 21 with slotNodes := (441,441,n+1) }

theorem slots_checked (n : ℕ) : Registered (slots n) ∧ Scope (slots n) := by
  refine ⟨⟨?_,Fibonacci.registered_10_13.1.2.1,Fibonacci.registered_10_13.1.2.2⟩,
    Fibonacci.registered_10_13.2⟩
  have h := Fibonacci.registered_10_13.1.1
  simp only [validOk,formatOk,slots,Fibonacci.vector] at h ⊢
  exact h

/-- Arbitrarily large multiples of the unit probability, even at Q=0 and k=1. -/
theorem unbounded_single (m : ℕ) :
    ∃ d, Registered d ∧ Scope d ∧ (m : ℚ) ≤ genError d 0 1 (verifierCalls d) := by
  let d := slots (m*2^256)
  obtain ⟨r,s⟩ := slots_checked (m*2^256)
  refine ⟨d,r,s,?_⟩
  have hl : m*2^256 ≤ verifierCalls d := by
    change m*2^256 ≤ 177 + (441 + 441 + (m*2^256+1) + 3*21 + 3*(21-1))
    omega
  have hj (l : ℕ) : (l : ℚ) / 2^256 ≤ J l := by
    unfold J
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact le_add_of_nonneg_of_le (Nat.cast_nonneg _) (le_mul_of_one_le_right
      (Nat.cast_nonneg _) (le_add_of_nonneg_left (Nat.cast_nonneg _)))
  have h : (m : ℚ) ≤ (verifierCalls d : ℚ)/2^256 := by
    rw [le_div_iff₀ (by positivity)]
    exact_mod_cast hl
  simp only [genError,genAllowance,Nat.cast_zero,Nat.cast_one,zero_mul,zero_add,one_mul]
  exact (h.trans (hj _)).trans (le_add_of_nonneg_left
    (mul_nonneg (genFactor_nonneg d) (genSubmission_nonneg r)))

#print axioms slots_checked
#print axioms unbounded_single
end StarkGen.FiatShamir.Discharge
