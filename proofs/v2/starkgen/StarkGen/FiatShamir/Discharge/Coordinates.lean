import StarkGen.Bytecode.Prefix

/-! Criterion for identifying a coefficient index with its logical row
without applying a permutation. -/
open Finset StarkGen.Bytecode
namespace StarkGen.FiatShamir.Discharge

private theorem digits_sum (n j : ℕ) :
    (∑ i ∈ range n, (j / 4^i % 4) * 4^i) + j / 4^n * 4^n = j := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, add_assoc, pow_succ, ← Nat.div_div_eq_div_mul,
      mul_comm (4^n) 4, ← mul_assoc, ← add_mul,
      mul_comm _ 4, Nat.mod_add_div]
    exact ih

theorem one_digit (d : Description) (i : ℕ) (hi : i < d.shape.n / 2) :
    logicalIndex d (4^i) = 4^(d.shape.tau.getD i 0) := by
  unfold logicalIndex
  rw [sum_eq_single_of_mem i (mem_range.mpr hi)]
  · rw [Nat.div_self (by positivity), Nat.mod_eq_of_lt (by decide : 1 < 4), one_mul]
  intro j _ ne
  rcases ne.lt_or_gt with h|h
  · obtain ⟨k,e⟩ := Nat.exists_eq_add_of_le (show j+1 ≤ i by omega)
    rw [e, add_assoc, pow_add, Nat.mul_div_cancel_left _ (by positivity),
      pow_add, pow_one, Nat.mul_mod_right, zero_mul]
  · rw [Nat.div_eq_of_lt (pow_lt_pow_right₀ (by decide : (1:ℕ) < 4) h), Nat.zero_mod, zero_mul]

theorem direct_coordinates (d : Description) :
    (∀ j < 4^(d.shape.n / 2), logicalIndex d j = j) ↔
    ∀ i < d.shape.n / 2, d.shape.tau.getD i 0 = i := by
  constructor
  · intro h i hi
    have e := h (4^i) (pow_lt_pow_right₀ (by decide : (1:ℕ) < 4) hi)
    rw [one_digit d i hi] at e
    exact (pow_right_strictMono₀ (by decide : (1:ℕ) < 4)).injective e
  · intro h j hj
    have e := digits_sum (d.shape.n/2) j
    rw [Nat.div_eq_of_lt hj, zero_mul, add_zero] at e
    exact (sum_congr rfl fun i hi => by rw [h i (mem_range.mp hi)]).trans e

#print axioms one_digit
#print axioms direct_coordinates
end StarkGen.FiatShamir.Discharge
