import StarkGen.Bytecode.Registered

open V2.Sound Finset
namespace StarkGen.Bytecode.Fibonacci

/-- Group the 21 query factors in seven triples. -/
theorem q21 (x : ℚ) (lo : 0 ≤ x) (hi : x * 64 ≤ 778/1000) :
    x^21 ≤ 16 * unit133 := by
  have h : (x*64)^3 ≤ 1/2 :=
    (pow_le_pow_left₀ (by positivity) hi 3).trans (by norm_num)
  have h' := pow_le_pow_left₀ (by positivity) h 7
  rw [← pow_mul, show 3*7 = 21 by decide, mul_pow, one_div_pow] at h'
  apply le_trans _ (le_mul_of_one_le_left unit_pos.le (show (1:ℚ) ≤ 16 by norm_num))
  rw [unit133, show 133 = 7+6*21 by decide, pow_add, pow_mul,
    show (2:ℚ)^6 = 64 by norm_num, ← one_div_mul_one_div, ← div_eq_mul_one_div]
  exact (le_div_iff₀ (by positivity)).mpr h'

/-- At blowup 2^14, four groups of five suffice at the scaled ratio. -/
theorem q19 (x : ℚ) (lo : 0 ≤ x) (hi : x * 128 ≤ 111/100) :
    x^19 ≤ 16 * unit133 := by
  have h : (111/100:ℚ)^5 ≤ 2 := by norm_num
  have h' : (x*128)^19 ≤ 2^4 := (pow_le_pow_left₀ (by positivity) hi 19).trans
    ((pow_le_pow_right₀ (by norm_num : (1:ℚ) ≤ 111/100) (by decide : 19 ≤ 5*4)).trans
      (by rw [pow_mul]; exact pow_le_pow_left₀ (by positivity) h 4))
  rw [mul_pow] at h'
  rw [unit133, mul_one_div, show 133 = 7*19 by decide, pow_mul, show (2:ℚ)^7 = 128 by norm_num]
  exact (le_div_iff₀ (by positivity)).mpr (h'.trans (by norm_num))

/-- The other fourteen charges share a small linear or quadratic bound. -/
theorem upper (c : Config)
    (q : c.rowUpper .queries ≤ 16 * unit133)
    (small : ∀ i, i ≠ Test.queries →
      c.rowCost i ≤ 1000000 * atom ∨ c.rowCost i ≤ (1000:ℚ)^6 * atom^2) :
    c.upper ≤ 1 / 2^128 := by
  have a : 1000000 * atom ≤ unit133 := by linarith only [other_scaled,unit_pos]
  have b : (1000:ℚ)^6 * atom^2 ≤ unit133 := by
    have h := mul_le_mul_of_nonneg_right small_atom atom_nonneg
    have k : (1000:ℚ)^6 ≤ 2^70 := by
      apply le_trans (pow_le_pow_left₀ (by norm_num) (by norm_num : (1000:ℚ) ≤ 2^10) 6)
      rw [← pow_mul]
      exact pow_le_pow_right₀ (by norm_num) (by decide)
    apply (mul_le_mul_of_nonneg_right k (sq_nonneg atom)).trans
    linarith only [h,a,atom_nonneg]
  have ne : Test.queries ∉ others := by decide
  have hs : ∑ i ∈ others, c.rowUpper i ≤ ∑ _i ∈ others, unit133 := by
    apply sum_le_sum
    intro i hi
    have he : i ≠ Test.queries := by rintro rfl; contradiction
    rw [Config.rowUpper,ite_eq_right he]
    exact (small i he).elim (·.trans a) (·.trans b)
  rw [sum_const,show others.card = 14 by decide,nsmul_eq_mul] at hs
  rw [Config.upper,tests,sum_insert ne]
  apply (add_le_add q hs).trans
  rw [show (1:ℚ)/2^128 = 32*unit133 by
    rw [unit133,show 133 = 5+128 by decide,pow_add,← one_div_mul_one_div,← mul_assoc]
    norm_num]
  rw [← add_mul]
  exact mul_le_mul_of_nonneg_right (by norm_num) unit_pos.le

theorem ood (pairs rows : ℚ) (hp : 0 ≤ pairs) (hr : 0 ≤ rows)
    (bound : pairs * (rows * 2)^2 ≤ 1000^6) :
    pairs * (rows * accepted)^2 ≤ 1000^6 * atom^2 := by
  have h := mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (mul_nonneg hr accepted_bound.1)
      (mul_le_mul_of_nonneg_left accepted_bound.2 hr) 2) hp
  rw [← mul_assoc rows, mul_pow (rows * 2), ← mul_assoc] at h
  exact h.trans (mul_le_mul_of_nonneg_right bound (sq_nonneg _))

#print axioms upper
end StarkGen.Bytecode.Fibonacci
