import StarkGen.Registration

/-! # Registration of the original V2 configuration
Group the 21 query factors into seven triples. This avoids evaluating
the binomial coefficients or expanding the entire registration test. -/

open Finset V2.Sound
namespace StarkGen

private theorem triple_bound (x : ℚ) (lo : 0 ≤ x) (hi : x * 64 ≤ 778/1000) :
    x^21 ≤ unit133 := by
  have h : (x*64)^3 ≤ 1/2 :=
    (pow_le_pow_left₀ (by positivity) hi 3).trans (by norm_num)
  have h' := pow_le_pow_left₀ (by positivity) h 7
  rw [← pow_mul, show 3*7 = 21 by decide, mul_pow, one_div_pow] at h'
  rw [unit133, show 133 = 7+6*21 by decide, pow_add, pow_mul,
    show (2:ℚ)^6 = 64 by norm_num, ← one_div_mul_one_div, ← div_eq_mul_one_div]
  exact (le_div_iff₀ (by positivity)).mpr h'

theorem payment_upper : v2.upper ≤ 1 / 2^128 := by
  have q : v2.rowUpper .queries ≤ unit133 := by
    apply triple_bound _ (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
    change (25487 : ℚ) / 2097152 * 64 ≤ _
    norm_num
  have ne : Test.queries ∉ others := by decide
  have eq : ∑ i ∈ others, v2.rowUpper i = ∑ i ∈ others, cost i := by
    refine sum_congr rfl fun i hi => ?_
    exact (if_neg (show i ≠ Test.queries from fun h => ne (h ▸ hi))).trans (v2_rowCost i)
  rw [Config.upper, tests, sum_insert ne, eq]
  apply (add_le_add q others_bound).trans
  calc
    _ ≤ 2 * unit133 := by linarith only [unit_pos]
    _ ≤ _ := by
      rw [unit133, show 133 = 128+5 by decide, pow_add, ← one_div_mul_one_div,
        mul_left_comm]
      exact mul_le_of_le_one_right (by positivity) (by norm_num)

theorem payment_ok : v2.withM31.ok128 = true := by
  change v2.ok128 = true
  apply decide_eq_true
  have h := v2_wf
  exact ⟨⟨h.a_nonneg, h.b_nonneg, h.c_nonneg, h.lanes_pos, h.cols_pos, h.q_pos, h.rows,
    h.fold₀, h.fold₁, h.thresholds, h.johnson₀, h.johnson₁, h.johnson₂, h.shape,
    h.foldDegree, h.rounds, h.list₀⟩, by decide, by decide, by decide, payment_upper⟩

#print axioms payment_upper
#print axioms payment_ok
end StarkGen
