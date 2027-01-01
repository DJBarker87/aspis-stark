import StarkGen.NKConfig
import StarkGen.Registration
import Sound.Campaign

/-!
# Error bound of the current payment verifier (139 copy links)

Part 1 bounds the generic error `ErrorBound nk` of `StarkGen.nk`
(`NKConfig.lean`) symbolically from the V2 facts of `Sound/Charges.lean`:
`ErrorBound nk = R + 469·(3892² − 3724²)·atom²`, `R ≤ (7/10)·2^-133` and the
increment is below `2^-277`. No binomial coefficient and no large power is
evaluated. Part 2 proves that the registration predicate `ok128` accepts
`nk.withM31` (which is `nk`), by a proof of the decided proposition, not by
evaluating the decision procedure.

-/

open Finset
open V2.Sound

namespace StarkGen

/-! ## Part 1. The generic bound -/

/-- The copy charge of `nk` is below `2^-277`. -/
theorem nk_copy_lt : nk.rowCost .copy < 1 / (2 : ℚ) ^ 277 := by
  rw [nk_rowCost_copy]
  have ha : atom ≤ (21 / 20) / (2 : ℚ) ^ 155 := (le_div_iff₀ (by positivity)).mpr atom_scaled
  have h1 := pow_le_pow_left₀ (mul_nonneg (by norm_num : (0 : ℚ) ≤ 3892) atom_nonneg)
    (mul_le_mul_of_nonneg_left ha (by norm_num : (0 : ℚ) ≤ 3892)) 2
  have h2 : 469 * (3892 * atom) ^ 2 ≤ 469 * (3892 * ((21 / 20) / (2 : ℚ) ^ 155)) ^ 2 :=
    mul_le_mul_of_nonneg_left h1 (by norm_num)
  have hnum : (469 : ℚ) * (3892 * (21 / 20)) ^ 2 < (2 : ℚ) ^ 33 := by norm_num
  have hpow : ((2 : ℚ) ^ 155) ^ 2 = (2 : ℚ) ^ 33 * (2 : ℚ) ^ 277 := by
    rw [← pow_mul, ← pow_add]
  have h3 : (469 : ℚ) * (3892 * ((21 / 20) / (2 : ℚ) ^ 155)) ^ 2 < 1 / (2 : ℚ) ^ 277 := by
    rw [← mul_div_assoc, div_pow, ← mul_div_assoc, hpow,
      div_lt_div_iff₀ (by positivity) (by positivity), one_mul]
    exact mul_lt_mul_of_pos_right hnum (by positivity)
  exact h2.trans_lt h3

/-- The increment of the copy charge from 133 to 139 links. -/
theorem copy_increment_le :
    469 * (3892 ^ 2 - 3724 ^ 2) * atom ^ 2 ≤ nk.rowCost .copy := by
  rw [nk_rowCost_copy]
  have : 0 ≤ 469 * (3724 * atom) ^ 2 := by positivity
  nlinarith only [this]

theorem copy_increment_lt :
    469 * (3892 ^ 2 - 3724 ^ 2) * atom ^ 2 < 1 / 1000 * unit133 := by
  refine (copy_increment_le.trans_lt nk_copy_lt).trans_le ?_
  unfold unit133
  rw [show (277 : ℕ) = 144 + 133 by rfl, pow_add, ← one_div_mul_one_div]
  apply mul_le_mul_of_nonneg_right ?_ (by positivity)
  exact one_div_le_one_div_of_le (by norm_num) (by norm_num)

/-- `ErrorBound nk ≤ (7/10)·2^-133 + 469·(3892² − 3724²)·atom²`. -/
theorem errorBound_nk_le :
    ErrorBound nk ≤ 7 / 10 * unit133 + 469 * (3892 ^ 2 - 3724 ^ 2) * atom ^ 2 := by
  rw [errorBound_nk_eq_R]
  have h := submission_bound
  unfold submitLimit at h
  linarith only [h]

/-- `ErrorBound nk < (701/1000)·2^-133`. -/
theorem errorBound_nk_lt_701 : ErrorBound nk < 701 / 1000 * unit133 := by
  have := errorBound_nk_le
  have := copy_increment_lt
  linarith

theorem errorBound_nk_lt_133 : ErrorBound nk < unit133 :=
  errorBound_nk_lt_701.trans (mul_lt_of_lt_one_left unit_pos (by norm_num))

/-- `ErrorBound nk < 2^-133.5`, stated as a comparison of squares. -/
theorem errorBound_nk_sq_lt : ErrorBound nk ^ 2 < 1 / 2 ^ 267 := by
  have h0 := errorBound_nonneg nk_wf
  have h := mul_self_lt_mul_self h0 errorBound_nk_lt_701
  rw [sq]
  refine h.trans_le ?_
  have hu : unit133 * unit133 = 1 / 2 ^ 266 := by
    unfold unit133; rw [one_div_mul_one_div, ← pow_add]
  calc 701 / 1000 * unit133 * (701 / 1000 * unit133)
      = (701 / 1000) ^ 2 * (unit133 * unit133) := by ring
    _ ≤ 1 / 2 * (1 / 2 ^ 266) := by
      rw [hu]; exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
    _ = 1 / 2 ^ 267 := by rw [one_div_mul_one_div, ← pow_succ']

/-- The registration bound: `ErrorBound nk < 2^-128`. -/
theorem errorBound_nk_lt : ErrorBound nk < 1 / 2 ^ 128 := by
  refine errorBound_nk_lt_133.trans_le ?_
  unfold unit133
  exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by decide))

/-! ## Part 2. The registration predicate -/

/-- `withM31` sets the atoms that `nk` already has. -/
theorem nk_withM31 : nk.withM31 = nk := rfl

theorem nk_withM31_sound : nk.withM31.WF ∧ ErrorBound nk.withM31 ≤ 1 / 2 ^ 128 := by
  rw [nk_withM31]
  exact ⟨nk_wf, errorBound_nk_lt.le⟩

/-- The closed-form query bound `((T₁−1)/N₁)^q ≤ (659/1000)·2^-133` at
`T₁ − 1 = 25487`, `N₁ = 2^21`, `q = 21` (the argument of `query_bound` in
`Sound/Numbers.lean`, whose helper `ratio` is private there). -/
theorem ratio_bound (x : ℚ) (hx : 0 ≤ x) (h : x * 64 ≤ 778 / 1000) :
    x ^ 21 ≤ (659 / 1000) * unit133 := by
  have b : (x * 64) ^ 3 ≤ 471 / 1000 :=
    (pow_le_pow_left₀ (by positivity) h 3).trans (by norm_num)
  have b' : ((x * 64) ^ 3) ^ 3 ≤ 1045 / 10000 :=
    (pow_le_pow_left₀ (by positivity) b 3).trans (by norm_num)
  have y := mul_le_mul (pow_le_pow_left₀ (by positivity) b' 2) b
    (by positivity) (by positivity)
  have le : (x * 64) ^ 21 * 128 ≤ 659 / 1000 := by
    rw [show 21 = (3 * 3) * 2 + 3 by decide, pow_add, pow_mul, pow_mul]
    exact (mul_le_mul_of_nonneg_right y (by norm_num : (0 : ℚ) ≤ 128)).trans (by norm_num)
  unfold unit133
  rw [mul_one_div, le_div_iff₀ (pow_pos (by norm_num) _),
    show 133 = 6 * 21 + 7 by decide, pow_add, pow_mul, ← mul_assoc, ← mul_pow]
  rw [show (2 : ℚ) ^ 6 = 64 by norm_num, show (2 : ℚ) ^ 7 = 128 by norm_num]
  exact le

theorem query_upper : ((25487 : ℚ) / 2097152) ^ 21 ≤ (659 / 1000) * unit133 :=
  ratio_bound _ (by positivity) (by norm_num)

/-- `upper nk` (the error bound with the query charge replaced by
`((T₁−1)/N₁)^q`) is at most the query upper term plus `ErrorBound nk`. -/
theorem nk_upper_le : nk.upper ≤ ((25487 : ℚ) / 2097152) ^ 21 + ErrorBound nk := by
  unfold Config.upper ErrorBound
  rw [tests, sum_insert (by decide : Test.queries ∉ others),
    sum_insert (by decide : Test.queries ∉ others)]
  have hq : nk.rowUpper .queries = ((25487 : ℚ) / 2097152) ^ 21 := by
    simp only [Config.rowUpper, ↓reduceIte]
    norm_num [nk]
  have ho : ∑ i ∈ others, nk.rowUpper i = ∑ i ∈ others, nk.rowCost i := by
    refine sum_congr rfl fun i hi => ?_
    have hne : i ≠ .queries := fun e => by subst e; exact absurd hi (by decide)
    simp only [Config.rowUpper, hne, ↓reduceIte]
  rw [hq, ho]
  have := rowCost_nonneg nk_wf .queries
  linarith

/-- The registration predicate accepts `nk.withM31` (kernel-checked; the
decided proposition is proved, the decision procedure is not evaluated). -/
theorem nk_ok128 : nk.withM31.ok128 = true := by
  rw [nk_withM31]
  unfold Config.ok128
  apply decide_eq_true
  unfold Config.Ok128 Config.WFc
  obtain ⟨a, b, c, la, co, q, r, f0, f1, t, j0, j1, j2, sh, degree, rounds, l0⟩ := nk_wf
  refine ⟨⟨a, b, c, la, co, q, r, f0, f1, t, j0, j1, j2, sh, degree, rounds, l0⟩,
    by norm_num [nk], by norm_num [nk], by norm_num [nk], ?_⟩
  refine nk_upper_le.trans ?_
  have h1 := query_upper
  have h2 := errorBound_nk_lt_701
  have h3 : (1 : ℚ) / 2 ^ 128 = 32 * unit133 := by
    unfold unit133
    norm_num
  rw [h3]
  have h4 := unit_pos
  generalize ((25487 : ℚ) / 2097152) ^ 21 = y at h1 ⊢
  linarith

#print axioms nk_copy_lt
#print axioms copy_increment_lt
#print axioms errorBound_nk_le
#print axioms errorBound_nk_lt_701
#print axioms errorBound_nk_lt_133
#print axioms errorBound_nk_sq_lt
#print axioms errorBound_nk_lt
#print axioms nk_withM31
#print axioms nk_withM31_sound
#print axioms ratio_bound
#print axioms query_upper
#print axioms nk_upper_le
#print axioms nk_ok128
end StarkGen
