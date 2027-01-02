import StarkGen.Bytecode.Fibonacci

/-! Collect the linear and quadratic prices before substituting any circuit. -/
open Finset V2.Sound
open StarkGen.Bytecode
noncomputable section
namespace StarkGen.FiatShamir.Discharge

def linear (c : Config) :=
  c.L * (c.lanes - 1 + c.n + c.helpers + 1 + c.n*c.dR + c.claims) +
    2*(c.q-1) + 1 + 2*c.f

def quadratic (c : Config) :=
  c.L*c.copyDeg^2 + (c.cols-1)*c.K₀ + 2*c.L + c.K₁ + c.K₂ + 2*c.dF*c.L

def extraLinear (c : Config) :=
  (c.n-1)*c.n*(1+c.dR)*c.L + (c.f-1)*2*c.f

/-- The out-of-domain term for two draws costs at most four times its
coefficient times the square of the field atom. -/
theorem upper_two (c : Config) (a : c.a = atom) (b : c.b = atom^2)
    (z : c.c = accepted) (k : c.k = 2)
    (small : quadratic c + c.L.choose 2 * (2*c.dO)^2 ≤ 10^18) :
    c.upper ≤ c.rowUpper .queries + (linear c : ℚ)*atom + 10^18*atom^2 := by
  have collect : ∑ i ∈ others, c.rowCost i =
      (linear c : ℚ)*atom + (quadratic c : ℚ)*atom^2 +
        (c.L.choose 2 : ℚ)*((c.dO : ℚ)*accepted)^2 := by
    simp [others, sum_insert, Config.rowCost, a, b, z, k, linear, quadratic]
    ring
  have h : ∑ i ∈ others, c.rowUpper i = ∑ i ∈ others, c.rowCost i := by
    apply sum_congr rfl
    intro i hi
    have ne : i ≠ Test.queries := by
      rintro rfl
      exact (by decide : Test.queries ∉ others) hi
    exact ite_eq_right ne
  have hz := mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (mul_nonneg (Nat.cast_nonneg (α := ℚ) c.dO) accepted_bound.1)
      (mul_le_mul_of_nonneg_left accepted_bound.2 (Nat.cast_nonneg c.dO)) 2)
    (Nat.cast_nonneg (c.L.choose 2))
  have hs : (quadratic c : ℚ) + (c.L.choose 2 : ℚ)*(2*c.dO)^2 ≤ 10^18 := by
    exact_mod_cast small
  rw [Config.upper,tests,sum_insert (by decide : Test.queries ∉ others),h,collect]
  linarith only [hz, mul_le_mul_of_nonneg_right hs (sq_nonneg atom)]

theorem upper_short (c : Config) (a : c.a = atom) (b : c.b = atom^2)
    (z : c.c = accepted) (k : c.k = 2)
    (small : quadratic c + c.L.choose 2 * (2*c.dO)^2 ≤ 10^18)
    (lin : linear c ≤ 300000)
    (query : c.rowUpper .queries ≤ 16 * unit133) :
    c.upper ≤ 17 * unit133 := by
  have ha : atom ≤ 21/20/2^155 := (le_div_iff₀ (by positivity)).mpr atom_scaled
  have hl : (linear c : ℚ) ≤ 300000 := by exact_mod_cast lin
  apply (upper_two c a b z k small).trans
  apply (add_le_add (add_le_add query (mul_le_mul hl ha atom_nonneg (by norm_num)))
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ atom_nonneg ha 2) (by positivity))).trans
  unfold unit133
  norm_num

#print axioms upper_two
#print axioms upper_short
end StarkGen.FiatShamir.Discharge
