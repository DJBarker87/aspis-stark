import StarkGen.FiatShamir.Discharge.Margin
import StarkGen.Bytecode.PaymentConfig

open V2.Sound V2.Sound.RO
open StarkGen.Bytecode
noncomputable section
namespace StarkGen.FiatShamir.Discharge

abbrev fibD : Description := Fibonacci.vector 10 13 21
theorem fibR : Registered fibD := Fibonacci.registered_10_13.1
theorem fibS : Scope fibD := Fibonacci.registered_10_13.2

/-- The two circuits use identical domains and thresholds. -/
theorem fib_config : cfgOf fibD =
    { Payment.nkShape with
      dR := 12, cols := 4, base := 2, lanes := 5, helpers := 0,
      links := 0, dLink := 0, openings := 3, k := 2,
      K₀ := 30488541178539, K₁ := 22956078063841, K₂ := 5807341176865 } := by
  have ht : leastThreshold (121*1024*8388608) = 101951 := by
    have he : (121*1024*8388608+99)/100 = 10393820857 := by omega
    have hs : Nat.sqrt 10393820857 = 101950 :=
      (Nat.eq_sqrt.mpr ⟨by omega,by omega⟩).symm
    simp only [leastThreshold, he, hs, ite_eq_right (show 101950*101950 ≠ 10393820857 by omega)]
  simp only [cfgOf, configOf, fibD, Fibonacci.vector, show (2:ℕ)^10 = 1024 by omega,
    show (2:ℕ)^(10+13) = 8388608 by omega, ht]
  rfl

private theorem triples (x : ℚ) (lo : 0 ≤ x) (hi : x*64 ≤ 778/1000) :
    x^21 ≤ 7/10 * unit133 := by
  have h : (x*64)^3 ≤ 471/1000 :=
    (pow_le_pow_left₀ (by positivity) hi 3).trans (by norm_num)
  have g := pow_le_pow_left₀ (by positivity) h 7
  rw [← pow_mul,show 3*7 = 21 by decide,mul_pow] at g
  rw [unit133,mul_one_div,le_div_iff₀ (by positivity),
    show 133 = 6*21+7 by decide,pow_add,pow_mul,← mul_assoc,
    show (2:ℚ)^6 = 64 by norm_num]
  exact (mul_le_mul_of_nonneg_right g (by positivity : (0:ℚ) ≤ 2^7)).trans (by norm_num)

theorem fib_price : ErrorBound (cfgOf fibD) ≤ 4/5 * unit133 := by
  obtain ⟨_,h₁,h₂,h₃,_⟩ := of_decide_eq_true
    (show decide (cfgOf fibD).Ok128 = true from fibR.2.2)
  apply (Config.errorBound_le_upper h₁ h₂ h₃).trans
  have hu := upper_two (cfgOf fibD) rfl rfl rfl rfl (by
    rw [fib_config,Nat.choose_two_right]; decide)
  have hq : (cfgOf fibD).rowUpper .queries ≤ 7/10 * unit133 := by
    rw [fib_config]
    change ((25487:ℚ)/2097152)^21 ≤ _
    exact triples _ (by positivity) (by norm_num)
  have hn : (linear (cfgOf fibD) : ℚ) ≤ 300000 := by
    have g : linear (cfgOf fibD) ≤ 300000 := by rw [fib_config]; decide
    exact_mod_cast g
  have ha : atom ≤ 21/20/2^155 := (le_div_iff₀ (by positivity)).mpr atom_scaled
  refine hu.trans ((add_le_add (add_le_add hq (mul_le_mul hn ha atom_nonneg (by norm_num)))
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ atom_nonneg ha 2) (by positivity))).trans ?_)
  unfold unit133
  norm_num

theorem fib_single_price {L : ℕ} (hJ : J L ≤ 1/2^200) :
    genError fibD 0 1 L < 1 / 2^133 := by
  have h := repeated_le fibD (n := 550000) (by rw [fib_config]; decide)
    (by rw [fib_config]; decide)
  apply (upper_single fibD fibR hJ (add_le_add fib_price h)).trans_lt
  unfold unit133
  norm_num

#print axioms fib_price
#print axioms fib_single_price
end StarkGen.FiatShamir.Discharge
