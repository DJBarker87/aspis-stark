import StarkGen.FiatShamir.Discharge.Registered128

/-! Certified upper bounds expressed in millionths of the registration budget. -/
open V2.Sound StarkGen.Bytecode
namespace StarkGen.FiatShamir.Discharge
open IntPrice

def millionths (c : Config) (v s t : ℕ) : Prop :=
  1000000 * ((2^92+1)*U c v (s*c.q) + j v*(W c.k (s*c.q) >>> 164)) ≤
    t * (W c.k (s*c.q) >>> 36)

theorem scaled_price (c : Config) (v s t : ℕ) (hs : c.N₁ = 2^s)
    (check : millionths c v s t) :
    (1 + 1/(2:ℚ)^92) *
        (c.withM31.upper + ((deltaA c : ℚ)*atom + (deltaB c v : ℚ)*atom^2)) +
        J v ≤ (t:ℚ)/1000000/2^128 := by
  let sq := s*c.q
  have hm : 512 ≤ M sq := le_max_left _ _
  have hw := W_pos c.k (s*c.q)
  have hj : J v = (j v : ℚ) / 2^256 := by
    simp [J, j, pairs, Nat.choose_two_right]
  unfold millionths at check
  rw [← Nat.cast_le (α := ℚ)] at check
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat,
    Nat.cast_one, scaled c v s hs] at check
  rw [shift c.k sq 164 (by omega), shift c.k sq 36 (by omega)] at check
  rw [hj, ← mul_le_mul_iff_left₀ (show (0:ℚ) < 2^92 * W c.k (s*c.q) by positivity)]
  linarith only [check]

theorem certify {d : Description} (reg : Registered d) (scope : Scope d)
    (c : Config) (eq : cfgOf d = c) (v s t : ℕ) (hv : verifierCalls d = v)
    (hs : c.N₁ = 2^s) (ht : t ≤ 1000000) (check : millionths c v s t) :
    Registered128 d ∧ genError d 0 1 (verifierCalls d) ≤ (t:ℚ)/1000000/2^128 := by
  have upper : (1 + 1/(2:ℚ)^92) * ((cfgOf d).upper + repeated d) + J (verifierCalls d)
      ≤ (t:ℚ)/1000000/2^128 := by
    rw [← eq] at hs
    rw [← eq, ← hv] at check
    rw [repeated_eq]
    exact scaled_price (cfgOf d) (verifierCalls d) s t hs check
  have test : fits128 d := upper.trans (div_le_div_of_nonneg_right
    ((div_le_one (by norm_num : (0:ℚ) < 1000000)).mpr (by exact_mod_cast ht)) (by positivity))
  obtain ⟨_,a,b,p,_⟩ := of_decide_eq_true (show decide (cfgOf d).Ok128 = true from reg.2.2)
  exact ⟨registered128_iff.mpr ⟨reg,scope.2.2.2.2,test⟩,
    (single_le d reg).trans ((add_le_add (mul_le_mul_of_nonneg_left
      (add_le_add (Config.errorBound_le_upper a b p) le_rfl) (by positivity)) le_rfl).trans upper)⟩

#print axioms scaled_price
#print axioms certify
end StarkGen.FiatShamir.Discharge
