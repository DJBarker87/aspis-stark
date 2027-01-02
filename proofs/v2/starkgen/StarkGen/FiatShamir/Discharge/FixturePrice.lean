import StarkGen.FiatShamir.Discharge.Work
import StarkGen.Bytecode.WalkCertificate

/-! Common price calculation for n = 10, blowup 2^14. -/
open V2.Sound V2.Sound.RO
open StarkGen.Bytecode
open scoped Classical V2.Sound.Concrete
noncomputable section
namespace StarkGen.FiatShamir.Discharge.Fixtures
open Rust

def priced (d : Description) : Config :=
  { cfgOf d with L := 665, T₀ := 144180, T₁ := 36048, T₂ := 9012 }

theorem geometry_eq (d : Description) (hn : d.shape.n = 10)
    (hb : d.protocol.logBlowup = 14) : cfgOf d = priced d := by
  have ht : leastThreshold (121*1024*16777216) = 144180 := by
    have he : (121*1024*16777216+99)/100 = 20787641713 := by omega
    have hs : Nat.sqrt 20787641713 = 144179 :=
      (Nat.eq_sqrt.mpr ⟨by omega,by omega⟩).symm
    simp only [leastThreshold, he, hs, ite_eq_right (show 144179*144179 ≠ 20787641713 by omega)]
  simp only [priced, cfgOf, configOf, hn, hb, show (2:ℕ)^10 = 1024 by omega,
    show (2:ℕ)^(10+14) = 16777216 by omega, ht]
  rfl

theorem query_price (q : ℕ) (h : 19 ≤ q) : ((36047:ℚ)/4194304)^q ≤ 16*unit133 :=
  (pow_le_pow_of_le_one (by norm_num : (0:ℚ) ≤ 36047/4194304) (by norm_num) h).trans
    (Fibonacci.q19 _ (by positivity) (by norm_num))

theorem price (d : Description) (eq : cfgOf d = priced d)
    (hu : (priced d).upper ≤ 17 * unit133)
    (hl : extraLinear (priced d) ≤ 1800000)
    (hq : verifierCalls d * (priced d).L * (priced d).copyDeg^2 ≤ 10^18)
    (hv : verifierCalls d ≤ 2000) : fits128 d := by
  have hJ : J (verifierCalls d) ≤ 1/2^200 :=
    (J_mono hv).trans (by unfold J; norm_num [Nat.choose_two_right])
  have hr := repeated_le d (n := 1800000) (by rw [eq]; exact hl) (by rw [eq]; exact hq)
  unfold fits128
  rw [eq]
  apply (add_le_add (mul_le_mul_of_nonneg_left (add_le_add hu hr) (by positivity)) hJ).trans
  unfold unit133
  norm_num

theorem single (d : Description) (reg : Registered d) (scope : Scope d)
    (test : fits128 d) (fmt : SeedFormat) (magic : Bytes) (u : User)
    {L : ℕ} (fits : ScheduleFits d fmt u L 0 1) :
    prob (event fun y : Words L => modeFailure d reg fmt none magic (byteRun u L [] y)) ≤
      1 / 2^128 := by
  have hl : L ≤ verifierCalls d := by simpa only [zero_add,mul_one] using fits.1
  apply (builtin_bound d reg scope fmt magic u fits).trans
  apply le_trans _ (single_of_fits128 d reg test)
  exact add_le_add le_rfl (J_mono hl)

#print axioms geometry_eq
#print axioms query_price
#print axioms price
#print axioms single
end StarkGen.FiatShamir.Discharge.Fixtures
