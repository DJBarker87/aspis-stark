import StarkGen.FiatShamir.Discharge.Charges
import StarkGen.FiatShamir.Schedule
import P5.Numbers

/-! A sufficient registration inequality for the cost of a single submission. -/
open V2.Sound V2.Sound.RO
open StarkGen.Bytecode
noncomputable section
namespace StarkGen.FiatShamir.Discharge

theorem registered_factor (d : Description) (reg : Registered d) :
    genFactor d < 1 + 1 / (2:ℚ)^92 := by
  have hv := reg.1
  simp only [validOk, Bool.and_eq_true] at hv
  have hs : shapeOk d.shape = true := by tauto
  have hp : protocolOk d.shape d.protocol = true := by tauto
  simp only [shapeOk, protocolOk, Bool.and_eq_true, decide_eq_true_eq] at hs hp
  have hm : maxFieldCount d ≤ 508 := by unfold maxFieldCount; omega
  have ho : d.protocol.oodPoints ≤ 4 := by omega
  have hb : 0 < base := lt_of_lt_of_le (by norm_num) base_lower
  have room (n : ℕ) (x : ℚ) (h1 : (n : ℚ) * x ≤ 508 / 2^101) :
      (n : ℚ) * x < 1 ∧ 1 < (1 + 1 / (2:ℚ)^92) * (1 - n * x) := by
    constructor
    · exact h1.trans_lt (by norm_num)
    · have h2 : (1 + 1 / (2:ℚ)^92) * (1 - 508 / 2^101) ≤
          (1 + 1 / (2:ℚ)^92) * (1 - n * x) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      exact lt_of_lt_of_le (by norm_num) h2
  have inflate (y x : ℚ) (n : ℕ) (hy : 0 ≤ y) (hx : 0 ≤ x)
      (up : y ≤ 1+x) (small : n*x < 1)
      (gap : 1 < (1+1/(2:ℚ)^92)*(1-n*x)) : y^n < 1+1/(2:ℚ)^92 := by
    apply (mul_lt_mul_iff_left₀ (sub_pos.mpr small)).mp
    exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hy up n)
      (sub_nonneg.mpr small.le)).trans_lt ((power_bound x hx n).trans_lt gap)
  unfold genFactor
  rw [max_lt_iff, max_lt_iff]
  refine ⟨⟨by norm_num, ?_⟩, ?_⟩
  · have hm' : (maxFieldCount d : ℚ) ≤ 508 := by exact_mod_cast hm
    obtain ⟨s, r⟩ := room (maxFieldCount d) (1 / 2^101) (by
      calc (maxFieldCount d : ℚ) * (1 / 2^101) ≤ 508 * (1 / 2^101) :=
            mul_le_mul_of_nonneg_right hm' (by positivity)
        _ = 508 / 2^101 := by ring)
    exact inflate _ (1 / 2^101) _ (mul_nonneg atom_nonneg (by positivity)) (by positivity)
      rounding s r
  · have hs := sub_nonneg.mpr (show base ≤ base^5 from
      le_self_pow₀ ((by norm_num : (1:ℚ) ≤ 200).trans base_lower) (by decide))
    have ho' : (d.protocol.oodPoints : ℚ) ≤ 4 := by exact_mod_cast ho
    obtain ⟨s, r⟩ := room d.protocol.oodPoints (1 / 2^100) (by
      calc (d.protocol.oodPoints : ℚ) * (1 / 2^100) ≤ 4 * (1 / 2^100) :=
            mul_le_mul_of_nonneg_right ho' (by positivity)
        _ ≤ 508 / 2^101 := by norm_num)
    exact inflate _ (1 / 2^100) _ (mul_nonneg accepted_bound.1 hs) (by positivity)
      ((mul_le_mul_of_nonneg_left (sub_le_self _ hb.le) accepted_bound.1).trans circle_rounding)
      s r

def repeated (d : Description) : ℚ :=
  let c := cfgOf d
  ((c.n - 1 : ℕ) : ℚ) * (c.rowCost .equality + c.rowCost .masked) +
    ((c.f - 1 : ℕ) : ℚ) * c.rowCost .finalRounds +
    (verifierCalls d : ℚ) * c.rowCost .copy

/-- The proposed test, retaining the registration query majorant. -/
def fits128 (d : Description) : Prop :=
  (1 + 1 / (2:ℚ)^92) * ((cfgOf d).upper + repeated d) + J (verifierCalls d) ≤ 1 / 2^128

theorem single_le (d : Description) (reg : Registered d) {L : ℕ} :
    genError d 0 1 L ≤ (1 + 1 / (2:ℚ)^92) * (ErrorBound (cfgOf d) + repeated d) + J L := by
  simp only [genError, genAllowance, Nat.cast_zero, Nat.cast_one, zero_mul, zero_add, one_mul]
  have h : ErrorBound (cfgOf d) + repeated d = genSubmission d := by
    simp only [repeated, genSubmission, add_assoc]
  rw [h]
  exact add_le_add (mul_le_mul_of_nonneg_right (registered_factor d reg).le
    (genSubmission_nonneg reg)) le_rfl

theorem single_of_fits128 (d : Description) (reg : Registered d) (test : fits128 d)
    : genError d 0 1 (verifierCalls d) ≤ 1 / 2^128 := by
  obtain ⟨_,h₁,h₂,h₃,_⟩ := of_decide_eq_true (show decide (cfgOf d).Ok128 = true from reg.2.2)
  exact (single_le d reg).trans ((add_le_add
    (mul_le_mul_of_nonneg_left (add_le_add (Config.errorBound_le_upper h₁ h₂ h₃) le_rfl)
      (by positivity)) le_rfl).trans test)

theorem repeated_eq (d : Description) :
    repeated d = (extraLinear (cfgOf d) : ℚ)*atom +
      ((verifierCalls d * (cfgOf d).L * (cfgOf d).copyDeg^2 : ℕ) : ℚ)*atom^2 := by
  have h : (cfgOf d).a = atom := rfl
  simp only [repeated, extraLinear, Config.rowCost, h]
  push_cast
  ring

theorem upper_single (d : Description) (reg : Registered d) {L : ℕ}
    (hJ : J L ≤ 1/2^200) {B : ℚ}
    (h : ErrorBound (cfgOf d) + repeated d ≤ B) :
    genError d 0 1 L ≤ (1 + 1 / (2:ℚ)^92) * B + 1/2^200 :=
  (single_le d reg).trans (add_le_add (mul_le_mul_of_nonneg_left h (by positivity)) hJ)

theorem repeated_le (d : Description) {n : ℕ}
    (hl : extraLinear (cfgOf d) ≤ n)
    (hq : verifierCalls d * (cfgOf d).L * (cfgOf d).copyDeg^2 ≤ 10^18) :
    repeated d ≤ (n : ℚ)*(21/20/2^155) + 10^18*(21/20/2^155)^2 := by
  rw [repeated_eq]
  have ha : atom ≤ 21/20/2^155 := (le_div_iff₀ (by positivity)).mpr atom_scaled
  exact add_le_add (mul_le_mul (Nat.cast_le.mpr hl) ha atom_nonneg (by positivity))
    (mul_le_mul (by exact_mod_cast hq) (pow_le_pow_left₀ atom_nonneg ha 2)
      (sq_nonneg _) (by positivity))

#print axioms repeated_le
#print axioms upper_single
#print axioms registered_factor
#print axioms single_le
#print axioms single_of_fits128
end StarkGen.FiatShamir.Discharge
