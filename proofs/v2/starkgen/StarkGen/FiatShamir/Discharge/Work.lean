import StarkGen.FiatShamir.Discharge.Modes

/-! The total number of byte-oracle calls includes the verifier's reads. -/
open V2.Sound V2.Sound.RO
open StarkGen.Bytecode
open scoped Classical V2.Sound.Concrete
noncomputable section
namespace StarkGen.FiatShamir.Discharge.Rust

theorem work_price (d : Description) (reg : Registered d) (L : ℕ) :
    genError d L 0 L ≤ (1 + 1 / (2:ℚ)^92) * L / 2^128 + J L := by
  have h := mul_le_mul (registered_factor d reg).le
    (mul_le_mul_of_nonneg_left (genReadLimit_le_pow128 reg) (Nat.cast_nonneg (α := ℚ) L))
    (mul_nonneg (Nat.cast_nonneg _) (genReadLimit_nonneg (Config.ok128_sound reg.2.2).1))
    (by positivity)
  simp only [genError,genAllowance,Nat.cast_zero,zero_mul,add_zero]
  rw [mul_one_div, ← mul_div_assoc] at h
  exact add_le_add h le_rfl

theorem registered_work_bound (d : Description) (reg : Registered d) (scope : Scope d)
    (fmt : SeedFormat) (suffix : Option Declared.Layout) (valid : ModeValid d suffix)
    (magic : Bytes) (u : User) (L : ℕ) :
    prob (event fun y : Words L => modeFailure d reg fmt suffix magic (byteRun u L [] y)) ≤
      (1 + 1 / (2:ℚ)^92) * L / 2^128 + J L := by
  have fit := all_reads reg fmt u L 0
  apply le_trans _ (work_price d reg L)
  cases suffix with
  | none => exact builtin_bound d reg scope fmt magic u fit
  | some a => exact declared_bound d reg (a := a) valid fmt magic u fit

theorem ordinary_work_bound (d : Description) (reg : Registered d) (scope : Scope d)
    (id : Digest) (magic : Bytes) (u : User) (L : ℕ) :
    prob (event fun y : Words L => Failure d reg id magic (byteRun u L [] y)) ≤
      (1 + 1 / (2:ℚ)^92) * L / 2^128 + J L :=
  (ordinary_bound d reg scope id magic u (all_reads reg (.bound id) u L 0)).trans
    (work_price d reg L)

#print axioms work_price
#print axioms registered_work_bound
#print axioms ordinary_work_bound
end StarkGen.FiatShamir.Discharge.Rust
