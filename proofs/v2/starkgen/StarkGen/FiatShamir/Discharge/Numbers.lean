import StarkGen.FiatShamir.Discharge.Parameters
import P5.Numbers

/-!
# Size of `genError`

`genError d Q k L = genFactor d * (Q * genReadLimit (cfgOf d) + k * genSubmission d) + J L`.
For every registered description:

* `genFactor_lt`: `genFactor d < 1 + 2^-95` when at most 63 field draws
  share one stage and there are at most 31 OOD points (the payment has 58
  and 3). The proof uses the payment's `inflate`, `rounding` and
  `circle_rounding` (`lean436/P5/Numbers.lean`).
* `genSubmission_le`: if `ErrorBound (cfgOf d) ≤ B` then
  `genSubmission d ≤ (1 + 2(n-1) + (f-1)) * B + verifierCalls d * rowCost copy`.
  Registration gives `B = 2^-128`.
* `genError_le`: the resulting bound on `genError` for `Q` reads and `k`
  submissions.
-/

open Finset
open V2.Sound V2.Sound.RO
open StarkGen StarkGen.IOP StarkGen.Bytecode StarkGen.FiatShamir
open scoped Classical

noncomputable section
namespace StarkGen.FiatShamir.Discharge

theorem genFactor_lt (d : Description) (hm : maxFieldCount d ≤ 63)
    (ho : d.protocol.oodPoints ≤ 31) : genFactor d < 1 + 1 / (2:ℚ)^95 := by
  have hb : 0 < base := lt_of_lt_of_le (by norm_num) base_lower
  have room (n : ℕ) (x : ℚ) (h1 : (n : ℚ) * x ≤ 63 / 2^101) :
      (n : ℚ) * x < 1 ∧ 1 < (1 + 1 / (2:ℚ)^95) * (1 - n * x) := by
    constructor
    · exact h1.trans_lt (by norm_num)
    · have h2 : (1 + 1 / (2:ℚ)^95) * (1 - 63 / 2^101) ≤
          (1 + 1 / (2:ℚ)^95) * (1 - n * x) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      exact lt_of_lt_of_le (by norm_num) h2
  unfold genFactor
  rw [max_lt_iff, max_lt_iff]
  refine ⟨⟨by norm_num, ?_⟩, ?_⟩
  · have hm' : (maxFieldCount d : ℚ) ≤ 63 := by exact_mod_cast hm
    obtain ⟨s, r⟩ := room (maxFieldCount d) (1 / 2^101) (by
      calc (maxFieldCount d : ℚ) * (1 / 2^101) ≤ 63 * (1 / 2^101) :=
            mul_le_mul_of_nonneg_right hm' (by positivity)
        _ = 63 / 2^101 := by ring)
    exact inflate _ (1 / 2^101) _ (mul_nonneg atom_nonneg (by positivity)) (by positivity)
      rounding s r
  · have hs := sub_nonneg.mpr (show base ≤ base^5 from
      le_self_pow₀ ((by norm_num : (1:ℚ) ≤ 200).trans base_lower) (by decide))
    have ho' : (d.protocol.oodPoints : ℚ) ≤ 31 := by exact_mod_cast ho
    obtain ⟨s, r⟩ := room d.protocol.oodPoints (1 / 2^100) (by
      calc (d.protocol.oodPoints : ℚ) * (1 / 2^100) ≤ 31 * (1 / 2^100) :=
            mul_le_mul_of_nonneg_right ho' (by positivity)
        _ ≤ 63 / 2^101 := by norm_num)
    exact inflate _ (1 / 2^100) _ (mul_nonneg accepted_bound.1 hs) (by positivity)
      ((mul_le_mul_of_nonneg_left (sub_le_self _ hb.le) accepted_bound.1).trans circle_rounding)
      s r

/-- Stage-price multiplicity of one submission other than the copy keys. -/
def stageCount (d : Description) : ℕ := 1 + 2 * ((cfgOf d).n - 1) + ((cfgOf d).f - 1)

theorem rowCost_le_errorBound {cfg : Config} (wf : cfg.WF) (i : Test) :
    cfg.rowCost i ≤ ErrorBound cfg :=
  (genReadLimit_ge cfg i).trans (genReadLimit_le_errorBound wf)

theorem genSubmission_le (d : Description) (hreg : Registered d) {B : ℚ}
    (hB : ErrorBound (cfgOf d) ≤ B) :
    genSubmission d ≤ (stageCount d : ℚ) * B + (verifierCalls d : ℚ) * (cfgOf d).rowCost .copy := by
  have wf := (Config.ok128_sound hreg.2.2).1
  have r (i : Test) := (rowCost_le_errorBound wf i).trans hB
  have h1 := mul_le_mul_of_nonneg_left (add_le_add (r .equality) (r .masked))
    (Nat.cast_nonneg (α := ℚ) ((cfgOf d).n - 1))
  have h2 := mul_le_mul_of_nonneg_left (r .finalRounds)
    (Nat.cast_nonneg (α := ℚ) ((cfgOf d).f - 1))
  simp only [genSubmission, stageCount]
  push_cast
  linarith

theorem genError_le (d : Description) (hreg : Registered d) {B : ℚ}
    (hB : ErrorBound (cfgOf d) ≤ B) (hm : maxFieldCount d ≤ 63)
    (ho : d.protocol.oodPoints ≤ 31) (Q k L : ℕ) :
    genError d Q k L ≤ (1 + 1 / (2:ℚ)^95) *
      ((Q : ℚ) * B + (k : ℚ) * ((stageCount d : ℚ) * B +
        (verifierCalls d : ℚ) * (cfgOf d).rowCost .copy)) + J L := by
  have wf := (Config.ok128_sound hreg.2.2).1
  have hR : genReadLimit (cfgOf d) ≤ B := (genReadLimit_le_errorBound wf).trans hB
  have hS := genSubmission_le d hreg hB
  have hA : genAllowance d Q k ≤ (Q : ℚ) * B + (k : ℚ) * ((stageCount d : ℚ) * B +
      (verifierCalls d : ℚ) * (cfgOf d).rowCost .copy) := by
    unfold genAllowance
    exact add_le_add (mul_le_mul_of_nonneg_left hR (Nat.cast_nonneg _))
      (mul_le_mul_of_nonneg_left hS (Nat.cast_nonneg _))
  have hA0 : 0 ≤ genAllowance d Q k := by
    unfold genAllowance
    exact add_nonneg (mul_nonneg (Nat.cast_nonneg _) (genReadLimit_nonneg wf))
      (mul_nonneg (Nat.cast_nonneg _) (genSubmission_nonneg hreg))
  unfold genError
  have hF := (genFactor_lt d hm ho).le
  have := mul_le_mul hF hA hA0 (by positivity)
  linarith

/-- The registration bound `ErrorBound ≤ 2^-128` in `genError_le`. -/
theorem genError_le_registered (d : Description) (hreg : Registered d)
    (hm : maxFieldCount d ≤ 63) (ho : d.protocol.oodPoints ≤ 31) (Q k L : ℕ) :
    genError d Q k L ≤ (1 + 1 / (2:ℚ)^95) *
      ((Q : ℚ) * (1 / 2^128) + (k : ℚ) * ((stageCount d : ℚ) * (1 / 2^128) +
        (verifierCalls d : ℚ) * (cfgOf d).rowCost .copy)) + J L :=
  genError_le d hreg (Config.ok128_sound hreg.2.2).2 hm ho Q k L

theorem J_mono {a b : ℕ} (h : a ≤ b) : J a ≤ J b := by
  unfold J
  apply div_le_div_of_nonneg_right _ (by positivity)
  have h1 : (a.choose 2 : ℚ) ≤ b.choose 2 := by exact_mod_cast Nat.choose_le_choose 2 h
  have h2 : (a : ℚ) ≤ b := by exact_mod_cast h
  have h3 : (a : ℚ) * (a + 1) ≤ b * (b + 1) :=
    mul_le_mul h2 (by linarith) (by positivity) (by positivity)
  linarith

theorem copy_cost_le (cfg : Config) (ha : cfg.a = atom) :
    cfg.rowCost .copy ≤ cfg.L * (cfg.copyDeg * (21 / 20 / 2^155))^2 := by
  have hs : atom ≤ 21 / 20 / 2^155 := by
    rw [le_div_iff₀ (by positivity)]; exact atom_scaled
  simp only [Config.rowCost, ha]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  exact pow_le_pow_left₀ (mul_nonneg (Nat.cast_nonneg _) atom_nonneg)
    (mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg _)) 2

section Registered

open V2.Sound.Record (excluded excluded_size)
open StarkGen.Domain
open scoped V2.Sound.Concrete

variable (d : Description) (hreg : Registered d)

local instance instSampleNum : Nonempty (StarkGen.Sample (cfgOf d) (Last (depthOf d hreg))) :=
  sample_exists d hreg

/-- `registered_uncovered` with the registration bound on each read. -/
theorem registered_uncovered_le (hm : maxFieldCount d ≤ 63) (ho : d.protocol.oodPoints ≤ 31)
    (fmt : SeedFormat) (e : Fin orderF ≃ F)
    (decode : GenPacking (genSchedule d hreg e)
      (IOP.Game (cfgOf d) (geometry (cfgOf d) (depthOf d hreg)) excluded))
    (book : Book (IOP.Game (cfgOf d) (geometry (cfgOf d) (depthOf d hreg)) excluded)
      Bytes (GenRaw (genSchedule d hreg e)))
    (u : User) (Q : ℕ) :
    prob (event fun y : Words Q =>
      ¬ genCovered d hreg fmt e decode book u Q (byteRun u Q [] y)) ≤
      (1 + 1 / (2:ℚ)^95) * ((Q : ℚ) * (1 / 2^128)) + J Q := by
  have h := registered_uncovered d hreg fmt e decode book u Q
  have wf := (Config.ok128_sound hreg.2.2).1
  have hR : genReadLimit (cfgOf d) ≤ 1 / 2^128 := genReadLimit_le_pow128 hreg
  have hF := (genFactor_lt d hm ho).le
  have := mul_le_mul hF (mul_le_mul_of_nonneg_left hR (Nat.cast_nonneg (α := ℚ) Q))
    (mul_nonneg (Nat.cast_nonneg _) (genReadLimit_nonneg wf)) (by positivity)
  linarith

end Registered

#print axioms registered_uncovered_le
#print axioms genFactor_lt
#print axioms genSubmission_le
#print axioms genError_le
#print axioms genError_le_registered
#print axioms J_mono
#print axioms copy_cost_le

end StarkGen.FiatShamir.Discharge
