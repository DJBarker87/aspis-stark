import StarkGen.FiatShamir.Discharge.Registered128

/-! Logical redundancy of the three query checks after validation, WFc and
the integer test. The Rust procedure checks them before computing the price. -/
open V2.Sound StarkGen.Bytecode
namespace StarkGen.FiatShamir.Discharge

theorem side_of_int {d : Description} (valid : validOk d = true)
    (wf : (cfgOf d).WFc) (fit : fits128Int d = true) :
    (cfgOf d).T₁ - 1 ≤ (cfgOf d).N₁ ∧
    (cfgOf d).q ≤ (cfgOf d).T₁ - 1 ∧ 0 < (cfgOf d).N₁ := by
  let c := cfgOf d
  have w := Config.wf_of_WFc wf
  have hp : 0 < c.N₁ := by
    have h := w.johnson₁
    change 0 < (cfgOf d).N₁
    omega
  have hq : (((c.T₁-1:ℕ) : ℚ)/c.N₁)^c.q ≤ 1/2^128 := by
    apply le_trans _ (upper_of_int valid fit)
    rw [cfgOf, IntPrice.price]
    have := atom_nonneg
    have hc := accepted_bound.1
    apply le_add_of_nonneg_left
    positivity
  refine ⟨?_, ?_, hp⟩
  · by_contra! bad
    have large : (1:ℚ) ≤ ((c.T₁-1:ℕ) : ℚ)/c.N₁ :=
      (one_le_div (by exact_mod_cast hp : (0:ℚ) < c.N₁)).mpr (by exact_mod_cast bad.le)
    exact (by norm_num : ¬ (1:ℚ) ≤ 1/2^128) ((one_le_pow₀ large).trans hq)
  · simp only [validOk, Bool.and_eq_true] at valid
    have hs : shapeOk d.shape = true := by tauto
    have hc : protocolOk d.shape d.protocol = true := by tauto
    simp only [shapeOk,protocolOk,Bool.and_eq_true,decide_eq_true_eq] at hs hc
    have hn : 8 ≤ d.shape.n := by omega
    have hb : 9 ≤ d.shape.n + d.protocol.logBlowup := by omega
    have hq' : (cfgOf d).q ≤ 64 := by change d.protocol.queries ≤ 64; omega
    have hR : 256 ≤ (cfgOf d).dO := Nat.pow_le_pow_right (by decide : 0 < 2) hn
    have hN : 512 ≤ (cfgOf d).N₀ := Nat.pow_le_pow_right (by decide : 0 < 2) hb
    have ht : 256 < (cfgOf d).T₀ := by
      by_contra! h
      have a := (Nat.mul_le_mul hN hR).trans_lt w.list₀.2.1
      exact (by decide : ¬ 512 * 256 < 256^2) (a.trans_le (Nat.pow_le_pow_left h 2))
    have := w.thresholds.2
    omega

theorem registered128_of_wf {d : Description} (valid : validOk d = true)
    (static : scopeOk d = true) (domains : s12 d = true)
    (wf : (cfgOf d).WFc) (fit : fits128Int d = true) : Registered128 d := by
  obtain ⟨a,b,c⟩ := side_of_int valid wf fit
  exact ⟨valid,static,domains,wf,a,b,c,fit⟩

#print axioms side_of_int
#print axioms registered128_of_wf
end StarkGen.FiatShamir.Discharge
