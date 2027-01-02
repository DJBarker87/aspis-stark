import StarkGen.FiatShamir.Discharge.FitsBridge

open V2.Sound StarkGen.Bytecode
namespace StarkGen.FiatShamir.Discharge

/-- Decoded registration with the numerical step replaced. Scope also
checks the other lane and layout conditions used by the byte verifier. -/
structure Registered128 (d : Description) : Prop where
  valid : validOk d = true
  static : scopeOk d = true
  domains : s12 d = true
  wf : (cfgOf d).WFc
  threshold : (cfgOf d).T₁ - 1 ≤ (cfgOf d).N₁
  queries : (cfgOf d).q ≤ (cfgOf d).T₁ - 1
  positive : 0 < (cfgOf d).N₁
  price : fits128Int d = true

variable {d : Description}

theorem Registered128.registered (h : Registered128 d) : Registered d :=
  ⟨h.valid, h.static, decide_eq_true
    (ok128_of_int h.valid h.wf h.threshold h.queries h.positive h.price)⟩

theorem registered128_iff :
    Registered128 d ↔ Registered d ∧ s12 d = true ∧ fits128 d := by
  refine ⟨fun h => ⟨h.registered,h.domains,(fits128Int_iff h.registered).mp h.price⟩, ?_⟩
  rintro ⟨reg,domains,test⟩
  obtain ⟨wf,t,q,p,_⟩ := of_decide_eq_true (show decide (cfgOf d).Ok128 = true from reg.2.2)
  exact ⟨reg.1,reg.2.1,domains,wf,t,q,p,(fits128Int_iff reg).mpr test⟩

theorem Registered128.single (h : Registered128 d) :
    genError d 0 1 (verifierCalls d) ≤ 1/2^128 :=
  single_of_fits128 d h.registered (registered128_iff.mp h).2.2

/-- Even with no copy links, the quadratic oracle term bounds all three capacities. -/
theorem Registered128.capacity (h : Registered128 d) :
    d.slotNodes.1 + d.slotNodes.2.1 + d.slotNodes.2.2 ≤ 2^64 := by
  let v := verifierCalls d
  have hj : J v ≤ 1/2^128 := by
    have a := h.single
    simp only [genError,genAllowance,Nat.cast_zero,Nat.cast_one,zero_mul,zero_add,one_mul] at a
    exact (le_add_of_nonneg_left
      (mul_nonneg (genFactor_nonneg d) (genSubmission_nonneg h.registered))).trans a
  have hs : (v : ℚ)^2 ≤ ((2:ℚ)^64)^2 := by
    have hx := (div_le_iff₀ (by positivity : (0:ℚ) < 2^256)).mp (show
      ((v.choose 2 : ℚ) + v*((v:ℚ)+1))/2^256 ≤ 1/2^128 from hj)
    linarith only [hx, Nat.cast_nonneg (α := ℚ) v, Nat.cast_nonneg (α := ℚ) (v.choose 2)]
  have hv : v ≤ 2^64 := by exact_mod_cast (le_of_sq_le_sq hs (by positivity))
  apply le_trans _ hv
  unfold v verifierCalls merkleCalls
  omega

#print axioms Registered128.registered
#print axioms Registered128.domains
#print axioms registered128_iff
#print axioms Registered128.single
#print axioms Registered128.capacity
end StarkGen.FiatShamir.Discharge
