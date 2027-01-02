import StarkGen.FiatShamir.Discharge.FixturePrice
import StarkGen.FiatShamir.Discharge.FixtureRangeCheck

open V2.Sound V2.Sound.RO
open StarkGen.Bytecode
open scoped Classical V2.Sound.Concrete
noncomputable section
namespace StarkGen.FiatShamir.Discharge.Fixtures.RangeCheck
open Rust
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

private theorem eq : cfgOf d = priced d := geometry_eq d rfl rfl

private theorem upper : (priced d).upper ≤ 17 * unit133 := by
  apply upper_short _ rfl rfl rfl rfl
  · rw [Nat.choose_two_right]; decide
  · decide
  · exact query_price 19 (by decide)

theorem registered : Registered d ∧ Scope d := by
  obtain ⟨hw,hp,hs⟩ := Cert.result certified
  refine ⟨⟨?_,?_,?_⟩,?_⟩
  · unfold validOk degreeBound
    rw [hw,show d.poseidon = some Payment.params from rfl,Payment.poseidon_ok]
    simp only [Bool.and_eq_true]
    repeat' constructor
  · unfold scopeOk
    rw [hp]
    exact Eq.refl true
  · change (cfgOf d).ok128 = true
    rw [eq]
    apply decide_eq_true
    refine ⟨?_,by decide,by decide,by decide,upper.trans (by unfold unit133; norm_num)⟩
    unfold Config.WFc
    refine ⟨atom_nonneg,sq_nonneg _,accepted_bound.1,?_⟩
    decide
  · unfold Scope Bytecode.s8 Bytecode.s9 tailOk Bytecode.s10 Bytecode.s11
    rw [hw,hs]
    exact ⟨Eq.refl true,Eq.refl true,Eq.refl true,Eq.refl true,Eq.refl true⟩

theorem margin : fits128 d := price d eq upper (by decide) (by decide) (by decide)

theorem per_proof (fmt : SeedFormat) (magic : Bytes) (u : User) {L : ℕ}
    (fits : ScheduleFits d fmt u L 0 1) :
    prob (event fun y : Words L =>
      modeFailure d registered.1 fmt none magic (byteRun u L [] y)) ≤ 1 / 2^128 :=
  single d registered.1 registered.2 margin fmt magic u fits

theorem work (fmt : SeedFormat) (magic : Bytes) (u : User) (L : ℕ) :
    prob (event fun y : Words L =>
      modeFailure d registered.1 fmt none magic (byteRun u L [] y)) ≤
      (1 + 1 / (2:ℚ)^92) * L / 2^128 + J L :=
  registered_work_bound d registered.1 registered.2 fmt none trivial magic u L

#print axioms registered
#print axioms margin
#print axioms per_proof
#print axioms work
end StarkGen.FiatShamir.Discharge.Fixtures.RangeCheck
