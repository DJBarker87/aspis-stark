import StarkGen.FiatShamir.Discharge.Headline
import StarkGen.FiatShamir.Discharge.Millionths

open V2.Sound V2.Sound.RO StarkGen.Bytecode
open scoped Classical V2.Sound.Concrete
namespace StarkGen.FiatShamir.Discharge
open Rust

/-- One million units equal the full registration budget. -/
structure Certified (d : Description) (t : ℕ) : Prop where
  reg : Registered128 d
  scope : Scope d
  bound : genError d 0 1 (verifierCalls d) ≤ (t:ℚ)/1000000/2^128

theorem Certified.per_proof {d : Description} {t : ℕ} (h : Certified d t)
    (fmt : SeedFormat) (suffix : Option Declared.Layout) (valid : ModeValid d suffix)
    (magic : Bytes) (u : User) (fits : ScheduleFits d fmt u (verifierCalls d) 0 1) :
    prob (event fun y : Words (verifierCalls d) =>
      modeFailure d h.reg.registered fmt suffix magic (byteRun u (verifierCalls d) [] y)) ≤
      (t:ℚ)/1000000/2^128 := by
  apply le_trans _ h.bound
  cases suffix with
  | none => exact builtin_bound d h.reg.registered h.scope fmt magic u fits
  | some a => exact declared_bound d h.reg.registered (a := a) valid fmt magic u fits

theorem certificate {d : Description} (reg : Registered d) (scope : Scope d)
    (c : Config) (eq : cfgOf d = c) (v s t : ℕ) (hv : verifierCalls d = v)
    (hs : c.N₁ = 2^s) (ht : t ≤ 1000000) (check : millionths c v s t) :
    Certified d t := by
  obtain ⟨r,b⟩ := certify reg scope c eq v s t hv hs ht check
  exact ⟨r,scope,b⟩

set_option exponentiation.threshold 512

theorem fibonacci128 : Certified fibD 25011 :=
  certificate fibR fibS _ fib_config 1623 21 _ rfl rfl (by decide)
    (by unfold millionths; decide)

theorem payment128_v1 : Certified Payment.payment_description 30371 :=
  certificate Payment.registered_v1 Payment.scope_v1 _ Payment.payment_config
    1369 21 _ rfl rfl (by decide) (by unfold millionths; decide)

theorem payment128_v2 : Certified payD 30371 :=
  certificate payR payS _ (pay2_cfg.trans Payment.payment_config)
    1369 21 _ rfl rfl (by decide) (by unfold millionths; decide)

#print axioms Certified.per_proof
#print axioms certificate
#print axioms fibonacci128
#print axioms payment128_v1
#print axioms payment128_v2
end StarkGen.FiatShamir.Discharge
