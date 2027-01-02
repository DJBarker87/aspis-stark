import StarkGen.FiatShamir.Discharge.Registered128
import StarkGen.FiatShamir.Discharge.Work

open V2.Sound V2.Sound.RO StarkGen.Bytecode
open scoped Classical V2.Sound.Concrete
namespace StarkGen.FiatShamir.Discharge
open Rust

theorem registered_proof_bound (d : Description) (reg : Registered128 d) (scope : Scope d)
    (fmt : SeedFormat) (suffix : Option Declared.Layout) (valid : ModeValid d suffix)
    (magic : Bytes) (u : User) (fits : ScheduleFits d fmt u (verifierCalls d) 0 1) :
    prob (event fun y : Words (verifierCalls d) =>
      modeFailure d reg.registered fmt suffix magic (byteRun u (verifierCalls d) [] y)) ≤
      1 / 2^128 := by
  apply le_trans _ reg.single
  cases suffix with
  | none => exact builtin_bound d reg.registered scope fmt magic u fits
  | some a => exact declared_bound d reg.registered (a := a) valid fmt magic u fits

theorem registered_work_bound (d : Description) (reg : Registered128 d) (scope : Scope d)
    (fmt : SeedFormat) (suffix : Option Declared.Layout) (valid : ModeValid d suffix)
    (magic : Bytes) (u : User) (L : ℕ) :
    prob (event fun y : Words L =>
      modeFailure d reg.registered fmt suffix magic (byteRun u L [] y)) ≤
      (1 + 1 / (2:ℚ)^92) * L / 2^128 + J L :=
  Rust.registered_work_bound d reg.registered scope fmt suffix valid magic u L

#print axioms registered_proof_bound
#print axioms registered_work_bound
end StarkGen.FiatShamir.Discharge
