import StarkGen.Bytecode.Checks
import StarkGen.Registration

/-!
# `Registered`

Registration as `register` (`crates/solmath-stark-air/src/register.rs`)
performs it, in the model of `Checks.lean`: `validate` on decoded fields
(`validOk`), S1 to S7 (`scopeOk`) and rule 14 (`config_ok128`), the Lean
predicate `Config.ok128` of `StarkGen/Registration.lean` at the M31 atoms.
-/

namespace StarkGen.Bytecode

def Registered (d : Description) : Prop :=
  validOk d = true ∧ scopeOk d = true ∧ (configOf d).withM31.ok128 = true

end StarkGen.Bytecode
