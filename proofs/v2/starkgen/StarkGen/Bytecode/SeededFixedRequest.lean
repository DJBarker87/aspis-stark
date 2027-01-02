import StarkGen.Bytecode.SeededAgreementProof
import StarkGen.Bytecode.SeededRequests

/-! Discharge the instruction hypothesis of the fixed projection theorem. -/
noncomputable section
namespace StarkGen.Zk.Prefix.Seeded
open Bytecode V2.ZK V2.ZK.Hybrid
open V2.Sound (M F)
open V2.Sound.RO (Digest radix)
open scoped Classical V2.Sound.Concrete
set_option synthInstance.maxSize 1024

namespace SourceModel
namespace Variable
open Layouts Future.Format
variable {d : Description}
local notation "cfg" => cfgOf d


open Future Shared
variable {I K V : Type} [Field K] [Fintype V] {a : ℕ}
  (c : Context d I K) (w : IOP.Witness (cfgOf d) M) (h : Lazy.History Bytes radix a)
  (project : Except Control.Error Bytes → V)

local instance fixedEq : DecidableEq Bytes := fun a b => Classical.propDecidable (a = b)
local notation "s₀" => writesAt c.reg c.hm

/-- The original wrapper interface with its original Slot outcome. -/
theorem fixed_request
    (valid : IOP.Valid cfg (relOf d c.input c.bit c.ξ c.D (verifierZk d)) w)
    (extra : Finset Bytes) :
    ∃ A : Finset Bytes, extra ⊆ A ∧ (∀ j, h.prior j ∈ A) ∧
      covered A (batch s₀).toProgram ∧ covered A (run c w) ∧
      Close ((uniformOfFintype (Table A)).bind fun t =>
          helper (trialAt c w h project (Shared.complete A (Lazy.initial h) t))
            (project (.error .config)))
        ((uniformOfFintype (Table A)).bind fun t =>
          ideal c (stopOnResult project) 0 8 (Shared.complete A (Lazy.initial h) t) none)
        (28 / (radix : ℝ) + bound d (m d) (m d) a 0 8) :=
  fresh_campaign c w h project valid (agreement c w) extra

#print axioms fixed_request

end Variable
end SourceModel
end StarkGen.Zk.Prefix.Seeded
