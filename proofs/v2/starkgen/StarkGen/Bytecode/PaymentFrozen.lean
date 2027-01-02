import StarkGen.Bytecode.PaymentSound
import StarkGen.Bytecode.PaymentDecode
import StarkGen.Bytecode.PaymentEquality

open V2.Sound
open V2.Sound.Record (excluded excluded_size)
open scoped Classical V2.Sound.Concrete
open StarkGen.Domain
noncomputable section
namespace StarkGen.Bytecode.Payment
set_option maxRecDepth 8192

local notation "pay" => payment_description
local notation "cfg" => cfgOf payment_description
local notation "I" => Last (depthOf pay registered_v1)
local notation "D₀" => geometry cfg (depthOf pay registered_v1)

local instance : Nonempty (Sample cfg I) := sample_exists pay registered_v1

def error (A : IOP.Air cfg I F G) (R : IOP.Relation cfg M F)
    (scan : IOP.Scan I) (P : IOP.Prover cfg D₀ excluded) : ℚ :=
  prob (event fun r : IOP.Coins cfg D₀ excluded =>
    IOP.Unexplained cfg D₀ A excluded (IOP.run cfg D₀ excluded P r) r scan (Equiv.refl _) R)

def Bounds (x : ℚ) : Prop := x ≤ 1 / 2^128 ∧ x < 701/1000 * unit133

variable (pub : ℕ → F) (bit : ℕ → Bool) (ξ : F)
  (scan : IOP.Scan I) (P : IOP.Prover cfg D₀ excluded)

theorem hand_bounds :
    Bounds (error (handLogical pub bit ξ D₀ paymentZk) (handRelation pub bit ξ D₀ paymentZk) scan P) := by
  have h := payment_concrete registered_v1 scope_v1 pub bit ξ scan P
  exact ⟨h.le.trans (by unfold unit133; norm_num),h⟩

theorem payment_v1_sound :
    Wire.Decodes bytes1 pay ∧
    Bounds (error (airOf pay pub bit ξ D₀ (verifierZk pay))
      (relOf pay pub bit ξ D₀ (verifierZk pay)) scan P) := by
  obtain ⟨codes,len⟩ := description_codes pay registered_v1
  have h := registered_error pay registered_v1 scope_v1 pub bit ξ D₀ (verifierZk pay)
    excluded scan P codes verifier_degree len card_f field_tower.2 excluded_size
  exact ⟨decode_v1,h.trans (Config.ok128_sound registered_v1.2.2).2,h.trans_lt current_bound⟩

theorem payment_v2_sound :
    Wire.Decodes bytes2 paymentV2 ∧
    Bounds (error (airOf paymentV2 pub bit ξ D₀ (verifierZk paymentV2))
      (relOf paymentV2 pub bit ξ D₀ (verifierZk paymentV2)) scan P) := by
  refine ⟨decode_v2,?_⟩
  exact (congrArg₂ (fun a r => Bounds (error a r scan P))
    (same_air pub bit ξ D₀ (verifierZk paymentV2))
    (to_v2_relation pub bit ξ D₀ (verifierZk paymentV2))).mpr
    (payment_v1_sound pub bit ξ scan P).2

#print axioms hand_bounds
#print axioms payment_v1_sound
#print axioms payment_v2_sound
end StarkGen.Bytecode.Payment
