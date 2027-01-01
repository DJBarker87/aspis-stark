import StarkGen.Bytecode.Registered
import StarkGen.Geometry
import StarkGen.Strategy

/-! # The domain and cardinalities of a registered circuit
Use the total log size from the description. The two remaining premises
are statements about the AIR and its witness relation. -/

open V2.Sound (M F G card_f field_tower prob event)
open V2.Sound.Record (excluded excluded_size)
open scoped Classical V2.Sound.Concrete
open StarkGen.Bytecode
noncomputable section
namespace StarkGen.Domain

variable (a : Description) (h : Registered a)

include h in
theorem depth_bound : a.shape.n + a.protocol.logBlowup ≤ 28 := by
  have hv := h.1
  simp only [validOk, protocolOk, Bool.and_eq_true, decide_eq_true_eq, and_assoc] at hv
  exact hv.2.2.2.1

def depthOf (a : Description) (h : Registered a) : Depth :=
  ⟨a.shape.n + a.protocol.logBlowup - 4, by have := depth_bound a h; omega⟩

local notation "c" => Config.withM31 (configOf a)
local notation "I" => Last (depthOf a h)
local notation "D" => geometry c (depthOf a h)

theorem description_codes :
    IOP.Codes c D ∧ Fintype.card I = (configOf a).N₂ := by
  have lo : 4 ≤ a.shape.n := (Config.ok128_sound h.2.2).1.shape.1
  apply registered_codes _ _ h.2.2
  change 2^(a.shape.n + a.protocol.logBlowup) =
    2^(a.shape.n + a.protocol.logBlowup - 4 + 4)
  rw [Nat.sub_add_cancel (by omega)]

theorem sample_exists : Nonempty (Sample c I) := by
  have wf := (Config.ok128_sound h.2.2).1
  have bounds : (c).Ok128 := of_decide_eq_true h.2.2
  apply sample_nonempty
  rw [Fintype.card_prod, Fintype.card_fin 4]
  have card : Fintype.card I = (c).N₂ := (description_codes a h).2
  rw [card, mul_comm, ← wf.fold₁.1]
  exact bounds.2.2.1.trans bounds.2.1

local instance samples (a : Description) (h : Registered a) :
    Nonempty (Sample (configOf a).withM31 (Last (depthOf a h))) := sample_exists a h

theorem description_bound (A : IOP.Air c I F G) (scan : IOP.Scan I)
    (perm : IOP.Row c ≃ IOP.Row c) (R : IOP.Relation c M F) (P : IOP.Prover c D excluded)
    {bits layout slots} (rows : IOP.RowLayout c D A perm R)
    (laws : IOP.AirLaws c D A bits layout slots) :
    prob (event fun r : IOP.Coins c D excluded =>
      IOP.Unexplained c D A excluded (IOP.run c D excluded P r) r scan perm R) ≤ 1 / 2^128 := by
  obtain ⟨codes, len⟩ := description_codes a h
  exact IOP.guarantee_ok128_laws (configOf a) D A excluded scan perm R P h.2.2
    codes rows laws len card_f field_tower.2 excluded_size

#print axioms description_codes
#print axioms sample_exists
#print axioms description_bound
end StarkGen.Domain
