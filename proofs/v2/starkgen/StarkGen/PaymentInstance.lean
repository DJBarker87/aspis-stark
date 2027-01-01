import StarkGen.PaymentRegistration
import StarkGen.PaymentLaws
import StarkGen.Geometry

/-! # Joint instantiation at the V2 mathematical payment model
The theorem applies to each statement and adaptive prover. A concrete
scan and an inhabitant of the prover type witness nonemptiness. -/

open Finset V2.Sound V2.Sound.IOP.Payment
open V2.Sound.Geom (v2Geometry v2Codes)
open scoped Classical V2.Sound.Concrete
noncomputable section
namespace StarkGen.Payment
open IOP.AtV2

local notation "D" => geo v2Geometry
local notation "m" => Record.excluded
local notation "I" => Fin 524288

local instance : Nonempty (Sample v2.withM31 I) := sampleV2

def scan : IOP.Scan I where
  order := univ.toList
  distinct := nodup_toList _
  all := by ext; simp

theorem payment_bound (s : Statement) (P : IOP.Prover v2 D m) :
    prob (event fun r : IOP.Coins v2 D m =>
      IOP.Unexplained v2 D (airOf (completeAir s v2Geometry)) m (IOP.run v2 D m P r) r
        scan perm (relOf (relation s v2Geometry))) ≤ 1 / 2^128 := by
  have rows : IOP.RowLayout v2 D (airOf (completeAir s v2Geometry)) perm
      (relOf (relation s v2Geometry)) :=
    rowLayout_to v2Geometry (completeAir s v2Geometry)
      (layout s v2Geometry (completeAir s v2Geometry))
  exact IOP.guarantee_ok128_laws v2 D (airOf (completeAir s v2Geometry)) m
    scan perm (relOf (relation s v2Geometry)) P payment_ok (codes_to v2Geometry v2Codes)
    rows (laws s v2Geometry) (Fintype.card_fin _) card_f field_tower.2 Record.excluded_size

private def zeroProver : IOP.Prover v2 D m where
  base := 0
  mask := 0
  helpers := 0
  total := 0
  semantic := fun _ _ _ => ⟨0, by simp⟩
  claims := 0
  endpoints := 0
  inactive := 0
  first := fun _ => ⟨0, by simp⟩
  V := 0
  second := fun _ => ⟨0, by simp⟩
  final := 0
  certificate := fun _ _ _ => ⟨0, by simp⟩

theorem inhabited_inputs : Nonempty (Statement × IOP.Prover v2 D m) :=
  ⟨⟨⟨false, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩, zeroProver⟩⟩

#print axioms payment_bound
#print axioms inhabited_inputs
end StarkGen.Payment
