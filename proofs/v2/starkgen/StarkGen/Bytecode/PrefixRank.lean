import StarkGen.Bytecode.PrefixFixed

/-! Mathematical rank tests in prefix.rs::Mask::guard and ranks, invoked
from prove.rs::prove_inner after Transcript::queries and the rho draw. -/
noncomputable section
namespace StarkGen.Zk.Prefix
open Bytecode Module
open V2.Sound (M F card_f)
open scoped Classical V2.Sound.Concrete
variable {d : Description}
local notation "cfg" => cfgOf d

theorem quintic_dimension : finrank M F = 5 := by
  have hn : V2.Sound.quintic ≠ 0 := fun h => by
    simpa [h] using V2.Sound.degree_f
  rw [(AdjoinRoot.powerBasis hn).finrank,AdjoinRoot.powerBasis_dim,V2.Sound.degree_f]

theorem heights (c : Config) :
    finrank M (BaseObs c M F) = 5*(c.openings-1+c.k+1) + 4*c.q ∧
    finrank F (Direct c F) = c.openings-1+c.k + 4*c.q := by
  simp [BaseObs,Points,Fibres,Direct,finrank_prod,finrank_pi_fintype,quintic_dimension]
  omega

variable (reg : Registered d) (a : Draw (cfgOf d) M F)

def rankTest : Prop :=
  finrank M (LinearMap.range (tape reg a).toMaps.basePad) =
    5*((cfg).openings-1+(cfg).k+1) + 4*(cfg).q ∧
  finrank F (LinearMap.range (tape reg a).toMaps.sparePad) = (cfg).openings-1+(cfg).k + 4*(cfg).q

def basisTest (uv : (F × F) × (F × F)) := uv.1.1 * uv.2.2 ≠ uv.1.2 * uv.2.1

def guard : Prop := basisTest a.uv ∧ rankTest reg a

theorem guard_iff : guard reg a ↔ (tape reg a).toMaps.Guard := by
  unfold guard rankTest
  rw [← (heights cfg).1,← (heights cfg).2]
  constructor
  · rintro ⟨det,b,s⟩
    exact ⟨Submodule.eq_top_of_finrank_eq b,Submodule.eq_top_of_finrank_eq s,det⟩
  · intro h
    rw [h.baseRank,h.spareRank,finrank_top,finrank_top]
    exact ⟨h.det,rfl,rfl⟩

#print axioms quintic_dimension
#print axioms heights
#print axioms guard_iff
end StarkGen.Zk.Prefix
