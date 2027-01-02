import StarkGen.Bytecode.PrefixCount

/-! Column spans for prefix.rs::ranks. Reversing the enumeration of
the free columns does not affect their span. -/
noncomputable section
namespace StarkGen.Zk.Prefix
open Bytecode Finset Module
open V2.Sound (M F)
open scoped Classical V2.Sound.Concrete

theorem span_units {L X J : Type} [Field L] [AddCommGroup X] [Module L X]
    [Fintype J] [DecidableEq J] (f : (J → L) →ₗ[L] X) :
    Submodule.span L (Set.range fun i => f (Pi.single i 1)) = LinearMap.range f := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact ⟨_,rfl⟩
  rintro _ ⟨x,rfl⟩
  have h : f x = ∑ i, x i • f (Pi.single i 1) := by
    rw [← show (∑ i, x i • (Pi.single i 1 : J → L)) = x by
          funext j; simp [Finset.sum_apply,Pi.single_apply]]
    simp [map_sum,Finset.sum_apply,Pi.single_apply]
  rw [h]
  exact Submodule.sum_mem _ fun i _ =>
    Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self i))

variable {d : Description} (reg : Registered d) (a : Draw (cfgOf d) M F)
local notation "cfg" => cfgOf d

def freeIndex (i : FreeIndex d) : Fin (2^(cfg).n) := (order reg).symm i.val

theorem freeIndex_spec (i : FreeIndex d) :
    order reg (freeIndex reg i) = i.val := (order reg).apply_symm_apply _

theorem free_indices : Set.range (freeIndex reg) =
    {j | freeRow d (rowIdx (order reg j))} := by
  ext j
  constructor
  · rintro ⟨i,rfl⟩
    simp only [Set.mem_ofPred_eq,freeIndex_spec]
    exact i.property
  intro h
  exact ⟨⟨order reg j,h⟩,(order reg).symm_apply_apply j⟩

theorem free_unit (i : FreeIndex d) :
    free d M (Pi.single i 1) = Pi.single (order reg (freeIndex reg i)) 1 := by
  funext r
  rw [freeIndex_spec]
  simp only [free,LinearMap.coe_mk,AddHom.coe_mk,Pi.single_apply,Subtype.ext_iff]
  split
  · rfl
  · rename_i h
    exact (ite_eq_right (show r ≠ i.val from fun e => h (e.symm ▸ i.property))).symm

theorem spare_unit (i : Fin (2^(cfg).n-(cfg).n*((cfg).dR+1))) :
    writeSpare reg (Pi.single i 1 : Spare cfg F) =
      Pi.single (order reg ⟨i.val,lt_of_lt_of_le i.isLt (Nat.sub_le _ _)⟩) 1 := by
  funext r
  simp only [writeSpare,LinearMap.coe_mk,AddHom.coe_mk,Pi.single_apply,
    ← Equiv.symm_apply_eq,Fin.ext_iff]
  split
  · rfl
  · have := (show i.val < start cfg from i.isLt)
    rw [ite_eq_right (by omega)]

def columnGuard : Prop :=
  basisTest a.uv ∧
  finrank M (Submodule.span M (Set.range fun i =>
    baseObservations reg a (Pi.single (order reg (freeIndex reg i)) 1))) =
      5*((cfg).openings-1+(cfg).k+1) + 4*(cfg).q ∧
  finrank F (Submodule.span F (Set.range fun i : Fin (2^(cfg).n-(cfg).n*((cfg).dR+1)) =>
    (observations reg a (Pi.single (order reg ⟨i.val,lt_of_lt_of_le i.isLt (Nat.sub_le _ _)⟩) 1)).1)) =
      (cfg).openings-1+(cfg).k + 4*(cfg).q

theorem columns_iff : columnGuard reg a ↔ guard reg a := by
  unfold guard rankTest columnGuard
  rw [← span_units,← span_units]
  have b (i) : (tape reg a).toMaps.basePad (Pi.single i 1) =
      baseObservations reg a (Pi.single (order reg (freeIndex reg i)) 1) := by
    rw [← free_unit reg i]; rfl
  have s (i : Fin (2^(cfg).n-(cfg).n*((cfg).dR+1))) : (tape reg a).toMaps.sparePad (Pi.single i 1) =
      (observations reg a (Pi.single (order reg ⟨i.val,lt_of_lt_of_le i.isLt (Nat.sub_le _ _)⟩) 1)).1 := by
    rw [← spare_unit reg i]; rfl
  rw [funext b,funext s]

#print axioms free_indices
#print axioms columns_iff
end StarkGen.Zk.Prefix
