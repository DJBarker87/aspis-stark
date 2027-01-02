import StarkGen.Bytecode.SeededStages
import StarkGen.Bytecode.SeededSelected
import StarkGen.Bytecode.SeededFanout
import StarkGen.Bytecode.SeededEarlier

/-! Both instruction properties hold for every block tape. The comparison does not require a successful guard on other tapes. -/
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


open Tapes
variable {I K : Type} [Field K] (c : Context d I K) (w : IOP.Witness (cfgOf d) M)
    (b : Blocks d (R d))

theorem selectBranches {P : Prop} [Decidable P] {α β : Type} {s t u v : α} {f : α → β}
    (yes : P → f s = f u) (no : ¬P → f t = f v) :
    f (if P then s else t) = f (if P then u else v) := by
  split
  · exact yes ‹_›
  · exact no ‹_›

theorem select_body (i : Fin (m d)) (v : Input d) :
    let x := (prefixAt b i).2
    let y := b.2
    selectedEntry (d := d) (hide y)
      (body c.reg c.header x (produce c w x v) (leafAt c w x v) true true i) =
      selectedEntry (d := d) (hide y) (disclosed c y (produce c w y v) i) := by
  intro x y
  unfold disclosed body
  dsimp only
  refine selectBranches ?_ ?_ <;> intro
  · rfl
  refine selectBranches ?_ ?_ <;> intro
  · rfl
  refine selectBranches ?_ ?_ <;> intro
  · exact select_tree c w v x y 0 _ (by intro h; contradiction) (by intro h; contradiction)
  refine selectBranches ?_ ?_ <;> intro
  · rfl
  have early : Same x y 0 := same b i (by omega) (by simp)
  refine selectBranches ?_ ?_ <;> intro
  · rfl
  refine selectBranches ?_ ?_ <;> intro
  · exact select_tree c w v x y 1 _ (fun _ => early.1) (by intro h; contradiction)
  refine selectBranches ?_ ?_ <;> intro
  · rw [stage_eq c w v x y (i.val-startAt d-(4*leaves d+13)) (mid_prefix b i (by omega) (by omega) (by omega))]
  have midT : Same x y (mid d) := mid_prefix b i (by omega) le_rfl (by omega)
  have adv : advanceAt d ≤ mid d := by unfold mid kappaAt affineAt; omega
  rw [midT.points adv]
  refine selectBranches ?_ ?_ <;> intro
  · rfl
  refine selectBranches ?_ ?_ <;> intro
  · exact select_tree c w v x y 2 _ (fun _ => early.1) (fun _ => midT)
  rw [end_eq c w v x y (i.val-startAt d-(4*leaves d+13+2*mid d+2*leaves d)) (tail_prefix b i (by omega))]

theorem visible (v : Msg d) (ok : output c w b = some v) (i : Fin (m d)) :
    selectedEntry (d := d) (hide b.2) (disclosed c b.2 v i) =
    selectedEntry (d := d) (hide b.2) (instruction c w b i) := by
  obtain ⟨a,z,rfl⟩ := Tapes.success b c w v ok
  by_cases lo : i.val < startAt d
  · simp only [instruction,disclosed,body,lo,ite_true,ite_self]
  have h := le_of_not_gt lo
  unfold instruction
  dsimp only
  rw [priv b i h,a,z]
  let x := (prefixAt b i).2
  let u := loadInput (d := d) b.1
  let e := body c.reg c.header x (produce c w x u) (leafAt c w x u) true true i
  refine (select_body c w b i u).symm.trans ?_
  split
  · rfl
  next no =>
    have offEq : e.on = false := Bool.eq_false_iff.mpr
      (fun on => no (Earlier.toPrior h (Earlier.safe_body c.reg c.hm c.header x _ _ _ _ i) on))
    change selectedEntry (d := d) (hide b.2) e = _
    simp [selectedEntry,offEq,off]

theorem agreement : Agreement c w b := ⟨fanout c w b,visible c w b⟩

#print axioms visible
#print axioms agreement

end Variable
end SourceModel
end StarkGen.Zk.Prefix.Seeded
