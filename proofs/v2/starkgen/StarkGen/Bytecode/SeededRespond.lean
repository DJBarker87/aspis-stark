import StarkGen.Bytecode.SeededReveal

/-! Reconstruct the answer of a non-reserved slot from the public tape
or its single label. No private cell words enter this operation. -/
noncomputable section
namespace StarkGen.Zk.Prefix.Seeded
open Bytecode V2.ZK V2.ZK.Hybrid
open V2.Sound (M F)
open V2.Sound.RO (Digest radix)
open scoped Classical V2.Sound.Concrete
set_option synthInstance.maxSize 1024

namespace SourceModel
open V2.Sound.RO (reduce)

namespace Variable
open Layouts
variable {d : Description}
local notation "cfg" => cfgOf d

open Future.Format
variable (x : X d) (i : Fin (m d))

def answer : Answer (n d) :=
  if h : ∃ j, i = physical (d := d) j then .label h.choose
  else .known ((layout d).symm ((0,x),0) i)

def cell (j : Fin (cells d)) (t : Fin 256) : Fin (m d) :=
  ⟨(finProdFinEquiv (j,t)).val,lt_of_lt_of_le (finProdFinEquiv (j,t)).isLt
    (le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))⟩

theorem atCell (v : Words (m d)) (j : Fin (cells d)) (t : Fin 256) :
    (layout d v).1.1 j t = v (cell (d := d) j t) := by
  let u := cell (d := d) j t
  change v (address (mid d) (last d) (cells d) (leaves d) u) = v u
  have lo : u.val < cells d*256 + 3*leaves d :=
    lt_of_lt_of_le (finProdFinEquiv (j,t)).isLt (Nat.le_add_right _ _)
  unfold address
  dsimp only
  erw [ite_eq_left lo]

theorem atLabel (v : Words (m d)) (j : Fin (n d)) :
    (layout d v).2 j = v (physical (d := d) j) := rfl

theorem response (hi : startAt d ≤ i.val) (p : Private (cells d)) (u : Words (n d)) :
    value u (answer x i) = (layout d).symm ((p,x),u) i := by
  let a := (layout d).symm ((p,x),u)
  let b := (layout d).symm ((0,x),0)
  have ha : layout d a = ((p,x),u) := Equiv.apply_symm_apply _ _
  have hb : layout d b = ((0,x),0) := Equiv.apply_symm_apply _ _
  unfold answer
  split
  next h =>
    change u h.choose = a i
    exact (show u h.choose = a (physical (d := d) h.choose) by rw [← atLabel (d := d) a h.choose,ha]).trans
      (congrArg a h.choose_spec.symm)
  next h =>
    let y := fun j => if j = i then b j else a j
    have yp : (layout d y).1.1 = (layout d a).1.1 := by
      funext j t
      have lt : (cell (d := d) j t).val < startAt d :=
        lt_of_lt_of_le (finProdFinEquiv (j,t)).isLt (Nat.le_add_right _ _)
      rw [atCell,atCell]
      exact ite_eq_right (ne_of_lt (Fin.mk_lt_mk.mpr (lt_of_lt_of_le lt hi)) : cell (d := d) j t ≠ i)
    have labelsEq : (layout d y).2 = (layout d a).2 := by
      funext j
      rw [atLabel,atLabel]
      exact ite_eq_right (fun e => h ⟨j,e.symm⟩)
    have agree (j : Fin (m d)) (e : a j = b j) : y j = a j := by simp [y,e]
    have streams : (layout d a).1.2 = (layout d b).1.2 := by rw [ha,hb]
    have visible : (layout d y).1.2 = (layout d a).1.2 := by
      refine Prod.ext (agree _ (congrArg Prod.fst streams)) ?_
      have q := congrArg Prod.snd streams
      refine Prod.ext (agree _ (congrArg Prod.fst q)) ?_
      have r := congrArg Prod.snd q
      refine Prod.ext (agree _ (congrArg Prod.fst r)) ?_
      have s := congrArg Prod.snd r
      refine Prod.ext (agree _ (congrArg Prod.fst s)) ?_
      funext j
      exact agree _ (congrFun (congrArg Prod.snd s) j)
    have eq : y = a := (layout d).injective (Prod.ext (Prod.ext yp visible) labelsEq)
    change b i = a i
    exact (show y i = b i by simp [y]).symm.trans (congrFun eq i)

#print axioms response
#print axioms atCell
end Variable
end SourceModel
end StarkGen.Zk.Prefix.Seeded
