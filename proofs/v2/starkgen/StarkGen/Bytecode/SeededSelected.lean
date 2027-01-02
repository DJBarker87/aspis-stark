import StarkGen.Bytecode.SeededLeaves

/-! A disclosed salt identifies the tree and a queried leaf, even when more than one query opens the same folded leaf. -/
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
theorem used_salt (x : X d) (t : Tree) (j : ℕ) (hj : j < leaves d)
    (h : used x (saltIndex (leaves d) t j)) : ∃ i, queried x t i = j := by
  have low (s : Tree) (r : ℕ) (hr : r < leaves d) :
      saltIndex (leaves d) s r < 3*leaves d := by
    unfold saltIndex
    have h : s.val = 0 ∨ s.val = 1 ∨ s.val = 2 := by omega
    rcases h with h|h|h <;> rw [h] <;> omega
  have a := low t j hj
  rcases h with h|⟨b,h⟩|⟨b,h⟩|⟨b,i,h⟩|⟨b,i,k,_,h⟩
  · omega
  · unfold top treeStart at h; omega
  · obtain ⟨z,_,e⟩ := List.mem_map.mp h
    change nodeIndex (leaves d) b _ _ = _ at e
    unfold nodeIndex at e
    omega
  · have bound := query_range x i
    have r : queried x b i < leaves d := by unfold queried; split <;> omega
    have et : t = b := by
      have bt : b.val = 0 ∨ b.val = 1 ∨ b.val = 2 := by omega
      have tt : t.val = 0 ∨ t.val = 1 ∨ t.val = 2 := by omega
      unfold saltIndex at h
      apply Fin.ext
      rcases bt with bt|bt|bt <;> rcases tt with tt|tt|tt <;> rw [bt,tt] at h <;> omega
    subst b
    exact ⟨i,(Nat.add_left_cancel h).symm⟩
  · apply False.elim
    apply (not_le_of_gt a)
    rw [h]
    exact le_trans (Nat.le_add_right _ _) (le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))

variable {I K : Type} [Field K] (c : Context d I K) (w : IOP.Witness (cfgOf d) M)
    (v : Input d) (x y : X d)

theorem select_tree (t : Tree) (j : ℕ) (e : t = 1 → pre decodeF x = pre decodeF y)
    (h : t = 2 → Same x y (mid d)) :
    selectedEntry (d := d) (hide y) (tree d t (leafAt c w x v t) j) =
    selectedEntry (d := d) (hide y) (tree d t (publicLeaf y (produce c w y v) t) j) := by
  unfold tree
  dsimp only
  split
  next lo =>
    by_cases seen : ∃ i, queried y t i = j
    · have eq : leafAt c w x v t j = publicLeaf y (produce c w y v) t j := by
        rw [publicLeaf,dite_eq_left seen]
        exact (congrArg (leafAt c w x v t) seen.choose_spec.symm).trans
          (Parts.leaf_agree c w v x y t e h seen.choose)
      rw [eq]
    · have unused := mt (used_salt y t j lo) seen
      have bound := label_bound (d := d)
      unfold state at bound
      have lt : saltIndex (leaves d) t j < n d := by
        unfold saltIndex
        have a : t.val = 0 ∨ t.val = 1 ∨ t.val = 2 := by omega
        rcases a with a|a|a <;> rw [a] <;> omega
      have hidden : hide y (pin d (saltIndex (leaves d) t j)) = true := by
        simp only [hide,position lt,decide_eq_true_eq,unused,not_false_eq_true]
      simp only [selectedEntry,mark,one,hidden,ite_true,true_or]
  · rfl

#print axioms select_tree

end Variable
end SourceModel
end StarkGen.Zk.Prefix.Seeded
