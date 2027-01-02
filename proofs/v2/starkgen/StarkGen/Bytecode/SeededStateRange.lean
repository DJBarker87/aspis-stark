import StarkGen.Bytecode.SeededOwnership

/-! Both transcript chains read state labels. Only the two committed
roots can occur as their second operands. -/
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

theorem mid_bounds (d : Description) : rowEnd d < mid d ∧ affineAt d < mid d ∧
    kappaAt d+2 < mid d := by
  unfold mid kappaAt affineAt advanceAt
  omega

theorem own_stage (h : Binding) (x : X d) (v : Msg d) (p j : ℕ) (hj : j < 2*mid d) :
    Own d p (stage h x v j) := by
  obtain ⟨ha,hb,hc⟩ := mid_bounds d
  have bound := label_bound (d := d)
  have start : a0 d = state d + 9 := rfl
  have both {P : Prop} [Decidable P] {a b : Entry (n d)} (ha : Own d p a) (hb : Own d p b) :
      Own d p (if P then a else b) := by split <;> assumption
  unfold stage
  dsimp only [chain]
  repeat' first
    | apply both
    | exact inactive _
    | apply own_single <;> omega
    | apply own_root <;> (first | exact top_lt _ _ | omega)

theorem own_end (reg : Registered d) (x : X d) (v : Msg d) (p j : ℕ) (hj : j < 2*last d) :
    Own d p (endStage reg x v j) := by
  have bound := label_bound (d := d)
  have start : a1 d = state d + 9 + mid d := rfl
  have h : d.protocol.queryBlocks + 8 ≤ last d := by unfold last rhoAt; omega
  have e : queryCount d (scanQueries d (blocks x)) ≤ d.protocol.queryBlocks := min_le_left _ _
  unfold endStage
  dsimp only
  repeat' first
    | exact inactive _
    | apply own_single <;> omega
    | apply own_root <;> first | exact top_lt _ _ | omega
    | split

theorem own_body (reg : Registered d) (h : Binding) (x : X d) (v : Msg d)
    (payload : Tree → ℕ → Bytes) (c1 c2 : Bool) (i : Fin (m d)) :
    Own d (i.val-startAt d) (body reg h x v payload c1 c2 i) := by
  let l := leaves d
  let j := i.val-startAt d
  have hi : j < 6*l+13+2*mid d+2*last d := by
    have h' : i.val < startAt d+(6*l+13+2*mid d+2*last d) := i.isLt
    dsimp only [j]
    omega
  unfold body
  dsimp only
  split
  · exact inactive _
  split
  · exact inactive _
  split
  · simpa [offset] using own_tree (d := d) 0 (payload 0) (i.val-startAt d)
  split
  · have a := own_first (d := d) h (j-2*l) (by dsimp [j,l]; omega)
    rw [Nat.add_sub_of_le (by dsimp [j,l]; omega)] at a
    exact a
  split
  · exact inactive _
  split
  · have a := own_tree (d := d) 1 (payload 1) (j-(2*l+13))
    rw [show offset (leaves d) (mid d) 1 = 2*l+13 by rfl,Nat.add_sub_of_le (by dsimp [j,l]; omega)] at a
    exact a
  split
  · apply own_stage; omega
  split
  · exact inactive _
  split
  · have a := own_tree (d := d) 2 (payload 2) (j-(4*l+13+2*mid d))
    rw [show offset (leaves d) (mid d) 2 = 4*l+13+2*mid d by rfl,
      Nat.add_sub_of_le (by dsimp [j,l]; omega)] at a
    exact a
  · apply own_end
    dsimp only [j,l] at hi
    omega

#print axioms own_stage
#print axioms own_end
#print axioms own_body
end Variable
end SourceModel
end StarkGen.Zk.Prefix.Seeded
