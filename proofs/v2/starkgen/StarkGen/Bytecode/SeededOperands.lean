import StarkGen.Bytecode.SeededStateRange

/-! Two active requests with distinct first operands can always be charged
by guessing one of the two labels. A shared first operand must be a state. -/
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
variable {I K : Type} [Field K] (c : Context d I K) (w : IOP.Witness (cfgOf d) M)
  (b : Blocks d (R d))
local notation "op" => instruction c w b

theorem owns (i : Fin (m d)) : Own d (i.val-startAt d) (op i) := by
  unfold instruction
  dsimp only
  split
  · exact own_body _ _ _ _ _ _ _ _
  · exact inactive _

theorem above (i : Fin (m d)) (hi : (op i).on = true) : startAt d ≤ i.val := by
  by_contra! lo
  simp [instruction,body,lo,off] at hi

theorem repeated (i j : Fin (m d)) (ne : i ≠ j) (hi : (op i).on = true)
    (hj : (op j).on = true) (eq : (op i).left = (op j).left) :
    state d ≤ (op i).left.val := by
  by_contra! lo
  have x := (owns c w b i hi).1 lo
  rw [eq,(owns c w b j hj).1 (eq ▸ lo)] at x
  have a := above c w b i hi
  have y := above c w b j hj
  have e := congrArg (startAt d + ·) x
  rw [Nat.add_sub_of_le y,Nat.add_sub_of_le a] at e
  exact ne (Fin.ext e.symm)

def Fanout : Prop := ∀ i j, i ≠ j → (op i).on = true → (op j).on = true →
    state d ≤ (op i).left.val → (op i).left = (op j).left →
    (op i).pre = (op j).pre ∧ (op i).right = none ∧ (op j).right = none ∧
    (op i).tail ≠ (op j).tail

theorem pairs (fan : Fanout c w b) (i j : Fin (m d)) (ne : i ≠ j) :
    compatible (op i) (op j) := by
  by_cases ha : (op i).on = false
  · exact Or.inl ha
  by_cases hb : (op j).on = false
  · exact Or.inr (Or.inl hb)
  have hi := Bool.eq_true_of_not_eq_false ha
  have hj := Bool.eq_true_of_not_eq_false hb
  apply Or.inr
  apply Or.inr
  by_cases eq : (op i).left = (op j).left
  · exact Or.inr (Or.inr ⟨eq,fan i j ne hi hj (repeated c w b i j ne hi hj eq) eq⟩)
  by_cases a : (op j).right = some (op i).left
  · refine Or.inr (Or.inl ⟨Ne.symm eq,?_⟩)
    intro y
    obtain ⟨lt,lt'⟩ := (owns c w b j hj).2 _ a
    obtain ⟨gt,gt'⟩ := (owns c w b i hi).2 _ y
    exact (lt_asymm (lt' gt) (gt' lt))
  · exact Or.inl ⟨eq,a⟩

#print axioms repeated
#print axioms pairs
end Variable
end SourceModel
end StarkGen.Zk.Prefix.Seeded
