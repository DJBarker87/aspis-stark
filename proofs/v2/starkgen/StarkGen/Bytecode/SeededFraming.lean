import StarkGen.Bytecode.SeededOrdered

/-! The opening domain is variable length. Equality of two differently
framed byte strings need not imply equality of their state words. -/
noncomputable section
namespace StarkGen.Zk.Prefix.Seeded
open Bytecode V2.ZK V2.ZK.Hybrid
open V2.Sound (M F)
open V2.Sound.RO (Digest radix)
open scoped Classical V2.Sound.Concrete
set_option synthInstance.maxSize 1024

namespace Clock.Framing

def shifted : Digest := ⟨160 * 256^26,by decide⟩

theorem overlap :
    opening (List.replicate 6 0) 0 shifted = absorb 0 0 (record 0 []) := by
  decide

variable {l c : ℕ}

def pos (c l j : ℕ) (h : j < 6*l+1024) : Fin (width c l) :=
  ⟨c*256+3*l+j,by unfold width; omega⟩

def seedIndex (l : ℕ) : Fin (labels l) := ⟨9*l,by unfold labels; omega⟩
def endIndex (l : ℕ) : Fin (labels l) := ⟨9*l+119,by unfold labels; omega⟩

def startRow (c l : ℕ) := pos c l (2*l+1) (by omega)
def openRow (c l : ℕ) := pos c l (4*l+13+222) (by omega)

private theorem physical (c l : ℕ) (i : Fin (width c l)) (h : c*256+3*l ≤ i.val) :
    (address c l i).val = c*256+3*l+place l (i.val - (c*256+3*l)) := by
  unfold address
  dsimp only
  erw [ite_eq_right (not_lt.mpr h)]

private theorem loc (l k j : ℕ) (h : k = 6*l ∧ j = 2*l ∨
    k = 6*l+119 ∧ j = 4*l+13+220) : place l k = j := by
  unfold place
  split_ifs <;> omega

theorem positions {d : Description} (l : ℕ) (y : Words (width (cells d) l)) :
    (Layouts.split d l y).2 (seedIndex l) = y (pos (cells d) l (2*l) (by omega)) ∧
    (Layouts.split d l y).2 (endIndex l) = y (pos (cells d) l (4*l+13+220) (by omega)) := by
  let j := fun i : Fin (labels l) =>
    (⟨cells d*256+i.val,by unfold width; have := i.isLt; unfold labels at this; omega⟩ :
      Fin (width (cells d) l))
  have proj (i : Fin (labels l)) : (Layouts.split d l y).2 i = y (address (cells d) l (j i)) := rfl
  rw [proj,proj]
  constructor <;> apply congrArg y <;> apply Fin.ext <;>
    rw [physical _ _ _ (by dsimp [j,seedIndex,endIndex]; omega)] <;>
    apply congrArg (Nat.add _) <;> apply loc <;> dsimp [j,seedIndex,endIndex] <;> omega

theorem injective (hl : l ≤ 2^32) :
    ∃ x : Words (labels l), Function.Injective x ∧ x (seedIndex l) = 0 ∧
      x (endIndex l) = shifted := by
  let z : Words (labels l) := fun i => ⟨i.val+1,by
    have := i.isLt
    unfold labels at this
    unfold radix
    omega⟩
  have inj : Function.Injective z := fun i j e => Fin.ext
    (Nat.add_right_cancel (congrArg Fin.val e))
  have zero (i) : z i ≠ 0 := by
    intro h; have := congrArg Fin.val h; simp [z] at this
  let g := Equiv.swap (z (seedIndex l)) 0
  let f := Equiv.swap (z (endIndex l)) shifted
  refine ⟨fun i => f (g (z i)),f.injective.comp (g.injective.comp inj),?_,?_⟩
  · dsimp only
    rw [show g (z (seedIndex l)) = 0 from Equiv.swap_apply_left _ _]
    exact Equiv.swap_apply_of_ne_of_ne (Ne.symm (zero _)) (by decide : (0 : Digest) ≠ shifted)
  · have ne : z (endIndex l) ≠ z (seedIndex l) := by
      intro h
      have := congrArg Fin.val (inj h)
      simp [endIndex,seedIndex] at this
    dsimp only
    rw [show g (z (endIndex l)) = z (endIndex l) from
      Equiv.swap_apply_of_ne_of_ne ne (zero _)]
    exact Equiv.swap_apply_left _ _

variable (r : SourceRows)
def before (y : Words (width c l)) (i : Fin (width c l)) : PastWords :=
  fun j => if h : j < i.val then y ⟨j,lt_trans h i.isLt⟩ else 0

theorem first_key (y : Words (width c l))
    (yes : r.enabled (2*l+1) (before y (startRow c l))) :
    (run c l (dispatch r l c)).input (startRow c l) y =
      some (absorb (y (pos c l (2*l) (by omega))) 0 (record 0 [])) := by
  let x := before y (startRow c l)
  have read : atOffset (atOffset (atOffset x (c*256)) (3*l)) (2*l) 0 =
      y (pos c l (2*l) (by omega)) := by
    dsimp only [x,before,atOffset]
    rw [dite_eq_left (by dsimp [startRow,pos]; omega)]
    exact congrArg y (Fin.ext (by dsimp [pos]; omega))
  have eq : (startRow c l).val - (c*256+3*l) = 2*l+1 := Nat.add_sub_cancel_left _ _
  simp only [run,dispatch,ite_eq_right (show ¬(startRow c l).val < c*256+3*l by
    dsimp [startRow,pos]; omega),eq]
  change (if r.enabled (2*l+1) x then issue r l c x _ else none) = _
  rw [ite_eq_left yes,issue,ite_eq_right (by omega),ite_eq_left (by omega),
    Nat.add_sub_cancel_left]
  change some (absorb (atOffset (atOffset (atOffset x (c*256)) (3*l)) (2*l) 0)
    0 (record 0 [])) = _
  rw [read]

theorem opening_key (y : Words (width c l))
    (yes : r.enabled (4*l+13+222) (before y (openRow c l))) :
    (run c l (dispatch r l c)).input (openRow c l) y =
      some (opening r.openingDomain r.variant (y (pos c l (4*l+13+220) (by omega)))) := by
  let x := before y (openRow c l)
  have read : atOffset (atOffset (atOffset x (c*256)) (3*l)) (4*l+13) 220 =
      y (pos c l (4*l+13+220) (by omega)) := by
    dsimp only [x,before,atOffset]
    rw [dite_eq_left (by dsimp [openRow,pos]; omega)]
    exact congrArg y (Fin.ext (by dsimp [pos]; omega))
  have eq : (openRow c l).val - (c*256+3*l) = 4*l+13+222 := Nat.add_sub_cancel_left _ _
  simp only [run,dispatch,ite_eq_right (show ¬(openRow c l).val < c*256+3*l by
    dsimp [openRow,pos]; omega),eq]
  change (if r.enabled (4*l+13+222) x then issue r l c x _ else none) = _
  rw [ite_eq_left yes,issue,ite_eq_right (by omega),ite_eq_right (by omega),
    ite_eq_right (by omega),ite_eq_left (by omega),Nat.add_sub_cancel_left]
  change some (opening _ _ (atOffset (atOffset (atOffset x (c*256)) (3*l)) (4*l+13) 220)) = _
  rw [read]

/-- For a fixed block tape, only the two indicated requests have to be
enabled on the exhibited label assignment. No condition on payloads,
the witness, the observer or the other requests enters the implication. -/
theorem conflict {d : Description} {S H : Type} {q : ℕ}
    (hl : l ≤ 2^32) (dom : r.openingDomain = List.replicate 6 0) (tag : r.variant = 0)
    (b : Blocks d Rest) (view : Blocks d Rest → Replay.View S H (labels l) (width (cells d) l) q) :
    ∃ x : Words (labels l), Function.Injective x ∧
      let y := (Layouts.split d l).symm (b,x)
      r.enabled (2*l+1) (before y (startRow (cells d) l)) →
      r.enabled (4*l+13+222) (before y (openRow (cells d) l)) →
      ¬ Nonempty (Replay.Checks (run (cells d) l (dispatch r l (cells d))) (Layouts.split d l)
        view b) := by
  obtain ⟨x,inj,lo,hi⟩ := injective hl
  refine ⟨x,inj,?_⟩
  intro y a e chk
  obtain ⟨p⟩ := chk
  obtain ⟨left,right⟩ := positions (d := d) l y
  have eq : Layouts.split d l y = (b,x) := Equiv.apply_symm_apply _ _
  rw [eq] at left right
  have h₁ := first_key r y a
  have h₂ := opening_key r y e
  dsimp only at left right
  rw [← left,lo] at h₁
  rw [← right,hi,dom,tag,overlap] at h₂
  have bad := congrArg Fin.val (p.separate x inj _ _ _ h₁ h₂)
  dsimp [startRow,openRow,pos] at bad
  omega

#print axioms conflict
#print axioms overlap
#print axioms injective
#print axioms positions
#print axioms first_key
#print axioms opening_key
end Clock.Framing
end StarkGen.Zk.Prefix.Seeded
