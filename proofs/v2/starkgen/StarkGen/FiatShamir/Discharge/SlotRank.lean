import StarkGen.FiatShamir.Discharge.MixFields

open V2.Sound V2.Sound.RO
open StarkGen.Bytecode
open scoped Classical V2.Sound.Concrete
noncomputable section
namespace StarkGen.FiatShamir.Discharge.Rust

variable {d : Description} {s t : Challenge d}

def baseRank (n r : ℕ) := if r ≤ 5 then r else n+(r-1)

def rank (s : Challenge d) := baseRank d.shape.n s.stage.ctorIdx + s.num

def blockSlot {n f : ℕ} (i : Test) (hm : i ≠ .masked := by decide)
    (hf : i ≠ .finalRounds := by decide) : Slot n f := .block i hm hf

theorem shape_limits (reg : Registered d) : 8 ≤ d.shape.n ∧ d.shape.n ≤ 20 := by
  have h := reg.1
  simp only [validOk,shapeOk,Bool.and_eq_true,decide_eq_true_eq] at h
  omega

theorem rank_block {i : Test} {hm hf} :
    rank (d := d) (.block i hm hf) = baseRank d.shape.n i.ctorIdx := rfl

theorem rank_sem (j : Fin (cfgOf d).n) : rank (d := d) (.sem j) = 5+j.val := rfl
theorem rank_fin (j : Fin (cfgOf d).f) : rank (d := d) (.fin j) = d.shape.n+13+j.val := rfl

theorem rank_lt (reg : Registered d) (h : s.stage.ctorIdx < t.stage.ctorIdx) : rank s < rank t := by
  have hn := (shape_limits reg).1
  have le : t.stage.ctorIdx ≤ 14 := by cases t.stage <;> decide
  have bound : baseRank d.shape.n t.stage.ctorIdx ≤ rank t := Nat.le_add_right _ _
  apply lt_of_lt_of_le _ bound
  cases s with
  | block i hm hf =>
    rw [rank_block]
    change i.ctorIdx < _ at h
    unfold baseRank
    split_ifs <;> omega
  | sem j =>
    rw [rank_sem]
    change 5 < _ at h
    have hj : j.val < d.shape.n := j.isLt
    unfold baseRank
    split <;> omega
  | fin j => change 14 < _ at h; omega

theorem slot_eq (h : s.stage = t.stage) (k : s.num = t.num) : s = t := by
  cases s <;> cases t <;> simp only [Slot.stage,Slot.num] at h k <;>
    first | contradiction | subst_vars; contradiction | subst_vars; rfl | congr 1; exact Fin.ext k

theorem rank_inj (reg : Registered d) (h : rank s = rank t) : s = t := by
  have eq : s.stage.ctorIdx = t.stage.ctorIdx :=
    le_antisymm (le_of_not_gt fun lt => (rank_lt reg lt).ne h.symm)
      (le_of_not_gt fun lt => (rank_lt reg lt).ne h)
  have key : s.stage = t.stage := by
    generalize s.stage = i, t.stage = j at *
    cases i <;> cases j <;> first | rfl | contradiction
  apply slot_eq key
  unfold rank at h
  rw [eq] at h
  exact Nat.add_left_cancel h

theorem rank_limit (s : Challenge d) : rank s < d.shape.n+13+(d.shape.n-4) := by
  cases s with
  | block i hm hf =>
    rw [rank_block]
    have lt : i.ctorIdx < 14 := by cases i <;> first | contradiction | decide
    unfold baseRank
    split <;> omega
  | sem j =>
    rw [rank_sem]
    have hj : j.val < d.shape.n := j.isLt
    omega
  | fin j =>
    rw [rank_fin]
    exact Nat.add_lt_add_left j.isLt _

#print axioms rank_lt
#print axioms slot_eq
#print axioms rank_inj
#print axioms rank_limit
end StarkGen.FiatShamir.Discharge.Rust
