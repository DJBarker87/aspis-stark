import StarkGen.Bytecode.Lookup

namespace StarkGen.Zk.Prefix
open Bytecode
variable {d : Description}

def sourceCol (d : Description) (a : Site) (j : Fin 2) :=
  colOf (tags d a.pre).tag (a.reps.getD j.val default).h

def distinctHelpers (d : Description) :=
  ∀ a : Site, a.Unique d → sourceCol d a 0 ≠ sourceCol d a 1

theorem scope_distinct (sc : Scope d) : distinctHelpers d := by
  intro a hu
  have h : (logupRec d).all LogupRec.separate = true :=
    (Bool.and_eq_true _ _ |>.mp sc.2.1).2
  rw [a.record hu] at h
  change helperPair d (tags d a.pre).tag a.reps = true at h
  unfold helperPair at h
  split at h <;> try contradiction
  rename_i x o y p h₁ h₂
  have ne : x ≠ y := by
    simpa using (Bool.and_eq_true _ _ |>.mp h).2
  change colOf (tags d a.pre).tag (a.reps.getD 0 default).h ≠
    colOf (tags d a.pre).tag (a.reps.getD 1 default).h
  simp only [colOf,h₁,h₂]
  exact ne

#print axioms scope_distinct
end StarkGen.Zk.Prefix
