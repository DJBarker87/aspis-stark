import StarkGen.Bytecode.Registered

/-! A certificate replaces the ten queried entries of each newly written
degree vector, and clean tags, by checked literals. All other entries
retain their original meanings. The equations compose by list append. -/
namespace StarkGen.Bytecode.Cert

structure State where
  w : Walk
  p : ScopeWalk
  t : ScopeWalk'

def start : State := ⟨Walk.init, ScopeWalk.init, ScopeWalk'.init⟩

def next (d : Description) (s : State) (i : Instr) : State :=
  ⟨walkStep d s.w i, scopeStep d s.p i, scope'Step d s.t i⟩

def Covers (d : Description) (s : State) (xs : List Instr) (u : State) : Prop :=
  xs.foldl (next d) s = u

theorem join {d s a t b u} (h : Covers d s a t) (k : Covers d t b u) :
    Covers d s (a ++ b) u := by
  unfold Covers at *
  rw [List.foldl_append,h,k]

theorem result {d u} (h : Covers d start d.code u) :
    walk d = u.w ∧ scopeWalk d = u.p ∧ scope'Walk d = u.t := by
  have aux (xs : List Instr) (s : State) :
      xs.foldl (next d) s = ⟨xs.foldl (walkStep d) s.w, xs.foldl (scopeStep d) s.p,
        xs.foldl (scope'Step d) s.t⟩ := by
    induction xs generalizing s with
    | nil => rfl
    | cons i xs ih => exact ih (next d s i)
  unfold Covers at h
  rw [aux] at h
  subst u
  exact ⟨rfl,rfl,rfl⟩

structure Hint where
  first : ℕ
  degrees : List (List ℕ)
  clean : Bool

def Hint.rows (a : Hint) := blockList a.first a.degrees.length
def Hint.atReg (a : Hint) (r j : ℕ) := (a.degrees.getD (r-a.first) []).getD j 0

def matchesHint (n : State) (a : Hint) : Bool :=
  n.w.ok && a.rows.all fun r =>
    (!a.clean || n.t.tag r == .clean) &&
    (List.range 10).all fun j => n.w.deg r j == a.atReg r j

def save (n : State) (a : Hint) : State :=
  let deg := fun r j => if r ∈ a.rows ∧ j < 10 then a.atReg r j else n.w.deg r j
  let tag := fun r => if r ∈ a.rows ∧ a.clean then Tag.clean else n.t.tag r
  ⟨{ n.w with deg, ok := true }, n.p, { n.t with tag }⟩

theorem save_eq {n a} (h : matchesHint n a = true) : save n a = n := by
  simp only [matchesHint, Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at h
  obtain ⟨ok,rows⟩ := h
  have deg : (fun r j => if r ∈ a.rows ∧ j < 10 then a.atReg r j else n.w.deg r j) =
      n.w.deg := by
    funext r j
    split
    · next h =>
      exact ((rows r h.1).2 j (List.mem_range.mpr h.2)).symm
    · rfl
  have tag : (fun r => if r ∈ a.rows ∧ a.clean then Tag.clean else n.t.tag r) = n.t.tag := by
    funext r
    split
    · next h =>
      have he := (rows r h.1).1
      symm; simpa only [h.2,Bool.not_true,Bool.false_or,beq_iff_eq] using he
    · rfl
  unfold save
  dsimp only
  rw [deg,tag,← ok]

theorem certify (d : Description) (s : State) (i : Instr) (a : Hint)
    (h : matchesHint (next d s i) a = true) :
    Covers d s [i] (save (next d s i) a) := (save_eq h).symm

#print axioms certify
#print axioms result
end StarkGen.Bytecode.Cert
