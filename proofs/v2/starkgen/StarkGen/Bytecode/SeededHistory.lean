import StarkGen.Bytecode.SeededTable

/-! Carry the cache through the observer's reads and into the next
attempt. A finite table includes all possible byte addresses. -/
noncomputable section
namespace StarkGen.Zk.Prefix.Seeded
open Bytecode V2.ZK V2.ZK.Hybrid
open V2.Sound (M F)
open V2.Sound.RO (Digest radix)
open scoped Classical V2.Sound.Concrete

namespace Shared
variable {a m n q : ℕ} {S H V : Type}
local instance : DecidableEq Bytes := fun a b => Classical.propDecidable (a = b)

def finite (c : Cache) := Set.Finite {j | c j ≠ none}

theorem finite_update (c : Cache) (hc : finite c) (j : Bytes) (y : Digest) :
    finite (Function.update c j (some y)) := by
  apply (hc.insert j).subset
  intro k hk
  by_cases e : k = j
  · exact Or.inl e
  · exact Or.inr (by simpa only [Set.mem_ofPred_eq,Function.update_of_ne e] using hk)

theorem finite_resume (g : Lazy.Program Bytes radix m) (w : Words m) (c : Cache)
    (hc : finite c) (t : ℕ) : finite (resume g w c t).2 := by
  induction t with
  | zero => exact hc
  | succ t ih =>
    rw [resume]
    split
    · rw [Lazy.step]
      split
      · exact ih
      · exact finite_update _ ih _ _
    · exact ih

theorem finite_initial (h : Lazy.History Bytes radix a) : finite (Lazy.initial h) := by
  apply (Set.finite_range h.prior).subset
  intro k hk
  by_contra e
  exact hk (ite_eq_right e)

abbrev Past := (a : ℕ) × Lazy.History Bytes radix a

def store (p : Past) := Lazy.initial p.2

def save (c : Cache) : Past :=
  if h : finite c then
    let A := {j // c j ≠ none}
    letI : Fintype A := Set.Finite.fintype h
    ⟨Fintype.card A,fun j => (c j).getD 0,fun i => ((Fintype.equivFin A).symm i).val⟩
  else ⟨0,fun _ => 0,Fin.elim0⟩

theorem restore (c : Cache) (hc : finite c) : store (save c) = c := by
  let _ : Fintype {j // c j ≠ none} := Set.Finite.fintype hc
  funext k
  unfold save
  rw [dite_eq_left hc]
  simp only [store,Lazy.initial]
  split
  next ex =>
    obtain ⟨i,hi⟩ := ex
    subst k
    have ne := ((Fintype.equivFin {j // c j ≠ none}).symm i).property
    generalize c _ = y at ne ⊢
    cases y <;> simp_all
  next no =>
    by_contra ne
    let u : {j // c j ≠ none} := ⟨k,Ne.symm ne⟩
    apply no
    exact ⟨Fintype.equivFin _ u,by simp [u]⟩

variable (R : Finset Bytes) (r : Seen S H n q)

def walkLog (s : S) (c : Cache) : ℕ → Words q → S × Cache
  | 0,_ => (s,c)
  | j+1,v =>
    let y := walkLog s c j v
    if h : j < q then
      let k := r.ask y.1
      let z := (y.2 k).getD (v ⟨j,h⟩)
      (r.update y.1 z,Function.update y.2 k (some z))
    else y

theorem finite_walk (s : S) (c : Cache) (hc : finite c) (v : Words q) (j : ℕ) :
    finite (walkLog r s c j v).2 := by
  induction j with
  | zero => exact hc
  | succ j ih =>
    rw [walkLog]
    split
    · exact finite_update _ ih _ _
    · exact ih

theorem walk_eq (s : S) (c : Cache) (cover : ∀ y, r.ask y ∈ R)
    (k : S → Oracle → PMF V) (j : ℕ) (hj : j ≤ q) :
    ((uniformOfFintype (Table R)).bind fun t =>
      k (Lazy.walk r (complete R c t) s j) (complete R c t)) =
    (experiment fun v =>
      let z := walkLog r s c j v
      (uniformOfFintype (Table R)).bind fun t => k z.1 (complete R z.2 t)) := by
  induction j generalizing k with
  | zero => simp [Lazy.walk,walkLog,experiment]
  | succ j ih =>
    let i : Fin q := ⟨j,hj⟩
    let next := fun x (f : Oracle) => k (r.update x (f (r.ask x))) f
    simp only [Lazy.walk]
    refine (ih next (by omega)).trans ?_
    unfold experiment
    conv => rhs; rw [resample i]
    apply congrArg (PMF.bind _)
    funext v
    have unchanged (z : Digest) (u : ℕ) (hu : u ≤ j) :
        walkLog r s c u (Function.update v i z) = walkLog r s c u v := by
      induction u with
      | zero => rfl
      | succ u ind =>
        have ne : (⟨u,by omega⟩ : Fin q) ≠ i := ne_of_lt (show u < j by omega)
        rw [walkLog,walkLog,ind (by omega)]
        simp only [dite_eq_left (show u < q by omega),Function.update_of_ne ne]
    simp only [walkLog,dite_eq_left (show j < q from hj),fun z => unchanged z j le_rfl,
      i,Function.update_self,next]
    let x := walkLog r s c j v
    exact read R x.2 _ (cover x.1) (fun z => k (r.update x.1 z))

#print axioms restore
#print axioms walk_eq
end Shared
end StarkGen.Zk.Prefix.Seeded
