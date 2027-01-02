import StarkGen.Bytecode.SeededPersistent

/-! Deferred decisions for a finite set of byte strings. A continuation
can use the entire resulting function, including unanswered entries. -/
noncomputable section
namespace StarkGen.Zk.Prefix.Seeded
open Bytecode V2.ZK V2.ZK.Hybrid
open V2.Sound (M F)
open V2.Sound.RO (Digest radix)
open scoped Classical V2.Sound.Concrete

namespace Shared
variable {V : Type} {m : ℕ}
abbrev Table (R : Finset Bytes) := ↥R → Digest

def background (R : Finset Bytes) (t : Table R) : Oracle :=
  fun k => if h : k ∈ R then t ⟨k,h⟩ else 0

theorem resample {I : Type} [Fintype I] [DecidableEq I] (i : I) (k : (I → Digest) → PMF V) :
    ((uniformOfFintype (I → Digest)).bind k) =
      (uniformOfFintype (I → Digest)).bind fun t =>
        (uniformOfFintype Digest).bind fun z => k (Function.update t i z) := by
  let swap : (I → Digest) × Digest → (I → Digest) × Digest :=
    fun y => (Function.update y.1 i y.2,y.1 i)
  have inv : Function.Involutive swap := by
    intro y
    simp [swap]
  let e : Equiv.Perm ((I → Digest) × Digest) := ⟨swap,swap,inv,inv⟩
  have eq := bind_uniform_equiv e (fun y => k y.1)
  rw [← uniform_prod_bind (fun y => k y.1),← uniform_prod_bind (fun y => k (e y).1)] at eq
  simp only [PMF.bind_const] at eq
  exact eq.symm

local instance : DecidableEq Bytes := fun a b => Classical.propDecidable (a = b)
variable (R : Finset Bytes)
def complete (cache : Cache) (t : Table R) := savedOracle cache (background R t)

theorem read (cache : Cache) (j : Bytes) (hj : j ∈ R) (k : Digest → Oracle → PMF V) :
    ((uniformOfFintype (Table R)).bind fun t => k (complete R cache t j) (complete R cache t)) =
      (uniformOfFintype Digest).bind fun z =>
        (uniformOfFintype (Table R)).bind fun t =>
          let u := (cache j).getD z
          k u (complete R (Function.update cache j (some u)) t) := by
  let i : ↥R := ⟨j,hj⟩
  rw [resample i, PMF.bind_comm (uniformOfFintype (Table R))]
  apply congrArg (PMF.bind _)
  funext z
  apply congrArg (PMF.bind _)
  funext t
  have first : complete R cache (Function.update t i z) j = (cache j).getD z := by
    simp [complete,savedOracle,background,hj,i]
  rw [first]
  apply congrArg
  funext u
  by_cases hu : u = j
  · subst u; rw [first]; simp [complete,savedOracle]
  simp only [complete,savedOracle,background,Function.update_of_ne hu]
  split
  · rw [Function.update_of_ne (show (⟨u,by assumption⟩ : ↥R) ≠ i from
        fun e => hu (congrArg Subtype.val e))]
  · rfl

variable (g : Lazy.Program Bytes radix m) (cache : Cache)

theorem untouched (v : Words m) (i : Fin m) (z : Digest) (t : ℕ) (ht : t ≤ i.val) :
    resume g (Function.update v i z) cache t = resume g v cache t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [resume,resume,ih (by omega)]
    split
    next h =>
      have ne : (⟨t,h⟩ : Fin m) ≠ i := by intro e; have := congrArg Fin.val e; dsimp at this; omega
      simp only [Lazy.step,Function.update_of_ne ne]
    · rfl

def covered := ∀ i w j, g.input i w = some j → j ∈ R

theorem defer (cover : covered R g) (n : ℕ) (hn : n ≤ m)
    (k : Words m → Words m → Oracle → PMF V)
    (future : ∀ v (i : Fin m), i.val < n → ∀ z, k (Function.update v i z) = k v) :
    (experiment fun v : Words m =>
      (uniformOfFintype (Table R)).bind fun t =>
        k v (runDirect g (complete R cache t) v n) (complete R cache t)) =
    (experiment fun v : Words m =>
      let y := resume g v cache n
      (uniformOfFintype (Table R)).bind fun t => k v y.1 (complete R y.2 t)) := by
  induction n generalizing k with
  | zero => rfl
  | succ n ih =>
    let i : Fin m := ⟨n,hn⟩
    let step := fun v y (f : Oracle) =>
      k v (Function.update y i ((g.input i y).elim (v i) f)) f
    have next : ∀ v (j : Fin m), j.val < n → ∀ z, step (Function.update v j z) = step v := by
      intro v j hj z
      have ne : i ≠ j := ne_of_gt (show j < i from hj)
      simp only [step,future v j (by omega) z,Function.update_of_ne ne]
    simp only [runDirect,dite_eq_left (show n < m from hn)]
    refine (ih (by omega) step next).trans ?_
    unfold experiment
    rw [resample i]
    conv => rhs; rw [resample i]
    apply congrArg (PMF.bind _)
    funext v
    simp only [resume,dite_eq_left (show n < m from hn),untouched g cache v i _ n le_rfl,
      step,future v i (Nat.lt_succ_self n),Function.update_self]
    let y := (resume g v cache n).1
    let c := (resume g v cache n).2
    change ((uniformOfFintype Digest).bind fun z =>
      (uniformOfFintype (Table R)).bind fun t =>
        k v (Function.update y i ((g.input i y).elim z (complete R c t))) (complete R c t)) =
      (uniformOfFintype Digest).bind fun z =>
        let p := Lazy.step g i (Function.update v i z) y c
        (uniformOfFintype (Table R)).bind fun t => k v p.1 (complete R p.2 t)
    cases e : g.input i y with
    | none => simp only [Lazy.step,e,Option.elim,Function.update_self]
    | some j =>
      simp only [Option.elim,PMF.bind_const,Lazy.step,e,Function.update_self]
      have u := read R c j (cover i y j e) (fun z => k v (Function.update y i z))
      dsimp only at u
      exact u

#print axioms defer
#print axioms resample
#print axioms read
end Shared
end StarkGen.Zk.Prefix.Seeded
