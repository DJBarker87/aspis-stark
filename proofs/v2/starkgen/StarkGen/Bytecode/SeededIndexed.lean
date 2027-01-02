import StarkGen.Bytecode.SeededRandom

/-! A private input is reused at a no-request slot. Every other slot
can exchange its spare word with a table entry on a cache miss. -/
noncomputable section
namespace StarkGen.Zk.Prefix.Seeded
open Bytecode V2.ZK V2.ZK.Hybrid
open V2.Sound (M F)
open V2.Sound.RO (Digest radix)
open scoped Classical V2.Sound.Concrete

namespace Shared
variable {V : Type} {m u : ℕ}
  (R : Finset Bytes) (g : Lazy.Program Bytes radix m)
  (cache : Words u → Cache) (v : Words u → Words m) (idx : Fin m → Fin u)

local instance : DecidableEq Bytes := fun a b => Classical.propDecidable (a = b)

theorem indexed (cover : covered R g)
    (spare : ∀ i y j, g.input i y = some j → ∀ w z,
      cache (Function.update w (idx i) z) = cache w ∧
      v (Function.update w (idx i) z) = Function.update (v w) i z)
    (n : ℕ) (hn : n ≤ m)
    (k : Words u → Words m → Oracle → PMF V)
    (future : ∀ i y j, g.input i y = some j → i.val < n → ∀ w z,
      k (Function.update w (idx i) z) = k w) :
    (experiment fun w : Words u =>
      (uniformOfFintype (Table R)).bind fun t =>
        k w (runDirect g (complete R (cache w) t) (v w) n) (complete R (cache w) t)) =
    (experiment fun w : Words u =>
      let y := resume g (v w) (cache w) n
      (uniformOfFintype (Table R)).bind fun t => k w y.1 (complete R y.2 t)) := by
  induction n generalizing k with
  | zero => rfl
  | succ n ih =>
    let i : Fin m := ⟨n,hn⟩
    let step := fun w y (f : Oracle) =>
      k w (Function.update y i ((g.input i y).elim (v w i) f)) f
    have next : ∀ j y b, g.input j y = some b → j.val < n → ∀ w z,
        step (Function.update w (idx j) z) = step w := by
      intro j y b e hj w z
      have ne : i ≠ j := ne_of_gt (show j < i from hj)
      simp only [step,future j y b e (by omega) w z,(spare j y b e w z).2,Function.update_of_ne ne]
    simp only [runDirect,dite_eq_left (show n < m from hn)]
    refine (ih (by omega) step next).trans ?_
    let A (w : Words u) := resume g (v w) (cache w) n
    let act (w : Words u) :=
      (uniformOfFintype (Table R)).bind fun t =>
        step w (A w).1 (complete R (A w).2 t)
    let sim (w : Words u) :=
      let p := Lazy.step g i (v w) (A w).1 (A w).2
      (uniformOfFintype (Table R)).bind fun t => k w p.1 (complete R p.2 t)
    let diff (f : Words u → PMF V) (w : Words u) :=
      if (g.input i (A w).1).isSome then
        (uniformOfFintype Digest).bind fun z => f (Function.update w (idx i) z)
      else f w
    have stable (w : Words u) (z : Digest) (j : Bytes) (e : g.input i (A w).1 = some j) :
        A (Function.update w (idx i) z) = A w := by
      obtain ⟨a,b⟩ := spare i _ _ e w z
      unfold A
      rw [a,b,untouched g _ _ i _ n le_rfl]
    have same (f : Words u → PMF V) : experiment f = experiment (diff f) := by
      unfold experiment
      rw [resample (idx i)]
      conv => rhs; rw [resample (idx i)]
      apply congrArg (PMF.bind _)
      funext w
      by_cases h : ∃ j, g.input i (A w).1 = some j
      · obtain ⟨j,e⟩ := h
        simp only [diff,fun z => stable w z j e,e,Option.isSome_some,ite_true,
          Function.update_idem,PMF.bind_const]
      · apply congrArg (PMF.bind _)
        funext z
        unfold diff
        split
        next he =>
          obtain ⟨j,e⟩ := Option.isSome_iff_exists.mp he
          have hs := stable _ (w (idx i)) _ e
          simp only [Function.update_idem,Function.update_eq_self] at hs
          exact (h ⟨j,by rw [hs]; exact e⟩).elim
        · rfl
    simp only [resume,dite_eq_left (show n < m from hn)]
    change experiment act = experiment sim
    rw [same act,same sim]
    apply congrArg (PMF.bind _)
    funext w
    cases e : g.input i (A w).1 with
    | none => simp only [diff,e,Option.isSome_none,Bool.false_eq_true,ite_false,
        act,sim,step,Lazy.step,Option.elim]
    | some j =>
      have he (z) := (spare i _ _ e w z).2
      simp only [diff,e,Option.isSome_some,ite_true,act,sim,step,Lazy.step,
        fun z => stable w z j e,he,future i _ j e (Nat.lt_succ_self n) w,
        Function.update_self,Option.elim,PMF.bind_const]
      exact read R (A w).2 j (cover i _ j e) (fun z => k w (Function.update (A w).1 i z))

#print axioms indexed
end Shared
end StarkGen.Zk.Prefix.Seeded
