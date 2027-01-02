import StarkGen.Bytecode.SeededOracle

/-! Bound the cost of detaching the secret cache from every subsequent
read, including the transcript's own adaptive reads. No restriction on
the lengths, prefixes or multiplicities of these reads. -/
noncomputable section
namespace StarkGen.Zk.Prefix.Seeded
open Bytecode V2.ZK V2.ZK.Hybrid
open V2.Sound (M F)
open V2.Sound.RO (Digest radix)
open scoped Classical V2.Sound.Concrete

namespace Shared
variable {m n a q : ℕ} {S H B Z : Type}
  (h : Lazy.History Bytes radix a)
  (c : Lazy.Circuit Bytes S H B Z radix n m q) (s : Schedule m)

def request (g : Lazy.Program Bytes radix m) (v : Words m) (i : Fin m) :=
  g.input i (Lazy.run h g v i.val).1

theorem at_step (g : Lazy.Program Bytes radix m) (v : Words m) (i : Fin m) :
    request h g v i = g.input i (Lazy.run h g v m).1 := by
  have e (t : ℕ) (lo : i.val ≤ t) (hi : t ≤ m) :
      ∀ j, j < i → (Lazy.run h g v i.val).1 j = (Lazy.run h g v t).1 j := by
    induction t with
    | zero => rw [show i.val = 0 by omega]; intros; rfl
    | succ t ih =>
      rcases lt_or_eq_of_le lo with lt|eq
      · intro j hj
        have ne : j ≠ (⟨t,hi⟩ : Fin m) := by
          intro h; have := congrArg Fin.val h; dsimp at this; omega
        rw [Lazy.run,dite_eq_left (show t < m from hi),Lazy.step]
        split <;> simp only [Function.update_of_ne ne] <;> exact ih (by omega) (by omega) _ hj
      · rw [eq]; intros; rfl
  exact g.causal i _ _ (e m i.isLt.le le_rfl)

theorem absent (g : Lazy.Program Bytes radix m) (v : Words m) (k : Bytes)
    (miss : ∀ i, request h g v i ≠ some k) (t : ℕ) :
    (Lazy.run h g v t).2 k = Lazy.initial h k := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [Lazy.run]
    split
    · rw [Lazy.step]
      split
      · exact ih
      next j hj =>
        have ne : k ≠ j := by
          rintro rfl
          exact miss ⟨t,by assumption⟩ hj
        simpa only [Function.update,dite_eq_right ne] using ih
    · exact ih

theorem overlay_run (v : Words m) (cache : Cache) (old : extendsCache (Lazy.initial h) cache)
    (safe : ∀ i k, request h c.toProgram v i = some k → cache k = Lazy.initial h k)
    (t : ℕ) (ht : t ≤ m) :
    let z := Lazy.run h c.toProgram v t
    resume c.toProgram v cache t = (z.1,overlay z.2 cache) := by
  induction t with
  | zero =>
    change (_,cache) = (_,overlay (Lazy.initial h) cache)
    congr 1
    funext k
    unfold overlay
    cases e : Lazy.initial h k with
    | none => rfl
    | some y => exact old k y e
  | succ t ih =>
    dsimp only
    rw [resume,ih (by omega)]
    conv => rhs; simp only [Lazy.run]
    rw [dite_eq_left (show t < m from ht),dite_eq_left (show t < m from ht)]
    dsimp only
    rw [Lazy.step,Lazy.step]
    split
    · rfl
    next k hk =>
      let x := (Lazy.run h c.toProgram v t).2
      have same : overlay x cache k = x k := by
        unfold overlay
        cases e : x k
        · rw [safe ⟨t,ht⟩ k hk]
          cases e' : Lazy.initial h k with
          | none => rfl
          | some y =>
            have z : x k = some y := (run_answers h c.toProgram v t (by omega)).1 _ _ e'
            rw [e] at z; contradiction
        · rfl
      dsimp only
      rw [same]
      refine Prod.ext rfl ?_
      dsimp only [x]
      funext j
      by_cases e : j = k
      · subst j; simp [overlay,Function.update]
      · simp [overlay,Function.update,dite_eq_right e]

def suffix : Lazy.Secret.Tail Bytes (Words m) H radix (m+q) where
  result := (tail h c).result
  trace v f := Fin.append (fun i => (request h c.toProgram v i).getD []) ((tail h c).trace v f)
  localised v f g he := (tail h c).localised v f g fun j => by
    simpa only [Fin.append_right] using he (Fin.natAdd m j)

def cost (a q m : ℕ) : ℝ :=
  (((4+m)*(4+m) + 4*(1+(a+(m+q))) : ℕ) : ℝ) / radix

theorem detach : Close (joint h c s) (experiment (Lazy.execute h c)) (cost a q m) := by
  let b := batch s
  let t := suffix h c
  have card : Fintype.card (Lazy.Secret.Risk (Fin 4) (4+m) a (m+q)) =
      (4+m)*(4+m) + 4*(1+(a+(m+q)) ) := by simp [Lazy.Secret.Risk]
  unfold joint cost
  rw [← card,← emit_uniform (Lazy.execute h c)]
  apply sites _ _ _ (Lazy.Secret.hit h b t) _ (Lazy.Secret.small h b t)
  intro v ok
  have fresh : Lazy.Fresh h b.toProgram v := by
    constructor
    · exact b.separate v (fun i j eq => by_contra fun ne => ok (.inl (i,j)) ⟨ne,eq⟩)
    intro i j e
    obtain ⟨k,hk⟩ := b.covers v i _ e
    exact ok (.inr (k,.inr (.inl j))) hk
  have ans := (Lazy.replay h b.toProgram v fresh).1
  let y := Lazy.run h b.toProgram v (4+m)
  have safe (i : Fin m) (k : Bytes) (hi : request h c.toProgram (emit y.1) i = some k) :
      y.2 k = Lazy.initial h k := by
    apply absent
    intro j hj
    rw [at_step,ans] at hj
    obtain ⟨u,hu⟩ := b.covers v j _ hj
    apply ok (.inr (u,.inr (.inr (Fin.castAdd q i))))
    change v (b.pin u) = b.field u (Fin.append
      (fun i => (request h c.toProgram (emit v) i).getD []) ((tail h c).trace (emit v) h.base)
      (Fin.castAdd q i))
    change request h c.toProgram (emit (Lazy.run h b.toProgram v (4+m)).1) i = _ at hi
    rw [ans] at hi
    rw [Fin.append_left,hi]
    exact hu
  have eq := overlay_run h c (emit y.1) y.2
    (run_answers h b.toProgram v (4+m) le_rfl).1 safe m le_rfl
  have law (x z : Cache) : savedOracle (overlay x z) h.base =
      savedOracle x (savedOracle z h.base) := by
    funext j
    unfold savedOracle overlay
    cases x j <;> rfl
  dsimp only
  unfold y b at eq
  rw [eq]
  dsimp only
  rw [law]
  exact Lazy.Secret.agree h b t v ok

#print axioms overlay_run
#print axioms detach
end Shared
end StarkGen.Zk.Prefix.Seeded
