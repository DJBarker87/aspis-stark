import StarkGen.Bytecode.SeededExpansion

/-! Both phases start from one shared cache. The observer may ask about
any input, including a private seed or counter request. -/
noncomputable section
namespace StarkGen.Zk.Prefix.Seeded
open Bytecode V2.ZK V2.ZK.Hybrid
open V2.Sound (M F)
open V2.Sound.RO (Digest radix reduce)
open scoped Classical V2.Sound.Concrete

variable {m n a q : ℕ} {S H B Z : Type}

def internal (k : Bytes) := k.length ≠ 36 ∧ k.length ≠ 58 ∧ k.length ≠ 62

theorem disjoint (p : Packet) : ¬internal (encode p) := by
  have lp : prefixTag.length = 20 := rfl
  have ls : saltTag.length = 29 := rfl
  cases p <;> simp [internal,encode,word,idx,lp,ls]

abbrev Cache := Lazy.Cache Bytes radix

def resume (g : Lazy.Program Bytes radix m) (v : Words m) (cache : Cache) :
    ℕ → Words m × Cache
  | 0 => (fun _ => 0, cache)
  | t+1 =>
    let z := resume g v cache t
    if ht : t < m then Lazy.step g ⟨t,ht⟩ v z.1 z.2 else z

def overlay (x y : Cache) : Cache := fun k => (x k).or (y k)

variable (h : Lazy.History Bytes radix a)
    (c : Lazy.Circuit Bytes S H B Z radix n m q) (s : Schedule m)

/-- At an old address a hit returns the old answer, even in the absence
of freshness. At all other internal addresses there is no secret entry. -/
theorem cache_spec (v : Words (4+m)) (t : ℕ) (k : Bytes)
    (hk : internal k ∨ Lazy.initial h k ≠ none) :
    (Lazy.run h (batch s).toProgram v t).2 k = Lazy.initial h k := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [Lazy.run]
    split
    · rw [Lazy.step]
      split
      · exact ih
      next j hj =>
        by_cases e : k = j
        · subst j
          simp only [Function.update_self,ih]
          cases hk with
          | inl hk =>
            obtain ⟨p,_,rfl⟩ := Option.map_eq_some_iff.mp hj
            exact (disjoint p hk).elim
          | inr hk =>
            cases he : Lazy.initial h k
            · contradiction
            · rfl
        · simpa only [Function.update,dite_eq_right e] using ih
    · exact ih

def widths := ∀ i w k, c.input i w = some k → internal k

theorem resumed (sizes : widths c) (v : Words (4+m)) (w : Words m) (t : ℕ) :
    let cache := (Lazy.run h (batch s).toProgram v (4+m)).2
    let z := Lazy.run h c.toProgram w t
    resume c.toProgram w cache t = (z.1,overlay z.2 cache) := by
  let cache := (Lazy.run h (batch s).toProgram v (4+m)).2
  have old (k) (hk : internal k) (t : ℕ) :
      (Lazy.run h c.toProgram w t).2 k = none → cache k = none := by
    rw [show cache k = _ from cache_spec h s v _ k (.inl hk)]
    induction t with
    | zero => exact id
    | succ t ih =>
      rw [Lazy.run]
      split
      · rw [Lazy.step]
        split
        · exact ih
        next j _ =>
          by_cases e : k = j
          · subst j; simp
          · simpa only [Function.update,dite_eq_right e] using ih
      · exact ih
  induction t with
  | zero =>
    change (_,cache) = (_,overlay (Lazy.initial h) cache)
    congr 1
    funext k
    by_cases hk : Lazy.initial h k = none
    · simp [overlay,hk]
    · have he : cache k = _ := cache_spec h s v _ k (.inr hk)
      unfold overlay
      rw [he]
      cases Lazy.initial h k <;> rfl
  | succ t ih =>
    dsimp only at ih ⊢
    rw [resume,ih]
    conv => rhs; simp only [Lazy.run]
    split
    · dsimp only
      rw [Lazy.step,Lazy.step]
      split
      · rfl
      next k hk =>
        let x := (Lazy.run h c.toProgram w t).2
        have same : overlay x cache k = x k := by
          unfold overlay
          cases e : x k
          · rw [old k (sizes _ _ _ hk) t e]; rfl
          · rfl
        dsimp only
        rw [same]
        refine Prod.ext ?_ ?_
        · rfl
        dsimp only [x]
        funext j
        by_cases e : j = k
        · subst j; simp [overlay,Function.update]
        · simp [overlay,Function.update,dite_eq_right e]
    · rfl

def joint :=
  experiment fun v =>
    let y := Lazy.run h (batch s).toProgram v (4+m)
    let z := resume c.toProgram (emit y.1) y.2 m
    let r := session c z.1
    r.finish (Lazy.walk r (savedOracle z.2 h.base) (c.start z.1) q)

theorem joint_eq (sizes : widths c) : joint h c s = staged h c s := by
  have law (x y : Cache) : savedOracle (overlay x y) h.base =
      savedOracle x (savedOracle y h.base) := by
    funext j
    unfold savedOracle overlay
    cases x j <;> rfl
  unfold joint staged
  congr 1
  funext v
  dsimp only
  rw [resumed h c s sizes]
  dsimp only
  rw [law]

#print axioms joint_eq
end StarkGen.Zk.Prefix.Seeded
