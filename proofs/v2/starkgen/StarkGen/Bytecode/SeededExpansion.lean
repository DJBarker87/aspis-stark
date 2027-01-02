import StarkGen.Bytecode.SeededBatch

/-! The secret batch supplies the cell words, salt words and private
coins of a second program. Its public session reads the retained cache
first and then the shared oracle. -/
noncomputable section
namespace StarkGen.Zk.Prefix.Seeded
open Bytecode V2.ZK V2.ZK.Hybrid
open V2.Sound (M F)
open V2.Sound.RO (Digest radix reduce)
open scoped Classical V2.Sound.Concrete

variable {m n a q : ℕ} {S H B Z Ω : Type} {d : Description}

def partition : Words (4+m) ≃ Words 4 × Words m :=
  Equiv.ofBijective (fun w => (fun j => w (seedPin j), emit w)) (by
    apply (Fintype.bijective_iff_injective_and_card _).mpr
    constructor
    · intro w v e
      funext i
      by_cases h : i.val < 4
      · exact congrFun (congrArg Prod.fst e) ⟨i.val,h⟩
      · let j : Fin m := ⟨i.val-4,by omega⟩
        have eq : Fin.natAdd 4 j = i := by ext; simp [j]; omega
        rw [← eq]
        exact congrFun (congrArg Prod.snd e) j
    · simp [Words,Labels,pow_add])

theorem emit_uniform (k : Words m → PMF H) :
    experiment (fun w => k (emit w)) = experiment k := by
  refine (bind_uniform_equiv partition (fun x => k x.2)).trans ?_
  rw [← uniform_prod_bind (fun x : Words 4 × Words m => k x.2)]
  simp [experiment]

variable (h : Lazy.History Bytes radix a)
    (c : Lazy.Circuit Bytes S H B Z radix n m q)

def session (w : Words m) := c.publicView (c.observe (c.split w).1)
def savedOracle (cache : Lazy.Cache Bytes radix) (f : Bytes → Digest) :=
  fun k => (cache k).getD (f k)

def tail : Lazy.Secret.Tail Bytes (Words m) H radix q where
  result v f :=
    let z := Lazy.run h c.toProgram v m
    let r := session c z.1
    r.finish (Lazy.walk r (savedOracle z.2 f) (c.start z.1) q)
  trace v f j :=
    let z := Lazy.run h c.toProgram v m
    let r := session c z.1
    r.ask (Lazy.walk r (savedOracle z.2 f) (c.start z.1) j.val)
  localised v f g he := by
    let z := Lazy.run h c.toProgram v m
    let r := session c z.1
    have same (i : ℕ) (hi : i ≤ q) :
        Lazy.walk r (savedOracle z.2 g) (c.start z.1) i =
        Lazy.walk r (savedOracle z.2 f) (c.start z.1) i := by
      induction i with
      | zero => rfl
      | succ i ih =>
        rw [Lazy.walk,Lazy.walk,ih (by omega)]
        have e : g (r.ask (Lazy.walk r (savedOracle z.2 f) (c.start z.1) i)) =
            f (r.ask (Lazy.walk r (savedOracle z.2 f) (c.start z.1) i)) := he ⟨i,hi⟩
        exact congrArg _ (congrArg (Option.getD _) e)
    exact congrArg r.finish (same q le_rfl)

variable (s : Schedule m) (finish : List (Option F) → PMF H) (pole : Ω → PMF H)
def model : Source.Run d H Ω Bytes S (Words m) (Fin 4) B Z n m a q (4+m) q :=
  ⟨h,batch s,tail h c,c,finish,pole⟩

/-- The two-stage cached execution. Entries of the seed cache are
visible on suffix reads, even when the attempt aborts. Internal hashes
of the second program use the original history. -/
def staged :=
  experiment fun v =>
    let y := Lazy.run h (batch s).toProgram v (4+m)
    let z := Lazy.run h c.toProgram (emit y.1) m
    let r := session c z.1
    let shared := savedOracle z.2 (savedOracle y.2 h.base)
    r.finish (Lazy.walk r shared (c.start z.1) q)

theorem execution : Source.execution (model (d := d) h c s finish pole) (staged h c s) := rfl

theorem expansion : Source.expansion (model (d := d) h c s finish pole) :=
  emit_uniform (Lazy.execute h c)

#print axioms execution
#print axioms expansion
end StarkGen.Zk.Prefix.Seeded
