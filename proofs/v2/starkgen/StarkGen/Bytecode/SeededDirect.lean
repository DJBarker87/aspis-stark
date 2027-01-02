import StarkGen.Bytecode.SeededOracle

/-! Execute a causal transcript against a single total oracle, without
cache operations in the transcript or the observer. The oracle is coupled
to the original lazy experiment, including entries from the prior. -/
noncomputable section
namespace StarkGen.Zk.Prefix.Seeded
open Bytecode V2.ZK V2.ZK.Hybrid
open V2.Sound.RO (Digest radix)
open scoped Classical V2.Sound.Concrete

variable {a m n q : ℕ} {H S B Z : Type}
    (h : Lazy.History Bytes radix a)
    (c : Lazy.Circuit Bytes S H B Z radix n m q)
    (s : Schedule m) (w : Words (4+m))

def transcript := Lazy.run h c.toProgram (emit (expanded h s w).1) m
def finalOracle := savedOracle (transcript h c s w).2 (oracle h s w)

theorem preserves (k : Bytes) (hk : ¬internal k) (hc : formatted c) :
    finalOracle h c s w k = oracle h s w k := by
  have e (t : ℕ) :
      (Lazy.run h c.toProgram (emit (expanded h s w).1) t).2 k = Lazy.initial h k := by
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
            obtain ⟨call,rfl⟩ := hc _ _ _ hj
            exact hk (internal_key call)
          simpa only [Function.update,dite_eq_right ne] using ih
      · exact ih
  unfold finalOracle savedOracle transcript
  rw [e,Lazy.initial]
  split
  next ex =>
    obtain ⟨j,rfl⟩ := ex
    exact (retained_prior h s w j).symm
  · rfl

theorem prior_final (j : Fin a) :
    finalOracle h c s w (h.prior j) = h.base (h.prior j) := by
  have old : Lazy.initial h (h.prior j) = some (h.base (h.prior j)) :=
    ite_eq_left ⟨j,rfl⟩
  have keep := (run_answers h c.toProgram (emit (expanded h s w).1) m le_rfl).1 _ _ old
  simp only [finalOracle,savedOracle,transcript,keep,Option.getD_some]

def supply (f : Oracle) (j : Fin m) :=
  (s.slot j).elim (emit w j) (direct f (w (seedPin 0)))

theorem supplied (hc : formatted c) :
    supply s w (finalOracle h c s w) = emit (expanded h s w).1 := by
  funext j
  unfold supply
  cases hj : s.slot j with
  | none =>
    have e := reads h (batch s).toProgram w h.base (Fin.natAdd 4 j)
    have eq : (⟨4+j.val-4, by omega⟩ : Fin m) = j := Fin.ext (by dsimp; omega)
    have no (v : Words (4+m)) : packet s (Fin.natAdd 4 j) v = none := by
      simp only [packet,Fin.val_natAdd,dite_eq_right (show ¬4+j.val < 4 by omega),eq,hj,Option.map_none]
    change _ = (Option.map encode (packet s _ _)).elim _ _ at e
    rw [no] at e
    exact e.symm
  | some r =>
    rw [emitted h s w j r hj]
    have eq (p : Packet) := preserves h c s w _ (disjoint p) hc
    rcases r with ⟨x,i⟩|⟨b,u⟩
    · exact eq (.cell _ x i)
    · simp only [Option.elim,direct]
      unfold saltAt
      have br := eq (.branch (w (seedPin 0)) b)
      simp only [encode] at br
      rw [br]
      exact eq (.salt _ u)

/-- Evaluate slots in order, consulting f directly. -/
def runDirect (g : Lazy.Program Bytes radix m) (f : Oracle) (v : Words m) : ℕ → Words m
  | 0 => fun _ => 0
  | t+1 =>
    let y := runDirect g f v t
    if ht : t < m then
      let i : Fin m := ⟨t,ht⟩
      Function.update y i ((g.input i y).elim (v i) f)
    else y

theorem direct_answers (g : Lazy.Program Bytes radix m) (v : Words m) (f : Oracle) :
    let z := Lazy.run h g v m
    runDirect g (savedOracle z.2 f) v m = z.1 := by
  let z := Lazy.run h g v m
  let y := runDirect g (savedOracle z.2 f) v
  have same (t : ℕ) (ht : t ≤ m) : ∀ i : Fin m, i.val < t → y t i = z.1 i := by
    induction t with
    | zero => intros; omega
    | succ t ih =>
      intro i hi
      let j : Fin m := ⟨t,ht⟩
      have prev := ih (by omega)
      have eq := g.causal j (y t) z.1 (fun u lt => prev u lt)
      unfold y
      rw [runDirect,dite_eq_left (show t < m from ht)]
      rcases lt_or_eq_of_le (show i ≤ j from Nat.le_of_lt_succ hi) with lt|e
      · rw [Function.update_of_ne (ne_of_lt lt)]
        exact prev i lt
      · subst i
        rw [Function.update_self]
        change (g.input j (y t)).elim (v j) (savedOracle z.2 f) = _
        rw [eq]
        exact (reads h g v f j).symm
  exact funext fun i => same m le_rfl i i.isLt

def response (f : Oracle) :=
  let y := runDirect c.toProgram f (supply s w f) m
  let r := session c y
  r.finish (Lazy.walk r f (c.start y) q)

theorem direct_execution (hc : formatted c) :
    joint h c s = experiment (fun x => response c s x (finalOracle h c s x)) := by
  rw [shared h c s hc]
  unfold staged
  congr 1
  funext v
  unfold response
  rw [supplied h c s v hc]
  have eq := direct_answers h c.toProgram (emit (expanded h s v).1) (oracle h s v)
  change runDirect c.toProgram (finalOracle h c s v) _ m = _ at eq
  rw [eq]
  rfl

#print axioms prior_final
#print axioms supplied
#print axioms direct_execution
end StarkGen.Zk.Prefix.Seeded
