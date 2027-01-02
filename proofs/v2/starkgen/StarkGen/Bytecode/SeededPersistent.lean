import StarkGen.Bytecode.SeededDirect

/-! A single cache through seed generation, transcript, verifier and
observer. Freshness and disjoint address spaces play no role here. -/
noncomputable section
namespace StarkGen.Zk.Prefix.Seeded
open Bytecode V2.ZK V2.ZK.Hybrid
open V2.Sound (M F)
open V2.Sound.RO (Digest radix)
open scoped Classical V2.Sound.Concrete

namespace Shared
variable {a m n q : ℕ} {H S B Z : Type}
    (cache : Cache) (g : Lazy.Program Bytes radix m) (v : Words m)

theorem resume_answers (t : ℕ) (ht : t ≤ m) :
    let z := resume g v cache t
    extendsCache cache z.2 ∧
    ∀ i : Fin m, i.val < t → answered g v i z.1 z.2 := by
  induction t with
  | zero => exact ⟨fun _ _ e => e,fun _ hi => by omega⟩
  | succ t ih =>
    obtain ⟨old,ans⟩ := ih (by omega)
    let j : Fin m := ⟨t,ht⟩
    let y := (resume g v cache t).1
    let c := (resume g v cache t).2
    let z := Lazy.step g j v y c
    have keep := step_keeps g v j y c
    have same (i : Fin m) (lt : i < j) : z.1 i = y i := by
      unfold z Lazy.step
      split <;> exact Function.update_of_ne (ne_of_lt lt) _ _
    rw [resume,dite_eq_left (show t < m from ht)]
    refine ⟨fun k w e => keep k w (old k w e),?_⟩
    intro i hi
    change answered g v i z.1 z.2
    unfold answered
    have le : i ≤ j := Nat.le_of_lt_succ hi
    rw [g.causal i z.1 y (fun k hk => same k (lt_of_lt_of_le hk le))]
    rcases lt_or_eq_of_le le with lt|rfl
    · have e := ans i lt
      change answered g v i y c at e
      unfold answered at e
      rw [same i lt]
      cases hi' : g.input i y <;> rw [hi'] at e
      · exact e
      · exact keep _ _ e
    · unfold z Lazy.step
      cases g.input j y <;> simp

/-- The transcript may use the same address again after an abort. -/
theorem resume_reads (f : Oracle) (i : Fin m) :
    let z := resume g v cache m
    z.1 i = (g.input i z.1).elim (v i) (savedOracle z.2 f) := by
  have e := (resume_answers cache g v m le_rfl).2 i i.isLt
  unfold answered at e
  dsimp only
  cases hi : g.input i (resume g v cache m).1 <;> rw [hi] at e
  · exact e
  · simp only [Option.elim,savedOracle,e,Option.getD_some]


theorem resume_direct (f : Oracle) :
    let z := resume g v cache m
    runDirect g (savedOracle z.2 f) v m = z.1 := by
  let z := resume g v cache m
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
        exact (resume_reads cache g v f j).symm
  exact funext fun i => same m le_rfl i i.isLt


variable (h : Lazy.History Bytes radix a)
    (c : Lazy.Circuit Bytes S H B Z radix n m q)
    (s : Schedule m) (w : Words (4+m))

def logAfter :=
  let y := expanded h s w
  resume c.toProgram (emit y.1) y.2 m

def total := savedOracle (logAfter h c s w).2 h.base

theorem retains : extendsCache (expanded h s w).2 (logAfter h c s w).2 :=
  (resume_answers _ _ _ m le_rfl).1

theorem prior (j : Fin a) :
    total h c s w (h.prior j) = h.base (h.prior j) := by
  have hit : Lazy.initial h (h.prior j) = some (h.base (h.prior j)) :=
    ite_eq_left ⟨j,rfl⟩
  have e := (run_answers h (batch s).toProgram w (4+m) le_rfl).1 _ _ hit
  exact congrArg (fun x : Option Digest => x.getD (h.base (h.prior j))) (retains h c s w _ _ e)

theorem batch_reads (i : Fin (4+m)) :
    (expanded h s w).1 i =
      ((batch s).input i (expanded h s w).1).elim (w i) (total h c s w) := by
  have e := (run_answers h (batch s).toProgram w (4+m) le_rfl).2 i i.isLt
  change answered (batch s).toProgram w i (expanded h s w).1 (expanded h s w).2 at e
  unfold answered at e
  cases hi : (batch s).input i (expanded h s w).1 <;> rw [hi] at e
  · exact e
  · simp only [Option.elim,total,savedOracle,retains h c s w _ _ e,Option.getD_some]

theorem branch_total (b : Tree) :
    (expanded h s w).1 (seedPin (branchPin b)) =
      total h c s w (encode (.branch (w (seedPin 0)) b)) := by
  rw [← master_read h s w]
  have e := batch_reads h c s w (seedPin (branchPin b))
  have p (y : Words (4+m)) :
      packet s (seedPin (branchPin b)) y = some (.branch (y (seedPin 0)) b) := by
    simp [packet,seedPin,branchPin,show b.val + 1 < 4 by omega]
  change _ = (Option.map encode (packet s _ _)).elim _ _ at e
  rw [p] at e
  exact e

/-- All reserved requests use the original seed and the same three
derived salt seeds, including rereads of salts for merged openings. -/
theorem emitted_total (j : Fin m) (r : Request) (hj : s.slot j = some r) :
    emit (expanded h s w).1 j = direct (total h c s w) (w (seedPin 0)) r := by
  have e := batch_reads h c s w (Fin.natAdd 4 j)
  have p (y : Words (4+m)) :
      packet s (Fin.natAdd 4 j) y = some (later y r) := by
    have eq : (⟨4+j.val-4, by omega⟩ : Fin m) = j := Fin.ext (by dsimp; omega)
    simp only [packet,Fin.val_natAdd,dite_eq_right (show ¬4+j.val < 4 by omega),eq,hj,Option.map_some]
  change _ = (Option.map encode (packet s _ _)).elim _ _ at e
  rw [p] at e
  change emit (expanded h s w).1 j = total h c s w (encode (later (expanded h s w).1 r)) at e
  rw [e]
  rcases r with ⟨x,i⟩|⟨b,u⟩
  · simp only [later,master_read,direct,cellAt,encode]
  · simp only [later,branch_total h c s w,direct,saltAt,encode]


theorem supply_total :
    supply s w (total h c s w) = emit (expanded h s w).1 := by
  funext j
  unfold supply
  cases hj : s.slot j with
  | none =>
    have e := batch_reads h c s w (Fin.natAdd 4 j)
    have eq : (⟨4+j.val-4, by omega⟩ : Fin m) = j := Fin.ext (by dsimp; omega)
    have no (v : Words (4+m)) : packet s (Fin.natAdd 4 j) v = none := by
      simp only [packet,Fin.val_natAdd,dite_eq_right (show ¬4+j.val < 4 by omega),eq,hj,Option.map_none]
    change _ = (Option.map encode (packet s _ _)).elim _ _ at e
    rw [no] at e
    exact e.symm
  | some r => exact (emitted_total h c s w j r hj).symm

theorem direct_joint :
    joint h c s = experiment (fun v => response c s v (total h c s v)) := by
  unfold joint
  congr 1
  funext v
  unfold response
  rw [supply_total]
  have eq := resume_direct (expanded h s v).2 c.toProgram (emit (expanded h s v).1) h.base
  change runDirect c.toProgram (total h c s v) _ m = _ at eq
  rw [eq]
  rfl

#print axioms prior
#print axioms batch_reads
#print axioms resume_reads
#print axioms direct_joint
end Shared
end StarkGen.Zk.Prefix.Seeded
