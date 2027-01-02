import StarkGen.Bytecode.SeededFilled

/-! Read the saved oracle after expansion and after the transcript. Even
when two addresses coincide, each recorded answer agrees with a direct
lookup. No freshness event is needed for these equalities. -/
noncomputable section
namespace StarkGen.Zk.Prefix.Seeded
open Bytecode V2.ZK V2.ZK.Hybrid
open V2.Sound (M F)
open V2.Sound.RO (Digest radix)
open scoped Classical V2.Sound.Concrete

abbrev Oracle := Bytes → Digest

def extendsCache (x y : Cache) : Prop :=
  ∀ k v, x k = some v → y k = some v

variable {a m : ℕ} (h : Lazy.History Bytes radix a)
  (g : Lazy.Program Bytes radix m) (v : Words m)

theorem step_keeps (i : Fin m) (y : Words m) (c : Cache) :
    extendsCache c (Lazy.step g i v y c).2 := by
  intro k w hk
  unfold Lazy.step
  split
  · exact hk
  next j _ =>
    by_cases e : k = j
    · subst j; simp [hk]
    · simp [Function.update,dite_eq_right e,hk]

def answered (i : Fin m) (y : Words m) (c : Cache) : Prop :=
  match g.input i y with
  | none => y i = v i
  | some k => c k = some (y i)

theorem run_answers (t : ℕ) (ht : t ≤ m) :
    let z := Lazy.run h g v t
    extendsCache (Lazy.initial h) z.2 ∧
    ∀ i : Fin m, i.val < t → answered g v i z.1 z.2 := by
  induction t with
  | zero => exact ⟨fun _ _ e => e,fun _ hi => by omega⟩
  | succ t ih =>
    obtain ⟨old,ans⟩ := ih (by omega)
    let j : Fin m := ⟨t,ht⟩
    let y := (Lazy.run h g v t).1
    let c := (Lazy.run h g v t).2
    let z := Lazy.step g j v y c
    have keep := step_keeps g v j y c
    have same (i : Fin m) (lt : i < j) : z.1 i = y i := by
      unfold z Lazy.step
      split <;> exact Function.update_of_ne (ne_of_lt lt) _ _
    rw [Lazy.run,dite_eq_left (show t < m from ht)]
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
      cases hj : g.input j y <;> simp [hj]

/-- The transcript may use the same address again after an abort. -/
theorem reads (f : Oracle) (i : Fin m) :
    let z := Lazy.run h g v m
    z.1 i = (g.input i z.1).elim (v i) (savedOracle z.2 f) := by
  have e := (run_answers h g v m le_rfl).2 i i.isLt
  unfold answered at e
  dsimp only
  cases hi : g.input i (Lazy.run h g v m).1 <;> rw [hi] at e
  · exact e
  · simp only [Option.elim,savedOracle,e,Option.getD_some]

def saltAt (f : Oracle) (master : Digest) (b : Tree) (u : Index) :=
  f (word (f (saltTag ++ (word master ++ [treeTag b]))) ++ idx u)

def cellAt (f : Oracle) (master : Digest) (x : Cell) (i : Fin 256) :=
  f (prefixTag ++ (word master ++ (x.1.val :: (idx x.2 ++ [i.val]))))

def direct (f : Oracle) (master : Digest) : Request → Digest
  | .inl (x,i) => cellAt f master x i
  | .inr (b,u) => saltAt f master b u

variable (s : Schedule m) (w : Words (4+m))

def expanded := Lazy.run h (batch s).toProgram w (4+m)
def oracle := savedOracle (expanded h s w).2 h.base

theorem master_read :
    (expanded h s w).1 (seedPin 0) = w (seedPin 0) := by
  have e := reads h (batch s).toProgram w h.base (seedPin 0)
  simpa only [expanded,batch,packet,seedPin,Fin.val_zero,show (0:ℕ) < 4 by decide,
    dite_true,Option.map_none,Option.elim] using e

theorem branch_read (b : Tree) :
    (expanded h s w).1 (seedPin (branchPin b)) =
      oracle h s w (encode (.branch (w (seedPin 0)) b)) := by
  rw [← master_read h s w]
  have e := reads h (batch s).toProgram w h.base (seedPin (branchPin b))
  have p (y : Words (4+m)) :
      packet s (seedPin (branchPin b)) y = some (.branch (y (seedPin 0)) b) := by
    simp [packet,seedPin,branchPin,show b.val + 1 < 4 by omega]
  change _ = (Option.map encode (packet s _ _)).elim _ _ at e
  rw [p] at e
  exact e

/-- All reserved requests use the original seed and the same three
derived salt seeds, including rereads of salts for merged openings. -/
theorem emitted (j : Fin m) (r : Request) (hj : s.slot j = some r) :
    emit (expanded h s w).1 j = direct (oracle h s w) (w (seedPin 0)) r := by
  have e := reads h (batch s).toProgram w h.base (Fin.natAdd 4 j)
  have p (y : Words (4+m)) :
      packet s (Fin.natAdd 4 j) y = some (later y r) := by
    have eq : (⟨4+j.val-4, by omega⟩ : Fin m) = j := Fin.ext (by dsimp; omega)
    simp only [packet,Fin.val_natAdd,dite_eq_right (show ¬4+j.val < 4 by omega),eq,hj,Option.map_some]
  change _ = (Option.map encode (packet s _ _)).elim _ _ at e
  rw [p] at e
  change emit (expanded h s w).1 j = oracle h s w (encode (later (expanded h s w).1 r)) at e
  rw [e]
  rcases r with ⟨x,i⟩|⟨b,u⟩
  · simp only [later,master_read,direct,cellAt,encode]
  · simp only [later,branch_read,direct,saltAt,encode]

theorem retained_prior (j : Fin a) :
    oracle h s w (h.prior j) = h.base (h.prior j) := by
  have old : Lazy.initial h (h.prior j) = some (h.base (h.prior j)) :=
    ite_eq_left ⟨j,rfl⟩
  have hit := (run_answers h (batch s).toProgram w (4+m) le_rfl).1 _ _ old
  simp only [oracle,savedOracle,expanded,hit,Option.getD_some]

#print axioms run_answers
#print axioms reads
#print axioms emitted
#print axioms retained_prior
end StarkGen.Zk.Prefix.Seeded
