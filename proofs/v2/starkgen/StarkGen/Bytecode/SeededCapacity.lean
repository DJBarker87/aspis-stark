import StarkGen.Bytecode.SeededAcross

/-! An upper bound on the occupied cache after a real prefix, including
repeated reads, unused slots and arbitrary prior entries. -/
noncomputable section
namespace StarkGen.Zk.Prefix.Seeded
open Bytecode V2.ZK V2.ZK.Hybrid
open V2.Sound (M F)
open V2.Sound.RO (Digest radix)
open scoped Classical V2.Sound.Concrete
set_option synthInstance.maxSize 1024

namespace Future

open Shared
variable {a m n q : ℕ} {S H B Z : Type}
local instance capacityEq : DecidableEq Bytes := fun a b => Classical.propDecidable (a = b)

def Fits (c : Cache) (a : ℕ) :=
  ∃ D : Finset Bytes, D.card ≤ a ∧ ∀ k, c k ≠ none → k ∈ D

theorem initial (h : Lazy.History Bytes radix a) : Fits (Lazy.initial h) a := by
  refine ⟨Finset.univ.image h.prior,by simpa using
    (Finset.card_image_le (s := Finset.univ) (f := h.prior)),?_⟩
  intro k hk
  unfold Lazy.initial at hk
  split at hk
  next e =>
    obtain ⟨i,hi⟩ := e
    exact Finset.mem_image.mpr ⟨i,Finset.mem_univ _,hi⟩
  · contradiction

theorem Fits.more {c : Cache} (h : Fits c a) : Fits c (a+1) := by
  obtain ⟨D,e,h⟩ := h
  exact ⟨D,by omega,h⟩

theorem Fits.write {c : Cache} (h : Fits c a) (j : Bytes) (y : Digest) :
    Fits (Function.update c j (some y)) (a+1) := by
  obtain ⟨D,e,h⟩ := h
  refine ⟨insert j D,(Finset.card_insert_le _ _).trans (by omega),?_⟩
  intro k hk
  by_cases ne : k = j
  · exact Finset.mem_insert.mpr (.inl ne)
  rw [Function.update_of_ne ne] at hk
  exact Finset.mem_insert_of_mem (h k hk)

theorem Fits.prior {c : Cache} (h : Fits c a) :
    ∃ p : Past, p.1 ≤ a ∧ store p = c := by
  obtain ⟨D,e,h⟩ := h
  have sub : {k | c k ≠ none} ⊆ (↑D : Set Bytes) := fun k hk => h k hk
  have fin : Shared.finite c := D.finite_toSet.subset sub
  refine ⟨save c,?_,restore _ fin⟩
  unfold save
  rw [dite_eq_left fin]
  let _ := Set.Finite.fintype fin
  let f : {k // c k ≠ none} → ↥D := fun k => ⟨k.val,h _ k.property⟩
  have inj : Function.Injective f := fun _ _ eq => Subtype.ext (congrArg (fun z : ↥D => z.val) eq)
  exact (Fintype.card_le_of_injective f inj).trans (by simpa using e)

theorem Fits.run {c : Cache} (h : Fits c a) (g : Lazy.Program Bytes radix m)
    (w : Words m) (j : ℕ) : Fits (resume g w c j).2 (a+j) := by
  induction j with
  | zero => exact h
  | succ j ih =>
    rw [resume,Nat.add_succ]
    split
    · rw [Lazy.step]
      split
      · exact ih.more
      · exact ih.write _ _
    · exact ih.more

theorem Fits.walk {c : Cache} (h : Fits c a) (r : Seen S H n q) (x : S)
    (w : Words q) (j : ℕ) : Fits (walkLog r x c j w).2 (a+j) := by
  induction j with
  | zero => exact h
  | succ j ih =>
    rw [walkLog,Nat.add_succ]
    split
    · exact ih.write _ _
    · exact ih.more

def reads (m q : ℕ) := (4+m)+m+q

theorem growth (h : Lazy.History Bytes radix a) (s : Schedule m)
    (c : Lazy.Circuit Bytes S H B Z radix n m q) (w : Words (4+m)) (v : Words q) :
    let z := logAfter h c s w
    let r := session c z.1
    Fits (walkLog r (c.start z.1) z.2 q v).2 (a + reads m q) := by
  intro z r
  have e : Fits (expanded h s w).2 (a+(4+m)) := by
    unfold expanded
    rw [← resumed_initial]
    exact (initial h).run _ _ _
  unfold reads
  rw [← Nat.add_assoc,← Nat.add_assoc]
  exact (e.run c.toProgram (emit (expanded h s w).1) m).walk r _ v q

#print axioms Fits.prior
#print axioms growth
end Future
end StarkGen.Zk.Prefix.Seeded
