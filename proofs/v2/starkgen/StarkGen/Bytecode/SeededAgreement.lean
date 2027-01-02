import StarkGen.Bytecode.SeededObserver
import StarkGen.Bytecode.SeededOperands

/-! Reduce wiring to a relation between instructions. On rejection every
operand is hidden. Passing cases compare templates, without quantifying over labels. -/
noncomputable section
namespace StarkGen.Zk.Prefix.Seeded
open Bytecode V2.ZK V2.ZK.Hybrid
open V2.Sound (M F)
open V2.Sound.RO (Digest radix)
open scoped Classical V2.Sound.Concrete
set_option synthInstance.maxSize 1024

namespace SourceModel
open V2.Sound.RO (reduce)

namespace Variable
open Layouts
variable {d : Description}
local notation "cfg" => cfgOf d

open Future.Format
variable {I K S H : Type} [Field K] {a : ℕ}
  (c : Context d I K) (w : IOP.Witness (cfgOf d) M) (b : Blocks d (R d))

structure Agreement : Prop where
  fan : Fanout c w b
  visible : ∀ v, output c w b = some v → ∀ i,
    selectedEntry (d := d) (hide b.2) (disclosed c b.2 v i) =
    selectedEntry (d := d) (hide b.2) (instruction c w b i)

theorem answer_shown (x : X d) (i : Fin (m d)) (hi : startAt d ≤ i.val) :
    shown (hide x) (answer x i) := by
  unfold answer
  split
  next h =>
    change hide x h.choose = false
    have yes : used x h.choose.val := by
      left
      by_contra! e
      have early : cells d*256 + h.choose.val < startAt d :=
        Nat.add_lt_add_left e _
      have eq : (physical (d := d) h.choose).val = cells d*256+h.choose.val := by
        unfold physical address
        dsimp only
        erw [ite_eq_left early]
      exact (not_lt_of_ge hi) (lt_of_eq_of_lt ((congrArg Fin.val h.choose_spec).trans eq) early)
    simp [hide,yes]
  · trivial

theorem cutoff (i : Fin (m d)) (he : (instruction c w b i).on ≠ false) :
    startAt d ≤ i.val := by
  by_contra! lo
  simp [instruction,body,lo,off] at he

def records (caller : Caller S H) (h : Lazy.History Bytes radix a) (q : ℕ) (j : H)
    (p : Agreement c w b) :
    Records (run c w) (layout d) (Layouts.view (build c caller w h q j)) b where
  slots := instruction c w b
  issued := issued c w b
  pairs := pairs c w b p.fan
  listed := by
    intro i
    rw [reader]
    cases ho : output c w b with
    | none => simp [observer,failed]
    | some v =>
      dsimp only [observer,success]
      rw [p.visible _ ho]
      split
      next yes => simp [selectedEntry,yes]
      next no =>
        have h' := cutoff c w b i (not_or.mp no).2
        refine ⟨answer b.2 i,answer_shown b.2 i h',
          fun u => response b.2 i h' b.1 u,?_⟩
        simp [selectedEntry,no]

theorem recovered (caller : Caller S H) (h : Lazy.History Bytes radix a) (q : ℕ) (j : H)
    (p : Agreement c w b) (u : Words (n d)) (i : Fin (m d)) :
    let r := Layouts.view (build c caller w h q j) b
    r.replay (Replay.visible r u) i =
      if r.hide (mark r.hide (instruction c w b i)) then none else
      ((run c w).input i ((layout d).symm (b,u))).map (fun k => (k,(layout d).symm (b,u) i)) :=
  reconstruct _ _ _ _ (records c w b caller h q j p) u i

#print axioms answer_shown
#print axioms records
#print axioms recovered
end Variable
end SourceModel
end StarkGen.Zk.Prefix.Seeded
