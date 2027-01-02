import StarkGen.Bytecode.SeededOpeningRows

/-! The strict prefix determines every active call in the two transcript phases. -/
noncomputable section
namespace StarkGen.Zk.Prefix.Seeded
open Bytecode V2.ZK V2.ZK.Hybrid
open V2.Sound (M F)
open V2.Sound.RO (Digest radix)
open scoped Classical V2.Sound.Concrete
set_option synthInstance.maxSize 1024

namespace SourceModel
namespace Variable
open Layouts Future.Format
variable {d : Description}
local notation "cfg" => cfgOf d


theorem branches {P : Prop} [Decidable P] {α : Type} {s t u v : α}
    (yes : P → s = u) (no : ¬ P → t = v) :
    (if P then s else t) = (if P then u else v) := by
  split
  · exact yes ‹_›
  · exact no ‹_›

open Tapes Parts
variable {I K : Type} [Field K] (c : Context d I K) (w : IOP.Witness (cfgOf d) M)
    (v : Input d) (x y : X d)


theorem generic_stage (header : Binding) (x y : X d) (u v : Msg d) (j : ℕ)
    (a : Same x y (j/2))
    (sem : j/2 < rowEnd d → semanticPayload u (4+j/2/2) = semanticPayload v (4+j/2/2))
    (cl : rowEnd d ≤ j/2 → claims u = claims v)
    (oodRow : advanceAt d ≤ j/2 → oodBytes u = oodBytes v)
    (bd : u.boundary = v.boundary)
    (pol : kappaAt d < j/2 → polyBytes u 0 = polyBytes v 0) :
    stage header x u j = stage header y v j := by
  unfold stage
  dsimp only
  refine branches ?_ ?_ <;> intro
  · simp only [sem ‹_›]
  refine branches ?_ ?_ <;> intro
  · have need := a.need (by omega)
    dsimp only at need
    rw [cl (by omega)]
    simp only [need]
  have p := a.points (by omega)
  simp only [p]
  refine branches ?_ ?_ <;> intro
  · rfl
  refine branches ?_ ?_ <;> intro
  · unfold counters; rw [p]
  refine branches ?_ ?_ <;> intro
  · rfl
  refine branches ?_ ?_ <;> intro
  · simp only [oodRow (by omega)]
  refine branches ?_ ?_ <;> intro
  · rfl
  refine branches ?_ ?_ <;> intro
  · simp only [bd]
  simp only [pol (by omega)]

theorem stage_eq (j : ℕ) (a : Same x y (j/2)) :
    stage c.header x (produce c w x v) j = stage c.header y (produce c w y v) j := by
  have nr := (rows_at c.reg).2
  apply generic_stage _ _ _ _ _ _ a
  · intro h
    unfold rowEnd at h
    exact semantic_eq c w v x a _ (by omega) (by omega)
  · exact Parts.claims_eq c w v x y a
  · exact ood_eq c w v x y a
  · rw [produced,produced]; dsimp only [assemble,Prefix.render]
  · exact poly0 c w v x y a

theorem end_eq (j : ℕ) (a : Same x y (mid d+j/2)) :
    endStage c.reg x (produce c w x v) j = endStage c.reg y (produce c w y v) j := by
  unfold endStage
  dsimp only
  refine branches ?_ ?_ <;> intro
  · simp only [poly1 c w v x y a (by omega)]
  refine branches ?_ ?_ <;> intro
  · rfl
  refine branches ?_ ?_ <;> intro
  · simp only [final_bytes c w v x y a (by omega),
      a.count (j/2-3) (by omega),a.count (j/2-4) (by omega)]
  have h : mid d+rhoAt d ≤ mid d+j/2 := by omega
  obtain ⟨r,u⟩ := decisions x y c.reg c.hm a h
  have payload := late c w v x y a (j/2-rhoAt d) (by omega)
  dsimp only at payload
  simp only [r,u,a.queries h,payload]

#print axioms stage_eq
#print axioms end_eq

end Variable
end SourceModel
end StarkGen.Zk.Prefix.Seeded
