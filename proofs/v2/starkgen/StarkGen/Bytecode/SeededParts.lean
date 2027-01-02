import StarkGen.Bytecode.SeededWireRounds

/-! Separate the dependence of the ordinary columns, batch and sumcheck messages on the public draws. -/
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


namespace Parts
open Tapes Arrays
variable {I K : Type} [Field K] (c : Context d I K) (w : IOP.Witness (cfgOf d) M)
    (v : Input d) (x : X d)

theorem semantic_eq {y : X d} {k : ℕ} (a : Same x y k)
    (i : ℕ) (h : 2*(i-4) ≤ k) (lt : i < d.protocol.nCh + d.shape.n) :
    semanticPayload (produce c w x v) i = semanticPayload (produce c w y v) i := by
  rw [produced,produced]
  unfold semanticPayload
  split
  · dsimp only [assemble,Prefix.render,rounds]
  split
  next hi =>
    obtain ⟨coins,eta⟩ := a.coins c.reg (by omega)
    let j : Fin (cfg).n := ⟨_,hi.2⟩
    have eq : wireRounds (sample x).alpha
        (rounds c w v (challenges x) (sample x).eta (sample x).alpha) j =
        wireRounds (sample y).alpha
        (rounds c w v (challenges y) (sample y).eta (sample y).alpha) j := by
      rw [coins,eta]
      apply round_eq
      intro r hr
      dsimp [j] at hr
      have nr := (rows_at c.reg).2
      exact a.alpha r (by omega)
    dsimp only [roundBytes,assemble,Prefix.render]
    dsimp only [sample,j] at eq
    rw [eq]
  · have ne : i ≠ d.protocol.nCh + (cfg).n := by change i ≠ d.protocol.nCh + d.shape.n; omega
    simp only [ite_eq_right ne]

#print axioms semantic_eq
end Parts

end Variable
end SourceModel
end StarkGen.Zk.Prefix.Seeded
