import StarkGen.Bytecode.SeededProof
import StarkGen.Bytecode.IntervalMasking

noncomputable section
namespace StarkGen.Zk.Prefix.Seeded
open Bytecode V2.ZK V2.ZK.Hybrid
open V2.Sound (M F)
open V2.Sound.RO (Digest radix reduce)
open scoped Classical V2.Sound.Concrete

variable {R H S Z I K : Type} [Fintype R] [Nonempty R] [Field K]
    {d : Description} {m n a q : ℕ}

theorem free_count (size : (cfgOf d).n = 10) (layout : intervals d = [(0,512)])
    (next : reserveNext d = true) : Fintype.card (FreeIndex d) = 511 := by
  have dim : 4 ≤ (cfgOf d).n := by omega
  have top : 2^(cfgOf d).n = 1024 := by rw [size]; rfl
  have pos (r : FreeIndex d) : 513 ≤ rowIdx r.val := by
    simpa only [free_interval layout,next,Bool.toNat_true] using r.property
  let e : FreeIndex d ≃ Fin 511 := {
    toFun r := ⟨rowIdx r.val - 513,by have := row_lt dim r.val; omega⟩
    invFun i := ⟨rowOf (513+i.val),by
      rw [free_interval layout,next,index_inverse dim (by omega)]
      simp⟩
    left_inv r := by
      apply Subtype.ext
      simp only [Nat.add_sub_of_le (pos r),row_inverse]
    right_inv i := by
      apply Fin.ext
      dsimp
      rw [index_inverse dim (by omega)]
      omega }
  exact (Fintype.card_congr e).trans (Fintype.card_fin _)

theorem half_cells (size : (cfgOf d).n = 10) (layout : intervals d = [(0,512)])
    (next : reserveNext d = true) (b : ℕ) (cols : (cfgOf d).cols = b+3) :
    cells d = number b := by
  simp [cells,free_count size layout next,cols,size,number]

theorem repeated [Fintype H] (decode : Fin orderF ≃ F)
    (h : H → Lazy.History Bytes radix a)
    (c : H → Lazy.Circuit Bytes S H (Blocks d R) Z radix n m q)
    (s : Schedule m) (k : H → Reply R H)
    (read : H → Stream R → Option (Frame d)) (post : H → Stream R → Outcome d → PMF H)
    (reg : Registered d) (sc : Scope d) (hm : d.masked = true)
    (input : ℕ → F) (bit : ℕ → Bool) (ξ : F)
    (D : IOP.Geometry (cfgOf d) I M F K) (w : H → IOP.Witness (cfgOf d) M)
    (hw : ∀ i, IOP.Valid (cfgOf d) (relOf d input bit ξ D (verifierZk d)) (w i))
    (formats : ∀ i, formatted (c i)) (wire : ∀ i b, Lazy.Wiring (c i) b)
    (point : ∀ i, programmedAt decode (h i) (c i) (k i))
    (frame : ∀ i, frameAt decode (k i) (read i) (post i) reg input bit ξ D
      (checkedPlan reg sc hm) (w i)) (Q : ℕ) (start : H) :
    Close (campaign (fun i => joint (h i) (c i) s) Q start)
      (campaign (fun i => Source.simulateStep (publicBlocks decode (read i) (post i))
        reg input bit ξ) Q start)
      (Q * loss d (4+m) 4 q n m a q orderF) := by
  apply compose
  intro i
  exact one decode (h i) (c i) s (k i) (read i) (post i) reg input bit ξ D
    (checkedPlan reg sc hm) (w i) sc hm (hw i) (formats i) (wire i) (point i) (frame i)

#print axioms free_count
#print axioms half_cells
#print axioms repeated
end StarkGen.Zk.Prefix.Seeded
