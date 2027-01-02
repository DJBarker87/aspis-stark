import StarkGen.Bytecode.SeededSession

/-! The remaining rendering comparison starts at independent base
and extension arrays, before the mask is unpacked from D. -/
noncomputable section
namespace StarkGen.Zk.Prefix.Seeded
open Bytecode V2.ZK V2.ZK.Hybrid
open V2.Sound (M F)
open V2.Sound.RO (Digest radix reduce)
open scoped Classical V2.Sound.Concrete

variable {d : Description} {b l a q : ℕ} {H S I K : Type} [Field K]
  (hb : b ≤ 253) (hl : l ≤ 2^32)
  (reg : Registered d) (sc : Scope d) (hm : d.masked = true)
  (size : (cfgOf d).n = 10) (layout : intervals d = [(0,512)])
  (next : reserveNext d = true) (cols : (cfgOf d).cols = b+3)
  (empty : d.tables.length = 0)
  (input : ℕ → F) (bit : ℕ → Bool) (ξ : F) (D : IOP.Geometry (cfgOf d) I M F K)

abbrev Half (d : Description) (S H : Type) (b l q : ℕ) :=
  Attempt d S H Rest (labels l) (slots b l) q

def renders (w : IOP.Witness (cfgOf d) M) (h : Lazy.History Bytes radix a)
    (r : Half d S H b l q) (read : Stream Rest → Option (Frame d))
    (post : Stream Rest → Outcome d → PMF H) :=
  ∀ x, filled (b*511) h r 3072 x =
    (StarkGen.Zk.Prefix.external reg input bit ξ D (.empty empty) w
      ((publicBlocks decodeF read post).frame x)).bind (post x)

include sc hm size layout next cols in
theorem filled_one (w : IOP.Witness (cfgOf d) M)
    (hw : IOP.Valid (cfgOf d) (relOf d input bit ξ D (verifierZk d)) w)
    (h : Lazy.History Bytes radix a) (r : Half d S H b l q)
    (read : Stream Rest → Option (Frame d)) (post : Stream Rest → Outcome d → PMF H)
    (hc : formatted (program (b*511) r)) (wire : ∀ u, Lazy.Wiring (program (b*511) r) u)
    (render : renders reg empty input bit ξ D w h r read post) :
    Close (joint h (program (b*511) r) (padded hb hl))
      (Source.simulateStep (publicBlocks decodeF read post) reg input bit ξ)
      (halfPrice a q b l) := by
  refine half_one hb hl reg sc hm size layout next cols empty input bit ξ D w hw h
    (program (b*511) r) (reply (b*511) h r) read post hc wire (pointwise _ _ _) ?_
  intro x _
  exact (filled_law (b*511) h r 3072 (half_cells size layout next b cols) x).trans (render x)

include sc hm size layout next cols in
theorem filled_campaign [Fintype H] (w : H → IOP.Witness (cfgOf d) M)
    (hw : ∀ i, IOP.Valid (cfgOf d) (relOf d input bit ξ D (verifierZk d)) (w i))
    (h : H → Lazy.History Bytes radix a) (r : H → Half d S H b l q)
    (read : H → Stream Rest → Option (Frame d))
    (post : H → Stream Rest → Outcome d → PMF H)
    (hc : ∀ i, formatted (program (b*511) (r i)))
    (wire : ∀ i u, Lazy.Wiring (program (b*511) (r i)) u)
    (render : ∀ i, renders reg empty input bit ξ D (w i) (h i) (r i) (read i) (post i))
    (Q : ℕ) (start : H) :
    Close (campaign (fun i => joint (h i) (program (b*511) (r i)) (padded hb hl)) Q start)
      (campaign (fun i => Source.simulateStep (publicBlocks decodeF (read i) (post i))
        reg input bit ξ) Q start) (Q * halfPrice a q b l) := by
  apply compose
  intro i
  exact filled_one hb hl reg sc hm size layout next cols empty input bit ξ D
    (w i) (hw i) (h i) (r i) (read i) (post i) (hc i) (wire i) (render i)

#print axioms filled_one
#print axioms filled_campaign
end StarkGen.Zk.Prefix.Seeded
