import StarkGen.Bytecode.SeededLoss
import StarkGen.Bytecode.SeededDigits

/-! Table-free applications need no pole term. The public stream has
four copy blocks and 508 more words, including unused sampler slots. -/
noncomputable section
namespace StarkGen.Zk.Prefix.Seeded
open Bytecode V2.ZK V2.ZK.Hybrid
open V2.Sound (M F)
open V2.Sound.RO (Digest radix reduce)
open scoped Classical V2.Sound.Concrete

abbrev Rest := Words 508

def halfPrice (A T b l : ℕ) : ℝ :=
  (((4 + slots b l)^2 + 4 + 4*(A+T) : ℕ) : ℝ) / 2^256 +
  (((labels l)^2 + slots b l*(A+T) : ℕ) : ℝ) / 2^256 +
  number b * ((381116250383543610507298442165971595567872 : ℝ) / 2^256)^256

variable {d : Description} {b l a q : ℕ} {H S Z I K : Type} [Field K]
  (hb : b ≤ 253) (hl : l ≤ 2^32)
  (reg : Registered d) (sc : Scope d) (hm : d.masked = true)
  (size : (cfgOf d).n = 10) (layout : intervals d = [(0,512)])
  (next : reserveNext d = true) (cols : (cfgOf d).cols = b+3)
  (empty : d.tables.length = 0)
  (input : ℕ → F) (bit : ℕ → Bool) (ξ : F) (D : IOP.Geometry (cfgOf d) I M F K)

include sc hm size layout next cols in
theorem half_one (w : IOP.Witness (cfgOf d) M)
    (hw : IOP.Valid (cfgOf d) (relOf d input bit ξ D (verifierZk d)) w)
    (h : Lazy.History Bytes radix a)
    (c : Lazy.Circuit Bytes S H (Blocks d Rest) Z radix (labels l) (slots b l) q)
    (k : Reply Rest H) (read : Stream Rest → Option (Frame d))
    (post : Stream Rest → Outcome d → PMF H)
    (hc : formatted c) (wire : ∀ u, Lazy.Wiring c u)
    (point : programmedAt decodeF h c k)
    (frame : frameAt decodeF k read post reg input bit ξ D (.empty empty) w) :
    Close (joint h c (padded hb hl))
      (Source.simulateStep (publicBlocks decodeF read post) reg input bit ξ)
      (halfPrice a q b l) := by
  let s := padded hb hl
  let p := publicBlocks decodeF read post
  have eq : rows ((uniformOfFintype F).map some) (integrate k) (cells d) [] =
      Source.simulateStep p reg input bit ξ := by
    rw [commute]
    apply congrArg ((uniformOfFintype (Stream Rest)).bind)
    funext x
    have goodx : good bit D (.empty empty) w (p.frame x) := by
      cases p.frame x <;> trivial
    exact (frame x goodx).trans (congrArg (fun y => y.bind (post x))
      (ideal_eq reg input bit ξ D (.empty empty) w sc hm hw (p.frame x) goodx))
  have bound := oracle_and_sampler h (batch s) (tail h c) c wire decodeF (cells d)
    (integrate k) (expansion (d := d) h c s (integrate k) (fixed d k))
      (programming decodeF h c s k wire point).2
  rw [eq,Fintype.card_fin,half_cells size layout next b cols] at bound
  rw [show joint h c (padded hb hl) = _ from shared_execution (d := d) h c s (integrate k) (fixed d k) hc]
  have arithmetic :
      ((((4+slots b l)*(4+slots b l) + 4 * (1+(a+q)) : ℕ) : ℝ) / radix +
        ((labels l * labels l + slots b l*(a+q) : ℕ) : ℝ) / radix) +
        number b * rejected radix orderF ^ 256 = halfPrice a q b l := by
    unfold halfPrice rejected
    rw [residue,Nat.mul_add 4 1,mul_one,← Nat.add_assoc]
    simp only [sq,radix,Nat.cast_pow,Nat.cast_ofNat]
  rw [← arithmetic]
  exact bound

include sc hm size layout next cols in
theorem half_campaign [Fintype H] (w : H → IOP.Witness (cfgOf d) M)
    (hw : ∀ i, IOP.Valid (cfgOf d) (relOf d input bit ξ D (verifierZk d)) (w i))
    (h : H → Lazy.History Bytes radix a)
    (c : H → Lazy.Circuit Bytes S H (Blocks d Rest) Z radix (labels l) (slots b l) q)
    (k : H → Reply Rest H) (read : H → Stream Rest → Option (Frame d))
    (post : H → Stream Rest → Outcome d → PMF H)
    (hc : ∀ i, formatted (c i)) (wire : ∀ i u, Lazy.Wiring (c i) u)
    (point : ∀ i, programmedAt decodeF (h i) (c i) (k i))
    (frame : ∀ i, frameAt decodeF (k i) (read i) (post i) reg input bit ξ D (.empty empty) (w i))
    (Q : ℕ) (start : H) :
    Close (campaign (fun i => joint (h i) (c i) (padded hb hl)) Q start)
      (campaign (fun i => Source.simulateStep (publicBlocks decodeF (read i) (post i))
        reg input bit ξ) Q start) (Q * halfPrice a q b l) := by
  apply compose
  intro i
  exact half_one hb hl reg sc hm size layout next cols empty input bit ξ D
    (w i) (hw i) (h i) (c i) (k i) (read i) (post i) (hc i) (wire i) (point i) (frame i)

#print axioms half_one
#print axioms half_campaign
end StarkGen.Zk.Prefix.Seeded
