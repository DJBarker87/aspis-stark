import StarkGen.Bytecode.SeededOverlap

/-! Sampler and commitment comparisons after the shared cache comparison.
The public stream length and the row set are arbitrary. -/
noncomputable section
namespace StarkGen.Zk.Prefix.Seeded
open Bytecode V2.ZK V2.ZK.Hybrid
open V2.Sound (M F)
open V2.Sound.RO (Digest radix)
open scoped Classical V2.Sound.Concrete

namespace Shared
variable {d : Description} {m n a q : ℕ} {H S R I K : Type}
  [Fintype R] [Nonempty R] [Field K]
  (base : ℕ) (h : Lazy.History Bytes radix a)
  (r : Attempt d S H R n m q) (s : Schedule m)

def error (a q m n C : ℕ) : ℝ :=
  (cost a q m + ((n*n + m*(a+q) : ℕ) : ℝ) / radix) + C * rejected radix orderF ^ 256

theorem sampled (wire : ∀ b, Lazy.Wiring (program base r) b) :
    Close (joint h (program base r) s)
      ((uniformOfFintype (Stream R)).bind (fixed d (reply base h r)))
      (error a q m n (cells d)) := by
  have first := detach h (program base r) s
  have second := programmed_mixture h (program base r) wire
  have eq := (programming decodeF h (program base r) s (reply base h r)
    wire (pointwise base h r)).2
  change (uniformOfFintype (Blocks d R)).bind (fun b =>
    experiment (Lazy.programmed h ((program base r).publicView ((program base r).observe b)))) =
    rows (draws decodeF radix 256) (integrate (reply base h r)) (cells d) [] at eq
  rw [eq] at second
  have third := sampler_bound (U := radix) decodeF (integrate (reply base h r)) (cells d) []
  rw [commute ((uniformOfFintype F).map some)] at third
  exact (first.trans second).trans third

local notation "cfg" => cfgOf d
theorem layouts [Fintype H]
    (reg : Registered d) (sc : Scope d) (hm : d.masked = true)
    (input : ℕ → F) (bit : ℕ → Bool) (ξ : F) (D : IOP.Geometry cfg I M F K)
    (w : H → IOP.Witness cfg M)
    (hw : ∀ i, IOP.Valid cfg (relOf d input bit ξ D (verifierZk d)) (w i))
    (history : H → Lazy.History Bytes radix a)
    (attempts : H → Attempt d S H R n m q)
    (read : H → Stream R → Option (Frame d)) (post : H → Stream R → Outcome d → PMF H)
    (wire : ∀ i b, Lazy.Wiring (program base (attempts i)) b)
    (render : ∀ i, frameAt decodeF (reply base (history i) (attempts i)) (read i)
      (post i) reg input bit ξ D (checkedPlan reg sc hm) (w i))
    (Q : ℕ) (start : H) :
    Close (campaign (fun i => joint (history i) (program base (attempts i)) s) Q start)
      (campaign (fun i => Source.simulateStep (publicBlocks decodeF (read i) (post i))
        reg input bit ξ) Q start)
      (Q * loss d (4+m) 4 (m+q) n m a q orderF) := by
  apply compose
  intro i
  let p := publicBlocks decodeF (read i) (post i)
  let k := reply base (history i) (attempts i)
  let plan := checkedPlan reg sc hm
  have first := sampled base (history i) (attempts i) s (wire i)
  have coins := challengeLaw decodeF (read i) (post i)
  have second := one_ideal reg sc hm input bit ξ D plan (w i) (hw i)
    p.law p.frame p.post (fixed d k) p.coins _ coins.1 coins.2
  have eq : (uniformOfFintype (Stream R)).bind (fixed d k) =
      p.law.bind (fun x =>
        if good bit D plan (w i) (p.frame x) then
          (StarkGen.Zk.Prefix.external reg input bit ξ D plan (w i) (p.frame x)).bind (p.post x)
        else fixed d k x) := by
    apply congrArg ((uniformOfFintype (Stream R)).bind)
    funext x
    split
    · exact render i x ‹_›
    · rfl
  rw [← eq] at second
  exact first.trans second

#print axioms sampled
#print axioms layouts
end Shared
end StarkGen.Zk.Prefix.Seeded
