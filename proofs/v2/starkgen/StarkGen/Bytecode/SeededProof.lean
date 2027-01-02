import StarkGen.Bytecode.SeededSampler
import StarkGen.Bytecode.SeededTrace

/-! A fixed-block comparison, followed by the uniform mixture. The
observer sees the public outcome even on abort. At a pole it receives
the original response law, including any early Unsatisfied error. -/
noncomputable section
namespace StarkGen.Zk.Prefix.Seeded
open Bytecode V2.ZK V2.ZK.Hybrid
open V2.Sound (M F)
open V2.Sound.RO (Digest radix reduce)
open scoped Classical V2.Sound.Concrete

variable {R H S Z I K : Type} [Fintype R] [Nonempty R] [Field K]
    {d : Description} {m n a q : ℕ}

abbrev Blocks (d : Description) (R : Type) := Private (cells d) × Stream R
abbrev Reply (R H : Type) := Stream R → List (Option F) → PMF H

def integrate (k : Reply R H) (xs : List (Option F)) :=
  (uniformOfFintype (Stream R)).bind fun x => k x xs

def fixed (d : Description) (k : Reply R H) (x : Stream R) :=
  rows ((uniformOfFintype F).map some) (k x) (cells d) []

theorem commute (p : PMF (Option F)) (k : Reply R H) (l : ℕ) (xs : List (Option F)) :
    rows p (integrate k) l xs =
      (uniformOfFintype (Stream R)).bind fun x => rows p (k x) l xs := by
  induction l generalizing xs with
  | zero => rfl
  | succ l ih =>
    simp only [rows,ih]
    exact PMF.bind_comm _ _ (fun y x => rows p (k x) l (y::xs))

variable (decode : Fin orderF ≃ F) (h : Lazy.History Bytes radix a)
  (c : Lazy.Circuit Bytes S H (Blocks d R) Z radix n m q)
  (s : Schedule m) (k : Reply R H)
  (read : Stream R → Option (Frame d)) (post : Stream R → Outcome d → PMF H)
local notation "run₀" => model (d := d) h c s (integrate k) (fixed d k)
local notation "pub" => publicBlocks decode read post

/-- The remaining comparison is pointwise in both public and private
digest blocks. It includes the abort on overlap with prior queries. -/
def programmedAt := ∀ (v : Private (cells d)) (x : Stream R),
  experiment (Lazy.programmed h (c.publicView (c.observe (v,x)))) =
    k x (consume decode (cells d) v [])

theorem programming (wire : ∀ b, Lazy.Wiring c b) (point : programmedAt decode h c k) :
    Source.programming run₀ decode := by
  refine ⟨fun b => ⟨wire b⟩, ?_⟩
  change (uniformOfFintype (Blocks d R)).bind (fun b =>
    experiment (Lazy.programmed h (c.publicView (c.observe b)))) = _
  rw [← uniform_prod_bind (fun b : Blocks d R =>
    experiment (Lazy.programmed h (c.publicView (c.observe b))))]
  unfold programmedAt at point
  simp only [point]
  exact consume_law decode (integrate k) (cells d) []

variable (reg : Registered d) (input : ℕ → F) (bit : ℕ → Bool) (ξ : F)
    (D : IOP.Geometry (cfgOf d) I M F K) (plan : Plan d) (w : IOP.Witness (cfgOf d) M)

def frameAt : Prop := ∀ x : Stream R, good bit D plan w ((pub).frame x) →
  fixed d k x =
    (StarkGen.Zk.Prefix.external reg input bit ξ D plan w ((pub).frame x)).bind (post x)

theorem rendering (frame : frameAt decode k read post reg input bit ξ D plan w) :
    Source.rendering run₀ pub reg input bit ξ D plan w := by
  unfold Source.rendering
  change rows _ (integrate k) _ _ = _
  rw [commute]
  apply congrArg ((uniformOfFintype (Stream R)).bind)
  funext x
  split
  · exact frame x ‹_›
  · rfl

theorem one (sc : Scope d) (hm : d.masked = true)
    (hw : IOP.Valid (cfgOf d) (relOf d input bit ξ D (verifierZk d)) w)
    (hc : formatted c) (wire : ∀ b, Lazy.Wiring c b) (point : programmedAt decode h c k)
    (frame : frameAt decode k read post reg input bit ξ D plan w) :
    Close (joint h c s) (Source.simulateStep pub reg input bit ξ)
      (loss d (4+m) 4 q n m a q orderF) := by
  rw [shared h c s hc]
  have coins := challengeLaw decode read post
  have bound := one_proof reg sc hm input bit ξ D plan w hw
    (pub).law (pub).frame (pub).post (fixed d k) (pub).coins coins.1 coins.2
    decode h (batch s) (tail h c) c wire (integrate k)
    (expansion (d := d) h c s (integrate k) (fixed d k))
    (programming decode h c s k wire point).2
    (rendering decode h c s k read post reg input bit ξ D plan w frame)
  rw [Fintype.card_fin] at bound
  exact bound

#print axioms programming
#print axioms rendering
#print axioms one
end StarkGen.Zk.Prefix.Seeded
