import StarkGen.Bytecode.SeededHybrid
import StarkGen.Bytecode.SeededOrdered

/-! The only state passed between simulated attempts is the public
history and the function updated at replayable entries. -/
noncomputable section
namespace StarkGen.Zk.Prefix.Seeded
open Bytecode V2.ZK V2.ZK.Hybrid
open V2.Sound (M F)
open V2.Sound.RO (Digest radix)
open scoped Classical V2.Sound.Concrete
set_option synthInstance.maxSize 1024

namespace Future

open Layouts Shared
variable {d : Description} {I K H S R : Type} [Field K] [Fintype R] [Nonempty R]
  {a n m q : ℕ}
local notation "cfg" => cfgOf d
variable (ix : Indexing d) (reg : Registered d) (hm : d.masked = true)
  (input : ℕ → F) (bit : ℕ → Bool) (ξ : F) (D : IOP.Geometry (cfgOf d) I M F K)
  (plan : Plan d) (w : IOP.Witness (cfgOf d) M)
  (h : Lazy.History Bytes radix a) (render : Renderer d R S H n m q)
  (read : Stream R → Option (Frame d)) (stop : Replay.View S H n m q)
  (g : Lazy.Program Bytes radix m) (e : Words m ≃ Blocks d R × Words n)

def post (k : Kernel H) (f : Oracle) (x : Stream R) (o : Outcome d) :=
  experiment (watch (Replay.session (render x (Clock.report o))) k f)

def simStep (k : Kernel H) (f : Oracle) :=
  Source.simulateStep (publicBlocks decodeF read (post render k f)) reg input bit ξ

def algebra (d : Description) : ℝ :=
  cells d * rejected radix orderF ^ 256 +
    2 * (2 * ((cfgOf d).links : ℝ) + 1) * (V2.Sound.atom : ℝ)

local notation "build" => display ix reg input bit ξ D plan w h render read stop
local notation "c₀" => program (NB d) (Layouts.attempt build g e)

theorem replace_fields (sc : Scope d)
    (hw : IOP.Valid cfg (relOf d input bit ξ D (verifierZk d)) w)
    (k : Kernel H) (f : Oracle) (masked : d.masked = true) :
    Close (raw c₀ k f) (simStep reg input bit ξ render read k f) (algebra d) := by
  let p := publicBlocks decodeF read (post render k f)
  let reply : Reply R H := fun x => asColumns (NB d) fun v z =>
    experiment (watch (Replay.session (build x v z)) k f)
  have eq : raw c₀ k f = rows (draws decodeF radix 256) (integrate reply) (cells d) [] := by
    unfold raw
    rw [← uniform_prod_bind (fun b : Blocks d R =>
      experiment (watch ((c₀).publicView ((c₀).observe b)) k f))]
    exact consume_law decodeF (integrate reply) (cells d) []
  rw [eq]
  have one := sampler_bound (U := radix) decodeF (integrate reply) (cells d) []
  rw [commute ((uniformOfFintype F).map some)] at one
  have coins := challengeLaw decodeF read (post render k f)
  have two := one_ideal reg sc masked input bit ξ D plan w hw p.law p.frame p.post
    (fixed d reply) p.coins _ coins.1 coins.2
  have lawEq : (uniformOfFintype (Stream R)).bind (fixed d reply) =
      p.law.bind (fun x => if good bit D plan w (p.frame x) then
        (StarkGen.Zk.Prefix.external reg input bit ξ D plan w (p.frame x)).bind (p.post x)
        else fixed d reply x) := by
    apply congrArg ((uniformOfFintype (Stream R)).bind)
    funext x
    split
    · let z := p.frame x
      let finish := fun o => experiment (watch (Replay.session (render x o)) k f)
      refine Eq.trans ?_ (Layouts.law ix reg masked input bit ξ D plan w z finish)
      unfold fixed
      rw [Layouts.count reg masked]
      unfold reply
      rw [column_law,← uniform_prod_bind (fun v : Input d =>
        finish (fields ix reg input bit ξ D plan w z v))]
      simp only [display,Arrays.all_success,Clock.loaded]
      rfl
    · rfl
  rw [← lawEq] at two
  exact one.trans two

variable (reader : H → Stream R → Option (Frame d))
  (observer : H → Renderer d R S H n m q)

def simulator : ℕ → Kernel H
  | 0 => fun _ i => PMF.pure i
  | j+1 => fun f i => simStep reg input bit ξ (observer i) (reader i) (simulator j) f

#print axioms replace_fields
#print axioms simulator
end Future
end StarkGen.Zk.Prefix.Seeded
