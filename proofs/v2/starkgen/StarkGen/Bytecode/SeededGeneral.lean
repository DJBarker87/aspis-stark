import StarkGen.Bytecode.SeededLayouts

/-! Masked attempts for arbitrary active runs. The observer is a
function of the public stream, the report and visible labels. The bad
frame law includes any behaviour of the session on a pole. -/
noncomputable section
namespace StarkGen.Zk.Prefix.Seeded
open Bytecode V2.ZK V2.ZK.Hybrid
open V2.Sound (M F)
open V2.Sound.RO (Digest radix)
open scoped Classical V2.Sound.Concrete

set_option synthInstance.maxSize 1024
namespace Layouts
variable {d : Description} {I K H S R : Type} [Field K] [Fintype R] [Nonempty R]
  {a n m q : ℕ}
local notation "cfg" => cfgOf d

abbrev Renderer (d : Description) (R S H : Type) (n m q : ℕ) :=
  Stream R → Clock.Report d → Replay.View S H n m q
variable (ix : Indexing d) (reg : Registered d) (hm : d.masked = true)
  (input : ℕ → F) (bit : ℕ → Bool) (ξ : F) (D : IOP.Geometry (cfgOf d) I M F K)
  (plan : Plan d) (w : IOP.Witness (cfgOf d) M)
  (h : Lazy.History Bytes radix a) (render : Renderer d R S H n m q)
  (read : Stream R → Option (Frame d))

def finish (x : Stream R) (o : Outcome d) :=
  experiment (Lazy.programmed h (Replay.session (render x (Clock.report o))))

def fields (frame : Option (Frame d)) (v : Input d) : Clock.Report d :=
  match frame with
  | none => none
  | some s =>
    if e : columnGuard reg s.a then
      let pass := (guard_iff reg s.a).mp ((columns_iff reg s.a).mp e)
      let b := proverOf d input bit ξ (tape reg s.a) s.z (builder bit s.z D plan)
      some (message ix reg (tape reg s.a) pass s.pub b w v)
    else none

include hm in
theorem law (frame : Option (Frame d)) (k : Clock.Report d → PMF H) :
    ((uniformOfFintype (Input d)).bind fun v => k (fields ix reg input bit ξ D plan w frame v)) =
      (StarkGen.Zk.Prefix.external reg input bit ξ D plan w frame).bind
        (fun o => k (Clock.report o)) := by
  cases frame with
  | none => simp [fields,StarkGen.Zk.Prefix.external,Clock.report]
  | some s =>
    simp only [fields,StarkGen.Zk.Prefix.external]
    split
    · rw [← distribution_law ix reg hm]
      simp only [PMF.bind_bind,PMF.pure_bind,publish,PMF.bind_map,Function.comp_def,
        Clock.report,disclose,PMF.bind_const]
    · simp [Clock.report]

variable (abort : Replay.View S H n m q)
def display (x : Stream R) (v : List (Option M)) (e : List (Option F)) :=
  match collect v, collect e with
  | some u, some z =>
    let frame := (publicBlocks decodeF read (finish h render)).frame x
    render x (fields ix reg input bit ξ D plan w frame (Clock.load _ u,Clock.load _ z))
  | _,_ => abort

abbrev Builder (S H R : Type) (n m q : ℕ) :=
  Stream R → List (Option M) → List (Option F) → Replay.View S H n m q

variable (build : Builder S H R n m q) (g : Lazy.Program Bytes radix m)
  (e : Words m ≃ Blocks d R × Words n)

def view (b : Blocks d R) :=
  let xs := (consume decodeF (cells d) b.1 []).reverse
  build b.2 ((xs.take (NB d)).map (Option.map fun y => coordinates y 0)) (xs.drop (NB d))

def attempt : Attempt d S H R n m q :=
  ⟨g,e,Replay.start e (view build),fun x v u => Replay.session (build x v u)⟩

def wiring (b : Blocks d R) (p : Replay.Checks g e (view build) b) :
    Lazy.Wiring (program (NB d) (attempt build g e)) b :=
  Replay.transfer g e (view build) (program (NB d) (attempt build g e)).observe (fun _ => rfl) b p

local notation "obs" => display ix reg input bit ξ D plan w h render read abort
include hm in
theorem frame :
    frameAt decodeF (reply (NB d) h (attempt obs g e)) read (finish h render)
      reg input bit ξ D plan w := by
  intro x _
  rw [filled_law _ _ _ (NE d) (count reg hm)]
  let f := (publicBlocks decodeF read (finish h render)).frame x
  let k := fun z => experiment (Lazy.programmed h (Replay.session (render x z)))
  refine Eq.trans ?_ (law ix reg hm input bit ξ D plan w f k)
  rw [← uniform_prod_bind (fun v : Input d => k (fields ix reg input bit ξ D plan w f v))]
  simp only [filled,observed,attempt,display,Arrays.all_success,Clock.loaded]
  rfl

theorem campaign_bound [Fintype H] (sc : Scope d)
    (witness : H → IOP.Witness cfg M)
    (valid : ∀ i, IOP.Valid cfg (relOf d input bit ξ D (verifierZk d)) (witness i))
    (hist : H → Lazy.History Bytes radix a) (schedule : Schedule m)
    (ops : H → Lazy.Program Bytes radix m) (reader : H → Stream R → Option (Frame d))
    (observer : H → Renderer d R S H n m q) (stop : H → Replay.View S H n m q)
    (Q : ℕ) (start : H) :
    let build := fun i => display ix reg input bit ξ D (checkedPlan reg sc hm) (witness i)
      (hist i) (observer i) (reader i) (stop i)
    ∀ _checks : ∀ i b, Replay.Checks (ops i) e (view (build i)) b,
    Close (campaign (fun i => joint (hist i) (program (NB d) (attempt (build i) (ops i) e))
        schedule) Q start)
      (campaign (fun i => Source.simulateStep
        (publicBlocks decodeF (reader i) (finish (hist i) (observer i))) reg input bit ξ) Q start)
      (Q * loss d (4+m) 4 (m+q) n m a q orderF) := by
  intro builders checks
  exact Shared.layouts (NB d) schedule reg sc hm input bit ξ D witness valid hist
    (fun i => attempt (builders i) (ops i) e) reader (fun i => finish (hist i) (observer i))
    (fun i b => wiring _ _ _ b (checks i b))
    (fun i => frame ix reg hm input bit ξ D (checkedPlan reg sc hm) (witness i)
      (hist i) (observer i) (reader i) (stop i) (ops i) e) Q start

#print axioms law
#print axioms wiring
#print axioms frame
#print axioms campaign_bound
end Layouts
end StarkGen.Zk.Prefix.Seeded
