import StarkGen.Bytecode.SeededPersistentBound

/-! Early rejection on a subset of unsafe frames uses the same unconditional pole charge. -/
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
section
local notation "cfg" => cfgOf d
variable (ix : Indexing d) (reg : Registered d) (hm : d.masked = true)
  (input : ℕ → F) (bit : ℕ → Bool) (ξ : F) (D : IOP.Geometry (cfgOf d) I M F K)
  (plan : Plan d) (w : IOP.Witness (cfgOf d) M)
  (h : Lazy.History Bytes radix a) (render : Renderer d R S H n m q)
  (read : Stream R → Option (Frame d)) (stop : Replay.View S H n m q)
  (g : Lazy.Program Bytes radix m) (e : Words m ≃ Blocks d R × Words n)


/-- The test can select any subset of unsafe frames. In particular a
zero in a guard product need not correspond to an executed division. -/
def checkedRender (reject : Stream R → Bool) : Renderer d R S H n m q :=
  fun x => if reject x ∧ ¬ good bit D plan w
      ((read x).map fun s => {s with z := {s.z with copy := pre decodeF x}})
    then fun _ => stop else render x

variable (reject : Stream R → Bool)
local notation "actual" => checkedRender bit D plan w render read stop reject
local notation "build" => display ix reg input bit ξ D plan w h actual read stop
local notation "c₀" => program (NB d) (Layouts.attempt build g e)

theorem early_fields (sc : Scope d)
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
    next ok =>
      have agrees : actual x = render x := by
        unfold checkedRender
        exact ite_eq_right (fun h => h.2 ok)
      let z := p.frame x
      let finish := fun o => experiment (watch (Replay.session (render x o)) k f)
      refine Eq.trans ?_ (Layouts.law ix reg masked input bit ξ D plan w z finish)
      unfold fixed
      rw [Layouts.count reg masked]
      unfold reply
      rw [column_law,← uniform_prod_bind (fun v : Input d =>
        finish (fields ix reg input bit ξ D plan w z v))]
      simp only [display,Arrays.all_success,Clock.loaded,agrees]
      rfl
    · rfl
  rw [← lawEq] at two
  exact one.trans two

end
section
variable (ix : Indexing d) (reg : Registered d) (hm : d.masked = true)
  (input : ℕ → F) (bit : ℕ → Bool) (ξ : F) (D : IOP.Geometry (cfgOf d) I M F K)
  (sc : Scope d)
  (w : H → IOP.Witness (cfgOf d) M)
  (valid : ∀ i, IOP.Valid (cfgOf d) (relOf d input bit ξ D (verifierZk d)) (w i))
  (h : Lazy.History Bytes radix a)
  (observer : H → Renderer d R S H n m q)
  (reader : H → Stream R → Option (Frame d)) (stop : H → Replay.View S H n m q)
  (g : H → Lazy.Program Bytes radix m) (e : Words m ≃ Blocks d R × Words n)


variable (rejectAt : H → Stream R → Bool)
def actualAt (i : H) :=
  checkedRender bit D (checkedPlan reg sc hm) (w i) (observer i) (reader i) (stop i) (rejectAt i)

local notation "cs" => circuits ix reg hm input bit ξ D sc w h
  (actualAt reg hm bit D sc w observer reader stop rejectAt) reader stop g e
local notation "sim" => simulator reg input bit ξ reader observer

variable [Fintype H]

include valid in
theorem early_simulate (Q : ℕ) (f : Oracle) (i : H) :
    Close (repeatRaw cs Q f i) (sim Q f i) (Q * algebra d) := by
  induction Q generalizing f i with
  | zero => simpa only [repeatRaw,simulator,Nat.cast_zero,zero_mul] using Close.same (PMF.pure i)
  | succ j ih =>
    have start := early_fields ix reg input bit ξ D (checkedPlan reg sc hm) (w i) h
      (observer i) (reader i) (stop i) (g i) e (rejectAt i) sc (valid i) (sim j) f hm
    have later : Close (raw (cs i) (repeatRaw cs j) f) (raw (cs i) (sim j) f)
        (j * algebra d) := by
      unfold raw experiment watch
      apply mix
      intro b
      apply mix
      intro x
      apply mix
      intro u
      exact ih _ u
    rw [Nat.cast_succ,add_mul,one_mul]
    exact later.trans start

local instance earlyEq : DecidableEq Bytes := fun a b => Classical.propDecidable (a = b)
variable [Fintype S]

include valid in
theorem early_history {L : ℕ} (s : Schedule m) (A : Finset Bytes)
    (first : covered A (batch s).toProgram)
    (second : ∀ i, covered A (g i))
    (space : ∀ i, Shared.reserved s (g i))
    (suffix : ∀ i y u, (session (cs i) y).ask u ∈ A)
    (wire : ∀ i b, Collision.Local (cs i) b L)
    (Q : ℕ) (i : H) :
    Close ((uniformOfFintype (Table A)).bind fun t =>
        campaign (Shared.real s cs (complete A (Lazy.initial h) t)) Q i)
      ((uniformOfFintype (Table A)).bind fun t => sim Q (complete A (Lazy.initial h) t) i)
      (bound d m L a q Q) := by
  let _ : Nonempty H := ⟨i⟩
  have main := hybrid A s cs first second space suffix wire Q a h le_rfl i
  have last := mix (uniformOfFintype (Table A)) (fun t =>
    early_simulate ix reg hm input bit ξ D sc w valid h observer reader stop g e rejectAt Q
      (complete A (Lazy.initial h) t) i)
  rw [← total_bound]
  exact main.trans last

#print axioms early_fields
#print axioms early_history
end
end Future
end StarkGen.Zk.Prefix.Seeded
