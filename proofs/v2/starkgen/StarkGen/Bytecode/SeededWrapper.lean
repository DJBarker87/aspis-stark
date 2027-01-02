import StarkGen.Bytecode.SeededRetry

/-! The fresh-seed campaign for an arbitrary finite projection of the result.
None after the eighth trial denotes Guard. Timings stay local. -/
noncomputable section
namespace StarkGen.Zk.Prefix.Seeded
open Bytecode V2.ZK V2.ZK.Hybrid
open V2.Sound (M F)
open V2.Sound.RO (Digest radix)
open scoped Classical V2.Sound.Concrete
set_option synthInstance.maxSize 1024

namespace SourceModel
open V2.Sound.RO (reduce)

namespace Variable
open Layouts
variable {d : Description}
local notation "cfg" => cfgOf d

open Future Shared
variable {I K V : Type} [Field K] [Fintype V] {a : ℕ}
  (c : Context d I K) (w : IOP.Witness (cfgOf d) M) (h : Lazy.History Bytes radix a)
  (project : Except Control.Error Bytes → V)

def publish : Except Control.Error Bytes → Option V
  | .error .guard => none
  | z => some (project z)

def stopOnResult (prev : Option V) : Caller (Option V) (Option V) where
  start z := prev.or (publish project z)
  ask _ := []
  update x _ := x
  finish x := PMF.pure (prev.or x)
  abort := PMF.pure prev

def seedSplit (k : ℕ) : Words (4+k) ≃ Digest × Words 3 × Words k :=
  partition.trans ((Equiv.prodCongr (uncons 3) (Equiv.refl _)).trans (Equiv.prodAssoc _ _ _))

theorem firstSeed (k : ℕ) (s : Digest) (z : Words 3 × Words k) :
    (seedSplit k).symm (s,z) (seedPin 0) = s :=
  congrArg Prod.fst ((seedSplit k).apply_symm_apply (s,z))

local notation "cs" => system c (fun _ : Option V => w) h (stopOnResult project) 0
local notation "s₀" => writesAt c.reg c.hm
variable (f : Oracle)

def trialAt : Retry V := fun seed j =>
  (uniformOfFintype (Words 3 × Words (m d))).bind fun z =>
    observe (cs j) (once s₀ (run c w) f ((seedSplit (m d)).symm (seed,z))) f

omit [Fintype V] in
theorem stopped (v : V) (y : Words (m d)) :
    observe (cs (some v)) y f = PMF.pure (some v) := by
  let j := some v
  let b := (layout d y).1
  let r := Layouts.view (build c (stopOnResult project j) w h 0 j) b
  let u := (cs j).start y
  change r.finish u = _
  unfold r
  rw [reader]
  cases output c w b <;> rfl

omit [Fintype V] in
theorem average_eq :
    averageStep (trialAt c w h project f) = Shared.real s₀ cs f := by
  funext j
  cases j with
  | none =>
    let k := fun v => observe (cs none) (once s₀ (run c w) f v) f
    exact (uniform_prod_bind (fun p => k ((seedSplit (m d)).symm p))).trans
      (bind_uniform_equiv (seedSplit (m d)).symm k)
  | some v =>
    unfold averageStep Shared.real experiment
    simp only [advance,stopped,PMF.bind_const]

local instance wrapperEq : DecidableEq Bytes := fun a b => Classical.propDecidable (a = b)

theorem fresh_campaign
    (valid : IOP.Valid cfg (relOf d c.input c.bit c.ξ c.D (verifierZk d)) w)
    (agree : ∀ b, Agreement c w b) (extra : Finset Bytes) :
    ∃ A : Finset Bytes, extra ⊆ A ∧ (∀ j, h.prior j ∈ A) ∧
      covered A (batch s₀).toProgram ∧ covered A (run c w) ∧
      Close ((uniformOfFintype (Table A)).bind fun t =>
          helper (trialAt c w h project (Shared.complete A (Lazy.initial h) t))
            (project (.error .config)))
        ((uniformOfFintype (Table A)).bind fun t =>
          ideal c (stopOnResult project) 0 8 (Shared.complete A (Lazy.initial h) t) none)
        (28 / (radix : ℝ) + bound d (m d) (m d) a 0 8) := by
  obtain ⟨A,hx,hp,batchOk,ops,queries,law⟩ :=
    public_campaign c (fun _ : Option V => w) h (stopOnResult project) 0
      (fun _ => valid) (fun _ => agree) extra
  refine ⟨A,hx,hp,batchOk,ops none,?_⟩
  have e := law 8 none
  rw [← persistent_campaign A s₀ cs batchOk ops (fun _ => reserved c w) queries] at e
  refine Close.trans ?_ e
  apply Future.mix
  intro t
  rw [← average_eq]
  exact retry_loss _ _

#print axioms firstSeed
#print axioms average_eq
#print axioms fresh_campaign
end Variable
end SourceModel
end StarkGen.Zk.Prefix.Seeded
