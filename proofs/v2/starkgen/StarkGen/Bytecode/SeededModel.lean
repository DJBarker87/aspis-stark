import StarkGen.Bytecode.SeededTrial
import StarkGen.Bytecode.SeededAgreementProof

/-! Adaptive proof requests with one persistent oracle. A caller can retain every published result and oracle answer. -/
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


namespace Requests
open Future Shared
variable {I K S H : Type} [Field K] {a : ℕ}
  (c : Context d I K) (w : H → IOP.Witness (cfgOf d) M)
  (h : Lazy.History Bytes radix a) (r : H → Caller S H) (q : ℕ)
  (reject : H → X d → Bool)
local notation "s₀" => writesAt c.reg c.hm
local notation "cs" => early c (fun j : State H => w (Prod.fst j)) h (dispatch r) q
  (fun j => reject (Prod.fst j))

variable [Fintype H] [Fintype S]
local instance modelEq : DecidableEq Bytes := fun a b => Classical.propDecidable (a = b)

def simulate (A : Finset Bytes) (Q : ℕ) (i : H) :=
  (uniformOfFintype (Table A)).bind fun t =>
    ideal c (dispatch r) q (8*Q) (Shared.complete A (Lazy.initial h) t) (i,0,false)

def requestSystem := cs

def independentLaw (A : Finset Bytes) (Q : ℕ) (i : H) :=
  (uniformOfFintype (Table A)).bind fun t =>
    campaign (Shared.real s₀ cs (Shared.complete A (Lazy.initial h) t)) (8*Q) (i,0,false)

def checkedLaw (A : Finset Bytes) (Q : ℕ) (i : H) :=
  (uniformOfFintype (Table A)).bind fun t =>
    campaign (checkedStep c w h r q reject (Shared.complete A (Lazy.initial h) t)) Q (i,0,false)

/-- One table domain and one simulator for all valid witness choices, early
pole decisions, request counts and initial caller states. -/
theorem model (extra : Finset Bytes) :
    ∃ A : Finset Bytes, extra ⊆ A ∧ (∀ j, h.prior j ∈ A) ∧
      covered A (batch s₀).toProgram ∧
      ∀ (w : H → IOP.Witness cfg M)
        (_ : ∀ j, IOP.Valid cfg (relOf d c.input c.bit c.ξ c.D (verifierZk d)) (w j))
        (reject : H → X d → Bool),
        (∀ j, covered A (run c (w j))) ∧ (∀ j y u, (session (requestSystem c w h r q reject j) y).ask u ∈ A) ∧
        ∀ Q i,
          Close (independentLaw c w h r q reject A Q i) (simulate c h r q A Q i)
            (bound d (m d) (m d) a q (8*Q)) ∧
          Close (checkedLaw c w h r q reject A Q i) (simulate c h r q A Q i)
            (Q * (28 / (radix : ℝ)) + bound d (m d) (m d) a q (8*Q)) := by
  obtain ⟨A,hx,hp,first,dom⟩ := common c h r q extra
  refine ⟨A,hx,hp,first,?_⟩
  intro w valid reject
  obtain ⟨ops,readers⟩ := dom w
  let wit := fun j : State H => w j.1
  let cut := fun j : State H => reject j.1
  have suffix : ∀ j y u, (session (early c wit h (dispatch r) q cut j) y).ask u ∈ A := by
    intro j y u
    rw [asks]
    exact readers j y u
  refine ⟨ops,suffix,?_⟩
  intro Q i
  have law : Close (independentLaw c w h r q reject A Q i) (simulate c h r q A Q i)
      (bound d (m d) (m d) a q (8*Q)) := by
    exact early_history (index c.reg c.hm) c.reg c.hm c.input c.bit c.ξ c.D c.sc wit
      (fun j => valid j.1) h (fun j => observer (q := q) c (dispatch r j))
      (fun _ => read c.reg) (fun j => failed d (dispatch r j)) (fun j => run c (wit j))
      (layout d) cut s₀ A first (fun j => ops j.1) (fun j => reserved c (wit j))
      suffix (fun j b => localRule c wit h (dispatch r) q cut j b (agreement c (wit j) b))
      (8*Q) (i,0,false)
  refine ⟨law,Close.trans ?_ law⟩
  exact Future.mix (uniformOfFintype (Table A)) (fun t =>
    checked_cost c w h r q reject (Shared.complete A (Lazy.initial h) t) Q (i,0,false))

#print axioms model
end Requests

end Variable
end SourceModel
end StarkGen.Zk.Prefix.Seeded
