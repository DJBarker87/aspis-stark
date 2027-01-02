import StarkGen.Bytecode.PrefixCampaign

/-! Statements needed to specialise the quantitative comparison to an
implementation. Keep the public experiment common across witnesses. -/
noncomputable section
namespace StarkGen.Zk.Prefix
open Bytecode V2.ZK V2.ZK.Hybrid
open V2.Sound (M F)
open scoped Classical V2.Sound.Concrete
local notation "U" => V2.Sound.RO.radix
variable {d : Description} {K I : Type} [Field K]
local notation "cfg" => cfgOf d

theorem passing_masking (reg : Registered d) (sc : Scope d) (hm : d.masked = true)
    (input : ℕ → F) (bit : ℕ → Bool) (ξ : F) (D : IOP.Geometry cfg I M F K)
    (a : Draw cfg M F) (z : Coins cfg F) (ok : columnGuard reg a)
    (pub : Public cfg M F) (plan : Plan d) (w w' : IOP.Witness cfg M)
    (hw : IOP.Valid cfg (relOf d input bit ξ D (verifierZk d)) w)
    (hw' : IOP.Valid cfg (relOf d input bit ξ D (verifierZk d)) w')
    (safe : safeAt bit z D plan w) (safe' : safeAt bit z D plan w') :
    let pass := (guard_iff reg a).mp ((columns_iff reg a).mp ok)
    let b := proverOf d input bit ξ (tape reg a) z (builder bit z D plan)
    distribution (tape reg a) pass pub b w = distribution (tape reg a) pass pub b w' := by
  intro pass b
  exact (registered_simulation reg input bit ξ a z D sc hm pass pub plan w hw safe).trans
    (registered_simulation reg input bit ξ a z D sc hm pass pub plan w' hw' safe').symm

namespace Source
variable {H Ω Key State Y J B Z : Type} [Fintype Ω] [Fintype J] [Fintype B] [Nonempty B]
    {n m a q s t f : ℕ} [NeZero f]

/-- Instantiate this interface per history. The private stream model
needs causal inputs even for discarded counter attempts. -/
structure Run (d : Description) (H Ω Key State Y J B Z : Type)
    (n m a q s t : ℕ) where
  prior : Lazy.History Key U a
  seed : Lazy.Secret.Batch Key Y U s J
  tail : Lazy.Secret.Tail Key Y H U t
  circuit : Lazy.Circuit Key State H B Z U n m q
  finish : List (Option F) → PMF H
  pole : Ω → PMF H

structure PublicLaw (d : Description) (H Ω : Type) where
  law : PMF Ω
  frame : Ω → Option (Frame d)
  coins : Ω → IOP.Challenges F
  post : Ω → Outcome d → PMF H

variable (r : Run d H Ω Key State Y J B Z n m a q s t)
    (p : PublicLaw d H Ω) (decode : Fin f ≃ F)

/-- Relate the seeded execution, with all of its prior and future reads,
to the cached oracle. Include visible errors and the one-attempt policy. -/
def execution (actual : PMF H) := actual =
  experiment fun v => r.tail.result (r.seed.emit (Lazy.Secret.answers r.prior r.seed v).1)
    (Lazy.Secret.extended r.prior r.seed v)

/-- Split the secret expansion from the queries in the commitment and
challenge phase. This requires the domain and counter encodings. -/
def expansion :=
  experiment (fun v => r.tail.result (r.seed.emit v) r.prior.base) =
    experiment (Lazy.execute r.prior r.circuit)

/-- Supply the saved answers for every opened node, salt and public
challenge, and identify the hidden field of every other input. -/
def programming :=
  (∀ b, Nonempty (Lazy.Wiring r.circuit b)) ∧
  ((uniformOfFintype B).bind fun b => experiment
    (Lazy.programmed r.prior (r.circuit.publicView (r.circuit.observe b)))) =
    rows (draws decode U 256) r.finish (cells d) []

/-- Connect the uniform cells, folds, certificate, salted multiproofs,
transcript and stopping branches to the externally driven experiment. -/
def rendering (reg : Registered d) (input : ℕ → F) (bit : ℕ → Bool) (ξ : F)
    (D : IOP.Geometry cfg I M F K) (plan : Plan d) (w : IOP.Witness cfg M) :=
  rows ((uniformOfFintype F).map some) r.finish (cells d) [] =
    p.law.bind fun x =>
      if good bit D plan w (p.frame x) then
        (external reg input bit ξ D plan w (p.frame x)).bind (p.post x)
      else r.pole x

def challengeLaw := (∀ x v, p.frame x = some v → v.z.copy = p.coins x) ∧
  atomLaw p.law p.coins (V2.Sound.atom : ℝ)

def simulateStep (reg : Registered d) (input : ℕ → F) (bit : ℕ → Bool) (ξ : F) :=
  p.law.bind fun x => (ideal reg input bit ξ (p.frame x)).bind (p.post x)

/-- An implementation instance supplies the five equalities or laws at
each history, with uniform budgets. -/
theorem fresh_campaign [Fintype H]
    (reg : Registered d) (sc : Scope d) (hm : d.masked = true)
    (input : ℕ → F) (bit : ℕ → Bool) (ξ : F) (D : IOP.Geometry cfg I M F K)
    (plan : Plan d) (w : H → IOP.Witness cfg M)
    (valid : ∀ h, IOP.Valid cfg (relOf d input bit ξ D (verifierZk d)) (w h))
    (actual : H → PMF H) (publicLaw : H → PublicLaw d H Ω)
    (model : H → Run d H Ω Key State Y J B Z n m a q s t)
    (exec : ∀ h, execution (model h) (actual h))
    (expand : ∀ h, expansion (model h))
    (program : ∀ h, programming (model h) decode)
    (render : ∀ h, rendering (model h) (publicLaw h) reg input bit ξ D plan (w h))
    (coins : ∀ h, challengeLaw (publicLaw h))
    (Q : ℕ) (start : H) :
    Close (campaign actual Q start)
      (campaign (fun h => simulateStep (publicLaw h) reg input bit ξ) Q start)
      (Q * loss d s (Fintype.card J) t n m a q f) := by
  apply compose
  intro h
  rw [show actual h = _ from exec h]
  exact one_proof reg sc hm input bit ξ D plan (w h) (valid h)
    _ _ _ _ _ (coins h).1 (coins h).2 decode _ _ _ _
    (fun b => Classical.choice ((program h).1 b)) _ (expand h) (program h).2 (render h)

#print axioms fresh_campaign
end Source
#print axioms passing_masking
end StarkGen.Zk.Prefix
