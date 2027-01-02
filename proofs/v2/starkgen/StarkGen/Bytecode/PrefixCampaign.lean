import StarkGen.Bytecode.PrefixOracle

noncomputable section
namespace StarkGen.Zk.Prefix
open Bytecode V2.ZK V2.ZK.Hybrid
open V2.Sound (M F)
open scoped Classical V2.Sound.Concrete

def cells (d : Description) :=
  ((cfgOf d).cols-3) * Fintype.card (FreeIndex d) + 3 * 2^(cfgOf d).n

/-- The first comparison hides private expansion, the second erases
protected queries, the third accounts for counter exhaustion. The last
term charges two repetitions including the empty-side value zero. -/
def loss (d : Description) (s g t n m a q f : ℕ) : ℝ :=
  ((((s*s + g * (1+(a+t)) : ℕ) : ℝ) / V2.Sound.RO.radix +
    ((n*n + m*(a+q) : ℕ) : ℝ) / V2.Sound.RO.radix) +
      cells d * rejected V2.Sound.RO.radix f ^ 256) +
    2 * (2 * ((cfgOf d).links : ℝ) + 1) * (V2.Sound.atom : ℝ)

variable {d : Description}
local notation "cfg" => cfgOf d
local notation "U" => V2.Sound.RO.radix

/-- Source obligations for the byte-level prover are the causal programs,
their wiring, and the three execution equalities below. The right side
uses only public inputs, public randomness and the observer. -/
theorem one_proof {Ω V I K : Type} [Fintype Ω] [Field K]
    (reg : Registered d) (sc : Scope d) (hm : d.masked = true)
    (input : ℕ → F) (bit : ℕ → Bool) (ξ : F) (D : IOP.Geometry cfg I M F K)
    (plan : Plan d) (w : IOP.Witness cfg M)
    (hw : IOP.Valid cfg (relOf d input bit ξ D (verifierZk d)) w)
    (law : PMF Ω) (frame : Ω → Option (Frame d)) (post : Ω → Outcome d → PMF V)
    (pole : Ω → PMF V) (coins : Ω → IOP.Challenges F)
    (agree : ∀ x s, frame x = some s → s.z.copy = coins x)
    (atoms : atomLaw law coins (V2.Sound.atom : ℝ))
    {Key State B Z J Y : Type} [Fintype B] [Nonempty B] [Fintype J]
    {n m a q s t f : ℕ} [NeZero f] (decode : Fin f ≃ F)
    (h : Lazy.History Key U a)
    (seed : Lazy.Secret.Batch Key Y U s J) (tail : Lazy.Secret.Tail Key Y V U t)
    (c : Lazy.Circuit Key State V B Z U n m q) (wire : ∀ b, Lazy.Wiring c b)
    (finish : List (Option F) → PMF V)
    (expand : experiment (fun v => tail.result (seed.emit v) h.base) =
      experiment (Lazy.execute h c))
    (program : ((uniformOfFintype B).bind fun b =>
        experiment (Lazy.programmed h (c.publicView (c.observe b)))) =
      rows (draws decode U 256) finish (cells d) [])
    (rendering : rows ((uniformOfFintype F).map some) finish (cells d) [] =
      law.bind fun x =>
        if good bit D plan w (frame x) then
          (external reg input bit ξ D plan w (frame x)).bind (post x)
        else pole x) :
    Close (experiment fun v => tail.result (seed.emit (Lazy.Secret.answers h seed v).1)
        (Lazy.Secret.extended h seed v))
      (law.bind fun x => (ideal reg input bit ξ (frame x)).bind (post x))
      (loss d s (Fintype.card J) t n m a q f) := by
  have h₁ := oracle_and_sampler h seed tail c wire decode (cells d) finish expand program
  rw [rendering] at h₁
  exact h₁.trans (one_ideal reg sc hm input bit ξ D plan w hw law frame post pole coins _ agree atoms)

section
variable {H : Type}

/-- A history contains all earlier reports and the retained oracle state.
Each transition draws fresh private coins. -/
def campaign (step : H → PMF H) : ℕ → H → PMF H
  | 0, x => PMF.pure x
  | n+1, x => (step x).bind (campaign step n)

theorem compose [Fintype H] (real sim : H → PMF H) (ε : ℝ)
    (step : ∀ h, Close (real h) (sim h) ε) (Q : ℕ) (h : H) :
    Close (campaign real Q h) (campaign sim Q h) (Q * ε) := by
  induction Q generalizing h with
  | zero => simpa [campaign] using Close.same (PMF.pure h)
  | succ n ih =>
    have first : Close ((real h).bind (campaign real n)) ((sim h).bind (campaign real n)) ε := by
      intro test
      rw [PMF.bind_bind,PMF.bind_bind]
      exact step h _
    have rest := mixture (sim h) (campaign real n) (campaign sim n) (fun _ => n*ε) ih
    rw [avg,← Finset.sum_mul,mass,one_mul] at rest
    rw [campaign,campaign,Nat.cast_succ,add_mul,one_mul,add_comm]
    exact first.trans rest
end

#print axioms one_proof
#print axioms compose
end StarkGen.Zk.Prefix
