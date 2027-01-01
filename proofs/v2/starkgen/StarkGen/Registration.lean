import StarkGen.Closed

/-!
# A registration check for 128-bit soundness

`Config.ok128 : Config → Bool` is computable from the configuration alone. It
decides the well-formedness conditions, three side conditions of the
symbolic query bound, and `upper cfg ≤ 2^-128`, where `upper` is the error
bound with the query charge `C(T₁-1, q)/C(N₁, q)` replaced by its closed-form
upper bound `((T₁-1)/N₁)^q` (`queryCharge_le`). No binomial coefficient is
evaluated; the theorems below are stated for a symbolic configuration and no
numeral is reduced by the kernel.

`Config.withM31` sets the three atoms to the values for the degree-5 and
degree-10 extensions of M31 (`atom`, `atom²`, `accepted` of `Sound/Numbers.lean`):
`1/|E| ≤ atom` for `|E| = p^5`, `1/|K| ≤ atom²` for `|K| = p^10`, and
`1/|E \ m| ≤ accepted` for `|m| = p` (`field_atom`, `extension_atom`,
`outside_atom`). For BabyBear or KoalaBear only these atoms change (the
extension degrees and the excluded set change with the field); `ok128` and
`ok128_sound` are stated for any atoms.
-/

open Polynomial Finset
open scoped Classical
open V2.Sound

noncomputable section
namespace StarkGen

namespace Config

variable (cfg : Config)

/-- The conditions of `Config.WF` as one decidable conjunction. -/
def WFc : Prop :=
  0 ≤ cfg.a ∧ 0 ≤ cfg.b ∧ 0 ≤ cfg.c ∧ 1 ≤ cfg.lanes ∧ 1 ≤ cfg.cols ∧ 1 ≤ cfg.q ∧
  cfg.dO = 2^cfg.n ∧
  (cfg.N₀ = 4 * cfg.N₁ ∧ cfg.dO = 4 * (cfg.d₁ + 1)) ∧
  (cfg.N₁ = 4 * cfg.N₂ ∧ cfg.d₁ + 1 = 4 * (cfg.d₂ + 1)) ∧
  (4 * cfg.T₂ ≤ cfg.T₁ ∧ cfg.T₀ ≤ 4 * cfg.T₁) ∧
  (1 ≤ cfg.dO ∧ cfg.dO ≤ cfg.N₀ - 2 ∧ 121 * cfg.dO * cfg.N₀ ≤ 100 * cfg.T₀^2 ∧
    1331 * 1 * cfg.N₀^2 ≤ 3 * cfg.dO * cfg.K₀) ∧
  (1 ≤ cfg.d₁ ∧ cfg.d₁ ≤ cfg.N₁ - 2 ∧ 121 * cfg.d₁ * cfg.N₁ ≤ 100 * cfg.T₁^2 ∧
    1331 * 3 * cfg.N₁^2 ≤ 3 * cfg.d₁ * cfg.K₁) ∧
  (1 ≤ cfg.d₂ ∧ cfg.d₂ ≤ cfg.N₂ - 2 ∧ 121 * cfg.d₂ * cfg.N₂ ≤ 100 * cfg.T₂^2 ∧
    1331 * 3 * cfg.N₂^2 ≤ 3 * cfg.d₂ * cfg.K₂) ∧
  (4 ≤ cfg.n ∧ cfg.base + 2 ≤ cfg.cols) ∧
  6 ≤ cfg.dF ∧ cfg.f = cfg.n - 4 ∧
  (cfg.dO ≤ cfg.T₀ ∧ cfg.N₀ * cfg.dO < cfg.T₀^2 ∧
    cfg.N₀ * (cfg.T₀ - cfg.dO) / (cfg.T₀^2 - cfg.N₀ * cfg.dO) ≤ cfg.L)

theorem wf_of_WFc {cfg : Config} (h : cfg.WFc) : cfg.WF := by
  obtain ⟨a, b, c, l, co, q, r, f0, f1, t, j0, j1, j2, sh, deg, rounds, l0⟩ := h
  exact ⟨a, b, c, l, co, q, r, f0, f1, t, j0, j1, j2, sh, deg, rounds, l0⟩

/-- The row costs with the query charge replaced by `((T₁-1)/N₁)^q`. -/
def rowUpper (i : Test) : ℚ :=
  if i = .queries then (((cfg.T₁ - 1 : ℕ) : ℚ) / cfg.N₁)^cfg.q else cfg.rowCost i

def upper : ℚ := ∑ i ∈ tests, cfg.rowUpper i

/-- The proposition decided at registration. -/
def Ok128 : Prop :=
  cfg.WFc ∧ cfg.T₁ - 1 ≤ cfg.N₁ ∧ cfg.q ≤ cfg.T₁ - 1 ∧ 0 < cfg.N₁ ∧ cfg.upper ≤ 1 / 2^128

instance : Decidable cfg.Ok128 := by unfold Ok128 WFc; infer_instance

/-- The registration predicate. -/
def ok128 : Bool := decide cfg.Ok128

theorem errorBound_le_upper {cfg : Config} (h₁ : cfg.T₁ - 1 ≤ cfg.N₁) (h₂ : cfg.q ≤ cfg.T₁ - 1)
    (h₃ : 0 < cfg.N₁) : ErrorBound cfg ≤ cfg.upper := by
  unfold ErrorBound upper
  apply sum_le_sum
  intro i _
  unfold rowUpper
  split
  · subst_vars
    exact queryCharge_le cfg h₁ h₂ h₃
  · exact le_rfl

/-- A configuration accepted by `ok128` is well formed and has soundness
error at most `2^-128`. -/
theorem ok128_sound {cfg : Config} (h : cfg.ok128 = true) :
    cfg.WF ∧ ErrorBound cfg ≤ 1 / 2^128 := by
  obtain ⟨wf, h₁, h₂, h₃, hu⟩ := of_decide_eq_true h
  exact ⟨wf_of_WFc wf, (errorBound_le_upper h₁ h₂ h₃).trans hu⟩

/-- The configuration with the M31 atoms. -/
def withM31 : Config := { cfg with a := atom, b := atom^2, c := accepted }

end Config

/-- The composed registration theorem for M31: if `ok128` accepts the
configuration with the M31 atoms, one transcript against any strategy fails
with probability at most `2^-128`, for the degree-5 and degree-10
extensions and an excluded set of `p` elements. -/
theorem transcript_ok128 {E K I₂ : Type} [Field E] [Fintype E] [Field K] [Fintype K]
    [Fintype I₂] (cfg : Config) (m : Finset E) [Nonempty (Outside m)]
    [Nonempty (Sample cfg.withM31 I₂)] (z : E → K) (x : Nodes K I₂)
    (p : Strategy (stage cfg.withM31 m z x)) (ok : cfg.withM31.ok128 = true)
    (len : Fintype.card I₂ = cfg.N₂)
    (hf : Nat.card E = (2^31-1)^5) (hg : Nat.card K = (2^31-1)^10) (hm : m.card = 2^31-1)
    (inj : Function.Injective z) :
    prob (failure cfg.withM31 m z x p) ≤ 1 / 2^128 := by
  obtain ⟨wf, bound⟩ := Config.ok128_sound ok
  exact (transcript_closed cfg.withM31 m z x p wf len (field_atom hf) (extension_atom hg hf)
    (outside_atom m hm hf) inj).trans bound

#print axioms Config.wf_of_WFc
#print axioms Config.errorBound_le_upper
#print axioms Config.ok128_sound
#print axioms transcript_ok128

-- Computed (compiled evaluation, not a proof): the V2 configuration passes.
#eval v2.ok128

end StarkGen
