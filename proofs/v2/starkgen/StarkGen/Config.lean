import Sound.Charges

/-!
# Configuration of a parametrised Circle STARK and its soundness error

`Config` collects the sizes that the V2 model fixes in types and numerals
(see `CENSUS.md`). `ErrorBound cfg` is the sum of the fifteen transcript
charges of `Sound/Charges.lean`, each written as an explicit function of the
configuration. The transcript order (`V2.Sound.Test`) is structural and is
reused unchanged.
-/

open Finset
open V2.Sound

namespace StarkGen

/-- Sizes of one configuration. The atoms `a`, `b`, `c` are upper bounds on
the mass of a single element of the challenge field `E`, of the batching
field `K`, and of `E` outside the excluded out-of-domain set. -/
structure Config where
  /-- Sumcheck variables; the trace has `2^n` rows. -/
  n : ℕ
  /-- Degree bound of each masked sumcheck round polynomial. -/
  dR : ℕ
  /-- List-size cap: candidate tuples tested at each stage. -/
  L : ℕ
  /-- Committed columns. -/
  cols : ℕ
  /-- Base-field columns (the first `base` columns); the last column is the
  mask column and the others are helper columns. -/
  base : ℕ
  /-- Row-constraint lanes combined by the θ challenge. -/
  lanes : ℕ
  /-- Helper sums combined by the μ challenge. -/
  helpers : ℕ
  /-- Copy links and the degree of each link polynomial. -/
  links : ℕ
  dLink : ℕ
  /-- Opening points of the semantic claims (V2: α, successor, partner, mask). -/
  openings : ℕ
  /-- Out-of-domain points. -/
  k : ℕ
  /-- Degree of the ambient circle polynomials. -/
  dO : ℕ
  /-- Evaluation domains, degrees and agreement thresholds of the circle code
  and the two folded line codes. -/
  N₀ : ℕ
  N₁ : ℕ
  N₂ : ℕ
  d₁ : ℕ
  d₂ : ℕ
  T₀ : ℕ
  T₁ : ℕ
  T₂ : ℕ
  /-- Exceptional-set caps of BCH+25 Theorem 4.6 for the three codes. -/
  K₀ : ℕ
  K₁ : ℕ
  K₂ : ℕ
  /-- Degree of the fold discrepancy polynomials. -/
  dF : ℕ
  /-- Queries. -/
  q : ℕ
  /-- Final sumcheck rounds (each of degree two). -/
  f : ℕ
  /-- Atoms of `E`, `K` and `E` outside the excluded set. -/
  a : ℚ
  b : ℚ
  c : ℚ

namespace Config

variable (cfg : Config)

/-- Total degree of the two copy trials: `links·dLink` for the denominator
product and `4·links` for the excluded values and the numerator. -/
def copyDeg : ℕ := cfg.links * cfg.dLink + 4 * cfg.links

/-- Batched claim vectors: one per opening point and one per OOD point. -/
def claims : ℕ := cfg.openings + cfg.k

/-- The query charge: all `q` sampled positions fall in a common success set
of at most `T₁ - 1` of the `N₁` first-line positions. -/
def queryCharge : ℚ := ((cfg.T₁ - 1).choose cfg.q : ℚ) / (cfg.N₁.choose cfg.q : ℚ)

/-- The fifteen charges in transcript order. -/
def rowCost : Test → ℚ
  | .copy => cfg.L * (cfg.copyDeg * cfg.a)^2
  | .theta => ((cfg.lanes - 1 : ℕ) : ℚ) * cfg.L * cfg.a
  | .equality => cfg.n * cfg.L * cfg.a
  | .mu => cfg.helpers * cfg.L * cfg.a
  | .eta => cfg.L * cfg.a
  | .masked => cfg.n * cfg.dR * cfg.L * cfg.a
  | .ood => (cfg.L.choose 2 : ℚ) * (cfg.dO * cfg.c)^cfg.k
  | .affineBatch => (((cfg.cols - 1 : ℕ) : ℚ) * cfg.K₀ + 2 * cfg.L) * cfg.b
  | .kappa => cfg.claims * cfg.L * cfg.a
  | .fold₀ => ((cfg.K₁ : ℚ) + cfg.dF * cfg.L) * cfg.b
  | .fold₁ => ((cfg.K₂ : ℚ) + cfg.dF * cfg.L) * cfg.b
  | .queries => cfg.queryCharge
  | .residual => 2 * ((cfg.q - 1 : ℕ) : ℚ) * cfg.a
  | .finalBatch => cfg.a
  | .finalRounds => 2 * cfg.f * cfg.a

end Config

/-- The soundness error of one fresh transcript: the sum of the fifteen
charges. -/
def ErrorBound (cfg : Config) : ℚ := ∑ i ∈ tests, cfg.rowCost i

/-- Well-formedness conditions used by the theorems. The Johnson conditions
are the side conditions under which the ArkLib proof of BCH+25 Theorem 4.6
bounds each exceptional set by its cap (`lean-arklib/BCH/Bridge.lean`,
`row_params`, there stated as `D·(1331/3)·n²/d ≤ cap` over the reals and
here multiplied out by `3d`). The fold conditions say that each fold is four-to-one. -/
structure Config.WF (cfg : Config) : Prop where
  a_nonneg : 0 ≤ cfg.a
  b_nonneg : 0 ≤ cfg.b
  c_nonneg : 0 ≤ cfg.c
  lanes_pos : 1 ≤ cfg.lanes
  cols_pos : 1 ≤ cfg.cols
  q_pos : 1 ≤ cfg.q
  rows : cfg.dO = 2^cfg.n
  fold₀ : cfg.N₀ = 4 * cfg.N₁ ∧ cfg.dO = 4 * (cfg.d₁ + 1)
  fold₁ : cfg.N₁ = 4 * cfg.N₂ ∧ cfg.d₁ + 1 = 4 * (cfg.d₂ + 1)
  thresholds : 4 * cfg.T₂ ≤ cfg.T₁ ∧ cfg.T₀ ≤ 4 * cfg.T₁
  johnson₀ : 1 ≤ cfg.dO ∧ cfg.dO ≤ cfg.N₀ - 2 ∧ 121 * cfg.dO * cfg.N₀ ≤ 100 * cfg.T₀^2 ∧
    1331 * 1 * cfg.N₀^2 ≤ 3 * cfg.dO * cfg.K₀
  johnson₁ : 1 ≤ cfg.d₁ ∧ cfg.d₁ ≤ cfg.N₁ - 2 ∧ 121 * cfg.d₁ * cfg.N₁ ≤ 100 * cfg.T₁^2 ∧
    1331 * 3 * cfg.N₁^2 ≤ 3 * cfg.d₁ * cfg.K₁
  johnson₂ : 1 ≤ cfg.d₂ ∧ cfg.d₂ ≤ cfg.N₂ - 2 ∧ 121 * cfg.d₂ * cfg.N₂ ≤ 100 * cfg.T₂^2 ∧
    1331 * 3 * cfg.N₂^2 ≤ 3 * cfg.d₂ * cfg.K₂
  /-- Trace shape: at least four variables (two four-to-one folds), and
  base, helper and mask columns. -/
  shape : 4 ≤ cfg.n ∧ cfg.base + 2 ≤ cfg.cols
  /-- Two cubic factors and the remaining Boolean coordinates. -/
  foldDegree : 6 ≤ cfg.dF
  rounds : cfg.f = cfg.n - 4
  /-- The Johnson list bound on the circle code is at most `L`
  (`Sound/Johnson.lean`, `full_list`). -/
  list₀ : cfg.dO ≤ cfg.T₀ ∧ cfg.N₀ * cfg.dO < cfg.T₀^2 ∧
    cfg.N₀ * (cfg.T₀ - cfg.dO) / (cfg.T₀^2 - cfg.N₀ * cfg.dO) ≤ cfg.L

theorem rowCost_nonneg {cfg : Config} (h : cfg.WF) (i : Test) : 0 ≤ cfg.rowCost i := by
  have ha := h.a_nonneg
  have hb := h.b_nonneg
  have hc := h.c_nonneg
  cases i <;> simp only [Config.rowCost, Config.queryCharge] <;> positivity

theorem errorBound_nonneg {cfg : Config} (h : cfg.WF) : 0 ≤ ErrorBound cfg :=
  sum_nonneg fun i _ => rowCost_nonneg h i

/-! ## The V2 configuration -/

/-- V2: ten variables, list cap 469, 30 columns, 33 lanes, four helpers, 133
links of degree 24, four opening points, three OOD points, folds of the
2^23-point circle code to 2^21 and 2^19 positions, 21 queries, six final
rounds, and the atoms of `Sound/Numbers.lean`. -/
def v2 : Config where
  n := 10
  dR := 27
  L := 469
  cols := 30
  base := 27
  lanes := 33
  helpers := 4
  links := 133
  dLink := 24
  openings := 4
  k := 3
  dO := 1024
  N₀ := 8388608
  N₁ := 2097152
  N₂ := 524288
  d₁ := 255
  d₂ := 63
  T₀ := 101951
  T₁ := 25488
  T₂ := 6372
  K₀ := k0
  K₁ := k1
  K₂ := k2
  dF := 6
  q := 21
  f := 6
  a := atom
  b := atom^2
  c := accepted

/-- Each V2 charge is the charge of `Sound/Charges.lean`. The query charge is
compared symbolically; no binomial coefficient is evaluated. -/
theorem v2_rowCost (i : Test) : v2.rowCost i = cost i := by
  cases i
  case queries =>
    have e : (25488 - 1 : ℕ) = 25487 := by norm_num
    simp only [Config.rowCost, Config.queryCharge, v2, cost, rowCost, H, N, e]
  all_goals
    simp only [Config.rowCost, Config.copyDeg, Config.claims, v2, cost, rowCost, pair_count]
    try push_cast
    try ring

/-- The V2 configuration satisfies the well-formedness conditions. Each
numerical condition is a comparison of naturals below `2^70`. -/
theorem v2_wf : v2.WF where
  a_nonneg := atom_nonneg
  b_nonneg := sq_nonneg atom
  c_nonneg := accepted_bound.1
  lanes_pos := by norm_num [v2]
  cols_pos := by norm_num [v2]
  q_pos := by norm_num [v2]
  rows := by norm_num [v2]
  fold₀ := by norm_num [v2]
  fold₁ := by norm_num [v2]
  thresholds := by norm_num [v2]
  johnson₀ := by norm_num [v2, k0]
  johnson₁ := by norm_num [v2, k1]
  johnson₂ := by norm_num [v2, k2]
  shape := by norm_num [v2]
  foldDegree := le_rfl
  rounds := rfl
  list₀ := by norm_num [v2]

/-- At the V2 configuration the parametric error is exactly `R`. -/
theorem v2_errorBound : ErrorBound v2 = R := by
  unfold ErrorBound R
  exact sum_congr rfl fun i _ => v2_rowCost i

/-- Hence the V2 bound `R < 2^-133` of `Sound/Charges.lean`. -/
theorem v2_errorBound_lt : ErrorBound v2 < unit133 :=
  v2_errorBound ▸ (stark_terms .queries).2

#print axioms v2_wf
#print axioms v2_rowCost
#print axioms v2_errorBound
#print axioms v2_errorBound_lt

end StarkGen
