import StarkGen.AirModel
import Mathlib.LinearAlgebra.Lagrange

/-!
# Layer 6b, part 2: reconstruction of columns, for any configuration

The counterpart of `Sound/Reconstruction.lean`. The size-free lemmas of that
file (`uniqueOn`, `descent`, `Layer`, `fold_eval`, `rebuild`, `match_at`) are
used unchanged; `Codes`, `listed`, `trace` and `base_descent` are restated
with the degrees and thresholds of the configuration. The numerical facts
V2 checks by `decide` (`1024 < 101951`, `255 < 25488`, `63 < 6372`) follow
from the Johnson conditions of `Config.WF` (`lt_of_johnson`).

Statement class: model theorems (deterministic).
-/

open Polynomial Finset
open scoped Classical
open V2.Sound
open V2.Sound.IOP (dot boundary fold dual channels Basis Block Lane foldIn Layer uniqueOn descent
  fold_eval rebuild)

set_option linter.unusedSectionVars false
noncomputable section
namespace StarkGen

/-! ## Arithmetic consequences of well-formedness -/

/-- The Johnson conditions force the degree below the agreement threshold. -/
theorem lt_of_johnson {d N T : ℕ} (h1 : 1 ≤ d) (h2 : d ≤ N - 2)
    (h3 : 121 * d * N ≤ 100 * T ^ 2) : d < T := by
  by_contra h
  push_neg at h
  have hN : d + 2 ≤ N := by omega
  have a : T ^ 2 ≤ d ^ 2 := Nat.pow_le_pow_left h 2
  have b : 121 * d * (d + 2) ≤ 121 * d * N := Nat.mul_le_mul_left _ hN
  nlinarith

namespace Config.WF
variable {cfg : Config} (wf : cfg.WF)
include wf

theorem dO_lt : cfg.dO < cfg.T₀ :=
  lt_of_johnson wf.johnson₀.1 wf.johnson₀.2.1 wf.johnson₀.2.2.1
theorem d₁_lt : cfg.d₁ < cfg.T₁ :=
  lt_of_johnson wf.johnson₁.1 wf.johnson₁.2.1 wf.johnson₁.2.2.1
theorem d₂_lt : cfg.d₂ < cfg.T₂ :=
  lt_of_johnson wf.johnson₂.1 wf.johnson₂.2.1 wf.johnson₂.2.2.1
theorem base_lt : cfg.base < cfg.cols := by have := wf.shape.2; omega
theorem cols_gt : 0 < cfg.cols := by have := wf.shape.2; omega

end Config.WF

end StarkGen

namespace StarkGen.IOP

variable {B E K I J : Type} [Field B] [Field E] [Field K]
variable (cfg : Config)

/-- The three V2 code laws, with the degrees of the configuration. -/
structure Codes {I₂ : Type} (D : Geometry cfg I₂ B E K) : Prop where
  coord : ∀ i, D.nodes.x i = D.e (D.b (D.t i))
  first : Layer D.nodes.y D.nodes.x cfg.d₁ cfg.dO D.line D.circle D.inv₀
  second : Layer D.nodes.z D.nodes.y cfg.d₂ cfg.d₁ D.last D.line D.inv₁
  readBase : ∀ p i, D.read (p.map D.b) i = D.b (D.baseRead p i)
  parityZero : ∀ c, D.parity (D.circle.poly c) = 0
  inverse : ∀ p : E[X], p.natDegree ≤ cfg.dO → D.parity (p.map D.e) = 0 →
    D.circle.poly (fun i => D.e (D.read p i)) = p.map D.e
  four : (4 : K) ≠ 0

variable {I₂ : Type} [Fintype I₂] (D : Geometry cfg I₂ B E K) (A : Air cfg I₂ E K)
  (m : Finset E) [Nonempty (Outside m)] [Nonempty (Sample cfg I₂)]
  [Fintype E] [Fintype K] (T : Messages cfg I₂ B E K) (w : Coins cfg D m)

def listed (p : Tuple cfg E) :=
  (∀ j, (p j).natDegree ≤ cfg.dO) ∧ ∃ S : Finset (Circle I₂), cfg.T₀ ≤ S.card ∧
    ∀ i ∈ S, ∀ j, (p j).eval (D.b (D.t i)) = word cfg D T i j

def data (p : Tuple cfg E) : Trace cfg E := fun j => D.read (p j)

/-- The base columns of the trace read from a column tuple (V2:
`fun j => D.read (p (baseCol j))`). -/
def trace (p : Tuple cfg E) : BaseTrace cfg E := fun j => D.read (baseOf cfg p j)

omit [Fintype I₂] [Fintype E] [Fintype K] in
theorem trace_eq (p : Tuple cfg E) (j : Fin cfg.base) (h : j.val < cfg.cols) (i : Row cfg) :
    trace cfg D p j i = data cfg D p ⟨j.val, h⟩ i := by
  unfold trace data
  rw [baseOf_eq cfg p j h]

omit [Fintype I₂] [Fintype E] [Fintype K] in
theorem distinctNodes (C : Codes cfg D) : Function.Injective D.t := by
  intro i j h
  apply D.nodes.ix
  rw [C.coord, C.coord, h]

omit [Fintype E] [Fintype K] in
theorem word_base (i : Circle I₂) (j : Fin cfg.base) (h : j.val < cfg.cols) :
    word cfg D T i ⟨j.val, h⟩ = D.b (T.base i j) := by
  simp only [word, j.isLt, ↓reduceDIte]

omit [Fintype E] [Fintype K] in
theorem base_descent (wf : cfg.WF) (C : Codes cfg D) {p : Tuple cfg E} (hp : listed cfg D T p) :
    ∃ a : Fin cfg.base → Row cfg → B, ∀ j i, trace cfg D p j i = D.b (a j i) := by
  obtain ⟨S, size, h⟩ := hp.2
  have each (j : Fin cfg.base) : ∃ v : Row cfg → B, ∀ i, trace cfg D p j i = D.b (v i) := by
    have hj : j.val < cfg.cols := lt_trans j.isLt wf.base_lt
    obtain ⟨q, _, eq, _⟩ := descent D.b D.t (fun i => T.base i j) (distinctNodes cfg D C)
      (lt_of_lt_of_le wf.dO_lt size) (hp.1 ⟨j.val, hj⟩) (by
        intro i hi
        exact (h i hi ⟨j.val, hj⟩).trans (word_base cfg D T i j hj))
    refine ⟨D.baseRead q, fun i => ?_⟩
    rw [trace_eq cfg D p j hj i]
    unfold data
    rw [← eq, C.readBase]
  choose a ha using each
  exact ⟨a, ha⟩

#print axioms lt_of_johnson
#print axioms StarkGen.Config.WF.dO_lt
#print axioms distinctNodes
#print axioms base_descent

end StarkGen.IOP
