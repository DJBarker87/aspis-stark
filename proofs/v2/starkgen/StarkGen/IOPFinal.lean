import StarkGen.IOPSupport
import Mathlib.Tactic.LinearCombination

/-!
# Layer 6b, part 4: the final sumcheck and the fold products, for any configuration

The counterparts of `Sound/QueryBinding.lean` and `Sound/Product.lean`. The
size-free lemmas (`Recorded`, `keep`, `unpack`, `collect`, `linear_pair`,
`blockPoly`, `productPoly`, `product_in`, `product_at`) are V2's. The final
sumcheck has `f` rounds (V2: 6), each a `ChainN`; `chainN_start` replaces
V2's `chain_start`. The residual polynomials have `q` coefficients (V2: 21)
and the fold discrepancy tables are `Polys K L dF` (V2: `Polys K 469 6`).

Statement class: model theorems (deterministic, about one tape).
-/

open Polynomial Finset
open scoped Classical
open V2.Sound
open V2.Sound.IOP (dot boundary fold dual channels Basis Block Lane foldIn Recorded keep unpack
  collect linear_pair productPoly product_in product_at)

set_option linter.unusedSectionVars false
noncomputable section
namespace StarkGen.IOP

variable {B E K I J : Type} [Field B] [Field E] [Field K]
variable (cfg : Config)

/-- Two chains with the same points and end value have the same start value
if every round polynomial is determined by its value at its point. -/
theorem chainN_start {n : ℕ} {s t : Fin n → K[X]} {r : Fin n → K} {a b z : K}
    (hs : ChainN s r a z) (ht : ChainN t r b z)
    (step : ∀ i, (s i).eval (r i) = (t i).eval (r i) → s i = t i) : a = b :=
  chain_eq hs ht (fun ⟨i, ne, eq⟩ => ne (by rw [step i eq]))

/-- V2's `fold_binding` for a discrepancy table of any size. -/
theorem fold_binding [Fintype I] {l d : ℕ} {a : K} {u w : Block I K} {s : K[X]}
    (four : (4 : K) ≠ 0) {r : Polys K l d} (safe : ¬ cancel r a)
    (reg : Recorded r (s - productPoly u w))
    (h : s.eval a = dot (fold a u) (dual a w)) : foldIn s = dot u w := by
  rw [← product_at] at h
  rw [sub_eq_zero.mp (keep safe reg (by rw [eval_sub, h, sub_self])), product_in four]

variable {I₂ : Type} [Fintype I₂] (D : Geometry cfg I₂ B E K) (A : Air cfg I₂ E K)
  (m : Finset E) [Nonempty (Outside m)] [Nonempty (Sample cfg I₂)]
  [Fintype E] [Fintype K] (T : Messages cfg I₂ B E K) (w : Coins cfg D m)
variable (p : Strategy (Game cfg D m))

def lastError := C (secondOut cfg D m T w - dot T.final (folded cfg D A m w)) +
  C (queryClaim cfg D m T w - dot T.final (query cfg D A m w)) * X

/-- The true quadratic partial sums are indexed by the prefix. The equations
are the Boolean sum rule and the multilinear terminal evaluation. -/
structure FinalTests : Prop where
  evaluation : ∀ v i, (D.last.poly v).eval (D.nodes.z i) = dot v (A.queryWeight i)
  residuals : Recorded (msg cfg D m w p .residual : Polys K 2 (cfg.q - 1))
      (residual cfg D m w (left cfg D m T w)) ∧
    Recorded (msg cfg D m w p .residual : Polys K 2 (cfg.q - 1))
      (residual cfg D m w (right cfg D m T w))
  pair : Recorded (msg cfg D m w p .finalBatch : Polys K 1 1) (lastError cfg D A m T w)
  partialSums : ∃ t : Fin cfg.f → K[X],
    ChainN t (lastPoint cfg D m w) (dot T.final (lastWeight cfg D A m w))
      (A.finalEval T.final (lastPoint cfg D m w) *
        A.finalEval (lastWeight cfg D A m w) (lastPoint cfg D m w)) ∧
    ∀ i, Recorded ((msg cfg D m w p .finalRounds : Sequence E K cfg.f 1 2) i
      (prefixAt i (w .finalRounds : Fin cfg.f → E))) ((T.certificate i).val - t i)

theorem lastPair (tests : FinalTests cfg D A m T w p) (safe : Safe cfg D m w p)
    (acc : Accept cfg D A m T w) :
    secondOut cfg D m T w = dot T.final (folded cfg D A m w) ∧
    queryClaim cfg D m T w = dot T.final (query cfg D A m w) := by
  obtain ⟨t, ht, hreg⟩ := tests.partialSums
  have eq := chainN_start acc.final ht (by
    intro i hi
    apply sub_eq_zero.mp
    apply keep (x := lastPoint cfg D m w i) (fun h => safe .finalRounds ⟨i, h⟩) (hreg i)
    exact (eval_sub _ _ _).trans (sub_eq_zero.mpr hi))
  have hz : (lastError cfg D A m T w).eval (D.e (w .finalBatch)) = 0 := by
    unfold lastError
    rw [eval_add, eval_mul, eval_C, eval_C, eval_X]
    unfold lastWeight lastClaim dot at eq
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add, sum_add_distrib,
      mul_left_comm _ (D.e (w .finalBatch)) _, ← mul_sum] at eq
    unfold dot
    linear_combination eq
  have hp := linear_pair _ _ (keep (safe .finalBatch) tests.pair hz)
  exact ⟨sub_eq_zero.mp hp.1, sub_eq_zero.mp hp.2⟩

theorem weighted (tests : FinalTests cfg D A m T w p) :
    (residual cfg D m w (right cfg D m T w)).eval (rho cfg D m w) =
    queryClaim cfg D m T w - dot T.final (query cfg D A m w) := by
  let v := fun j => A.queryWeight (index cfg D m w j).1
  have eq : residual cfg D m w (right cfg D m T w) =
      residual cfg D m w (rightValue cfg D m T w) - ofFn cfg.q (fun j => dot T.final (v j)) := by
    unfold residual
    rw [← map_sub]
    congr 1
    ext j
    exact congrArg (rightValue cfg D m T w (index cfg D m w j) - ·) (tests.evaluation _ _)
  rw [eq, eval_sub, collect]
  rfl

attribute [local irreducible] support

theorem sampled (o : Oracles cfg D m T w p) (tests : FinalTests cfg D A m T w p)
    (safe : Safe cfg D m w p) (acc : Accept cfg D A m T w) : Hit cfg D m w p := by
  have l := keep (safe .residual) tests.residuals.1 acc.check
  have r := keep (safe .residual) tests.residuals.2 ((weighted cfg D A m T w p tests).trans
    (sub_eq_zero.mpr (lastPair cfg D A m T w p tests safe acc).2))
  unfold Hit
  rw [o.set]
  intro i hi
  obtain ⟨j, rfl⟩ := (reads_sample cfg D m w i).mp hi
  exact (in_support cfg D m T w (index cfg D m w j)).mpr ⟨unpack l j, unpack r j⟩

#print axioms chainN_start
#print axioms fold_binding
#print axioms lastPair
#print axioms weighted
#print axioms sampled

end StarkGen.IOP
