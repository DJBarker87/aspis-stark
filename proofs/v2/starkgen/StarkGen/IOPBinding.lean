import StarkGen.IOPFinal

/-!
# Layer 6b, part 5: binding of the opened claims, for any configuration

The counterpart of `Sound/Binding.lean`. The affine batch has `cols - 1`
free coefficients (V2: 29), the claim vector `claims = openings + k` slots
(V2: 7), and the out-of-domain pins read the last `k` slots at the `k`
points (V2: slots 4, 5, 6 at the three points of a `Triple`). The rational
parametrisation factor `(1 + t²)^512` of V2 is `(1 + t²)^(dO/2)`; it enters
only the definition of `Pins`, never a proof step.

Statement class: model theorems (deterministic, about one tape).
-/

open Polynomial Finset
open scoped Classical
open V2.Sound
open V2.Sound.IOP (dot boundary fold dual channels Basis Block Lane foldIn Recorded keep unpack
  collect linear_pair productPoly product_in product_at uniqueOn)

set_option linter.unusedSectionVars false
noncomputable section
namespace StarkGen.IOP

variable {B E K I J : Type} [Field B] [Field E] [Field K]
variable (cfg : Config)

/-- A nonzero vector discrepancy selects a component before `g` is drawn.
A free direction has nonzero slope unless only the constant survives. -/
def DirectionTest {I₂ : Type} (a : Batch K (cfg.cols - 1) cfg.L (Circle I₂))
    (g : Coeff K (cfg.cols - 1)) (v : I → Col cfg → K) :=
  (∃ i j, v i j ≠ 0) → ∃ i, (∃ j, v i j ≠ 0) ∧ ∃ k,
    let c := a.checks k
    (v i (succ' cfg c.1) ≠ 0 ∨ ∀ j : Fin (cfg.cols - 1), v i (succ' cfg j) = 0) ∧
    Recorded (c.2 (rest c.1 g))
      (C (batch cfg g (v i) - g c.1 * v i (succ' cfg c.1)) + C (v i (succ' cfg c.1)) * X)

theorem separate {I₂ : Type} {a : Batch K (cfg.cols - 1) cfg.L (Circle I₂)}
    {g : Coeff K (cfg.cols - 1)} {v : I → Col cfg → K}
    (safe : ¬ projected a g) (test : DirectionTest cfg a g v)
    (zero : ∀ i, batch cfg g (v i) = 0) : ∀ i j, v i j = 0 := by
  intro i j
  by_contra bad
  obtain ⟨r, ⟨s, ne⟩, k, slope, reg⟩ := test ⟨i, j, bad⟩
  let c := a.checks k
  have hz := linear_pair _ _ (keep (x := g c.1) (fun h => safe ⟨k, h⟩) reg (by
    rw [eval_add, eval_C, eval_mul, eval_C, eval_X, zero]
    ring))
  have all := slope.resolve_left (fun h => h hz.2)
  have h0 : 0 < cfg.cols := by have := s.isLt; omega
  by_cases hs : s.val = 0
  · have eq := zero r
    rw [batch_split cfg h0] at eq
    simp only [all, smul_zero, sum_const_zero, add_zero] at eq
    have e : s = ⟨0, h0⟩ := Fin.ext hs
    rw [e] at ne
    exact ne eq
  · have e : s = succ' cfg ⟨s.val - 1, by omega⟩ := Fin.ext (by simp only [succ']; omega)
    rw [e] at ne
    exact ne (all _)

theorem circle_injective {I₂ : Type} [Fintype I₂] {D : Geometry cfg I₂ B E K} (C : Codes cfg D)
    (size : cfg.d₁ < Fintype.card (Line₁ I₂)) : Function.Injective D.circle.poly := by
  intro u v h
  have size' : cfg.d₁ < (univ : Finset (Line₁ I₂)).card := by rw [card_univ]; exact size
  have eq (j : Fin 4) : (fun i => u (i, j)) = (fun i => v (i, j)) := by
    apply C.first.injective
    apply uniqueOn D.nodes.y D.nodes.iy size' (C.first.degree _) (C.first.degree _)
    intro i _
    rw [← C.first.localEval, ← C.first.localEval, h]
  exact funext fun i => congrFun (eq i.2) i.1

theorem dot_batch [Fintype I] (g : Coeff K (cfg.cols - 1)) (v : Col cfg → I → K) (u : I → K) :
    dot (batch cfg g v) u = batch cfg g (fun j => dot (v j) u) := by
  simp only [batch, dot, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, sum_mul, mul_sum, mul_assoc]
  exact sum_comm

variable {I₂ : Type} [Fintype I₂] (D : Geometry cfg I₂ B E K) (A : Air cfg I₂ E K)
  (m : Finset E) [Nonempty (Outside m)] [Nonempty (Sample cfg I₂)]
  [Fintype E] [Fintype K] (T : Messages cfg I₂ B E K) (w : Coins cfg D m)
variable (p : Strategy (Game cfg D m))

def primal (v : Tuple cfg E) := batch cfg (γ cfg D m w) (fun j i => D.e (data cfg D v j i))
def parityVec (v : Tuple cfg E) (_ : Unit) (j : Col cfg) := D.parity ((v j).map D.e)
def InCode (v : Tuple cfg E) :=
  ∀ j, D.circle.poly (fun i => D.e (data cfg D v j i)) = (v j).map D.e
def forms := A.weight (w .masked) (points cfg D m w)
def discrepancy (v : Tuple cfg E) (i : Fin cfg.claims) (j : Col cfg) :=
  D.e (T.answers i j) - dot (fun r => D.e (data cfg D v j r)) (forms cfg D A m w i)
def truePoly (v : Tuple cfg E) :=
  combined cfg (fun j => dot (primal cfg D m w v) (forms cfg D A m w j))
    (dot (primal cfg D m w v) A.inactive)
def firstError (v : Tuple cfg E) :=
  T.first.val - productPoly (primal cfg D m w v) (weights cfg D A m w)
def secondError (v : Tuple cfg E) := T.second.val -
  productPoly (fold (α cfg D m w) (primal cfg D m w v)) (dual (α cfg D m w) (weights cfg D A m w))

structure OpeningTests : Prop where
  parity : ∀ v, listed cfg D T v →
    DirectionTest cfg (msg cfg D m w p .affineBatch) (γ cfg D m w) (parityVec cfg D v)
  values : ∀ v, listed cfg D T v → InCode cfg D v →
    DirectionTest cfg (msg cfg D m w p .affineBatch) (γ cfg D m w) (discrepancy cfg D A m T w v)
  kappa : ∀ v, listed cfg D T v → InCode cfg D v →
    Recorded (msg cfg D m w p .kappa : Polys K cfg.L cfg.claims)
      (claimPoly cfg D m T w - truePoly cfg D A m w v)
  first : ∀ v, listed cfg D T v → InCode cfg D v →
    Recorded (msg cfg D m w p .fold₀ : Fold (Line₁ I₂) K cfg.L cfg.dF).discrepancy
      (firstError cfg D A m T w v)
  second : ∀ v, listed cfg D T v → InCode cfg D v →
    Recorded (msg cfg D m w p .fold₁ : Fold I₂ K cfg.L cfg.dF).discrepancy
      (secondError cfg D A m T w v)
  list : ∀ v, listed cfg D T v → v ∈ (msg cfg D m w p .ood : Candidates E cfg.cols cfg.L cfg.dO).list

theorem circle_member (C : Codes cfg D) (tests : OpeningTests cfg D A m T w p)
    (safe : Safe cfg D m w p) (size : cfg.d₁ < Fintype.card (Line₁ I₂))
    {v c} (hv : listed cfg D T v) (hc : mixPoly cfg D (γ cfg D m w) v = D.circle.poly c) :
    InCode cfg D v ∧ primal cfg D m w v = c := by
  have zero (_ : Unit) : batch cfg (γ cfg D m w) (parityVec cfg D v ()) = 0 := by
    have eq := congrArg D.parity hc
    simp only [mixPoly, batch, map_sum, map_smul, C.parityZero] at eq
    exact eq
  have par := separate cfg (safe .affineBatch) (tests.parity v hv) zero
  have h : InCode cfg D v := fun j => C.inverse _ (hv.1 j) (par () j)
  refine ⟨h, circle_injective cfg C size ?_⟩
  unfold primal batch
  rw [map_sum]
  unfold InCode at h
  simp only [map_smul, h]
  exact hc

theorem true_at (v : Tuple cfg E) :
    (truePoly cfg D A m w v).eval (D.e (w .kappa)) =
      dot (primal cfg D m w v) (weights cfg D A m w) := by
  let f : Fin (cfg.claims + 1) → Row cfg → K := Fin.cons A.inactive (forms cfg D A m w)
  have eq : Fin.cons (dot (primal cfg D m w v) A.inactive)
      (fun j => dot (primal cfg D m w v) (forms cfg D A m w j)) =
      (fun i => dot (primal cfg D m w v) (f i)) := by
    ext i
    cases i using Fin.cases <;> simp [f]
  have hw : (fun i => (ofFn (cfg.claims + 1) (fun j => f j i)).eval (D.e (w .kappa))) =
      weights cfg D A m w := by
    funext i
    have e : (fun j => f j i) = Fin.cons (A.inactive i) (fun j => forms cfg D A m w j i) := by
      funext j
      cases j using Fin.cases <;> simp [f]
    rw [e]
    rfl
  unfold truePoly combined
  rw [eq, collect, hw]

theorem bindClaims (C : Codes cfg D) (tests : OpeningTests cfg D A m T w p)
    (fin : FinalTests cfg D A m T w p) (safe : Safe cfg D m w p) (acc : Accept cfg D A m T w)
    {v} (hv : listed cfg D T v) (code : InCode cfg D v)
    (b : Backwards cfg D m T w (support cfg D m T w) (primal cfg D m w v)) :
    ∀ i j, discrepancy cfg D A m T w v i j = 0 := by
  have last := (lastPair cfg D A m T w p fin safe acc).1
  rw [← b.final] at last
  have h₂ := fold_binding C.four (safe .fold₁) (tests.second v hv code) last
  rw [acc.second] at h₂
  have firstReg := tests.first v hv code
  unfold firstError at firstReg
  have h₁ := fold_binding (s := T.first.val) (a := α cfg D m w) (u := primal cfg D m w v)
    (w := weights cfg D A m w) C.four (safe .fold₀) firstReg h₂
  rw [acc.first, ← true_at] at h₁
  have h := sub_eq_zero.mp (keep (safe .kappa) (tests.kappa v hv code)
    (by rw [eval_sub]; exact sub_eq_zero.mpr h₁))
  have coeff := injective_ofFn (cfg.claims + 1) h
  apply separate cfg (safe .affineBatch) (tests.values v hv code)
  intro i
  have eq := congrFun coeff i.succ
  simp only [Fin.cons_succ, primal, dot_batch] at eq
  unfold discrepancy batch
  simp only [smul_sub, sum_sub_distrib]
  unfold batch at eq
  exact sub_eq_zero.mpr eq

/-- The `k` endpoint functionals, after multiplying by the common
denominator, evaluate the rational-coordinate polynomial. -/
def Pins (v : Tuple cfg E) :=
  ∀ j (i : Fin cfg.k), (v j).eval (points cfg D m w i) =
    (1 + points cfg D m w i ^ 2) ^ (cfg.dO / 2) * T.answers (slot cfg i) j

theorem uniquePin (tests : OpeningTests cfg D A m T w p) (safe : Safe cfg D m w p)
    {u v} (hu : listed cfg D T u) (hv : listed cfg D T v) (a : Pins cfg D m T w u)
    (b : Pins cfg D m T w v) : u = v := by
  by_contra ne
  exact safe .ood ⟨u, tests.list u hu, v, tests.list v hv, ne,
    fun i j => (a j i).trans (b j i).symm⟩

#print axioms separate
#print axioms circle_injective
#print axioms circle_member
#print axioms true_at
#print axioms bindClaims
#print axioms uniquePin

end StarkGen.IOP
