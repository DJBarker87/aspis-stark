import StarkGen.Batching

/-!
# Layer 2 at the V2 configuration

Each theorem has exactly the statement of the V2 theorem in `Sound/Query.lean`
or `Sound/Opening.lean` and is proved from the parametric theorem of
`StarkGen/Batching.lean`. The V2 proximity proposition enters only through
`prox_of_row`. The `example`s check the statements against the compiled V2
modules.
-/

open Polynomial Finset
open scoped Classical
open V2.Sound

noncomputable section
namespace StarkGen.V2

section QueryFile
variable {Ω K I : Type} [Fintype Ω]
variable [Field K]

theorem correlated [Fintype K] [Fintype I] [Nonempty Ω]
    (bch25_theorem_4_6 : BCH25_Theorem_4_6 K)
    {n d T D cap : ℕ} (row : Row n d T D cap) (order : Nat.card K = (2^31-1)^10)
    (length : Fintype.card I = n) (x : I → K) (inj : Function.Injective x)
    {P : Type} [Fintype P] {past : Ω → P} {z : Ω → K} {b : ℚ} (hb : 0 ≤ b)
    (law : Fresh past z b) (words : P → Fin (D+1) → I → K) :
    prob {w ∈ (univ : Finset Ω) | ¬ lifts x d T (words (past w)) (z w)} ≤ cap * b :=
  StarkGen.correlated (prox_of_row bch25_theorem_4_6 order row) length x inj hb law words

theorem affine (x : Circle → K) (A : Finset Circle) (ha : 101951 ≤ A.card)
    (W : Circle → K) (U : Fin 29 → Circle → K) (g : Fin 29 → K)
    (batch : Circle → K) (eq : ∀ i, batch i = W i + ∑ j, g j * U j i)
    (line : Fin 29 → Fin 2 → Circle → K)
    (dir : ∀ j, line j 1 = U j) (at_g : ∀ j, mix (line j) (g j) = batch)
    (good : ∀ j, lifts x 1024 101951 (line j) (g j))
    (hb : fits x 1024 A batch) :
    fits x 1024 A W ∧ ∀ j, fits x 1024 A (U j) :=
  StarkGen.affine x A ha W U g batch eq line dir at_g good hb

end QueryFile

example : type_of% @V2.Sound.correlated = type_of% @correlated := rfl
example : type_of% @V2.Sound.affine = type_of% @affine := rfl

section OpeningFile
variable {K : Type} [Field K]

/-- The V2 batch is the parametric batch of 29 free columns, 469 candidates,
on the circle domain. -/
def batchOfV2 (t : V2.Sound.Batch K) : StarkGen.Batch K 29 469 Circle := ⟨t.line, t.checks⟩

theorem circle_card : Fintype.card Circle = 8388608 := by
  simp only [Circle, Line₁, Line₂, Fintype.card_prod, Fintype.card_fin]

theorem batch_bound [Fintype K] (bch25_theorem_4_6 : BCH25_Theorem_4_6 K)
    (order : Nat.card K = (2^31-1)^10) (x : Nodes K) (t : V2.Sound.Batch K)
    (h : 1 / (Fintype.card K : ℚ) ≤ atom^2) :
    prob (event fun w => V2.Sound.exceptional x t w ∨ V2.Sound.projected t w) ≤
      cost .affineBatch :=
  (affine_charge v2 (prox_of_row bch25_theorem_4_6 order Row.circle) circle_card x.x x.ix
    (batchOfV2 t) (sq_nonneg atom) h).trans_eq (v2_rowCost .affineBatch)

end OpeningFile

example : type_of% @V2.Sound.batch_bound = type_of% @batch_bound := rfl

#print axioms correlated
#print axioms affine
#print axioms batch_bound

end StarkGen.V2
