import StarkGen.Transcript
import StarkGen.V2Sumcheck
import StarkGen.V2OOD
import StarkGen.V2Folds
import StarkGen.V2Final
import Sound.Failure

/-!
# Layer 6a at the V2 configuration

`Sound/Transcript.lean`'s `local_bound` and `transcript_rows`, and
`Sound/Failure.lean`'s `transcript`, restated with their exact V2 statements.
Every row of `local_bound` is proved from a parametric charge of layers 1 to 5
at the configuration `v2` (through the V2 restatements of those layers), and
`R` is `ErrorBound v2`. The V2 stage table keeps its own message and coin
types (`Triple`, `Coeff K`, `Sample`); it agrees with `stage v2` up to these
isomorphic types, and each row is transported by the restatement lemmas.
-/

open Polynomial Finset
open scoped Classical
open V2.Sound

noncomputable section
namespace StarkGen.V2

variable {E K : Type} [Field E] [Fintype E] [Field K] [Fintype K]
  (m : Finset E) [Nonempty (Outside m)] (z : E → K) (x : V2.Sound.Nodes K)

theorem local_bound (bch25_theorem_4_6 : BCH25_Theorem_4_6 K)
    (hf : Nat.card E = (2^31-1)^5) (hg : Nat.card K = (2^31-1)^10)
    (hm : m.card = 2^31-1) (inj : Function.Injective z)
    (i : Test) (t : (V2.Sound.stage m z x i).message) :
    prob (event ((V2.Sound.stage m z x i).bad t)) ≤ cost i := by
  have a := field_atom hf
  have b := extension_atom hg hf
  cases i <;> dsimp only [V2.Sound.stage] at t ⊢
  · exact copy_row hf t
  · exact (theta_charge v2 t atom_nonneg a).trans_eq (v2_rowCost .theta)
  · exact (equality_charge v2 id Function.injective_id atom_nonneg a t).trans_eq
      (v2_rowCost .equality)
  · exact (mu_charge v2 t atom_nonneg a).trans_eq (v2_rowCost .mu)
  · exact (eta_charge v2 t atom_nonneg a).trans_eq (v2_rowCost .eta)
  · exact masked_charge t a
  · exact triple_bound t Subtype.val Subtype.val_injective (outside_atom m hm hf)
  · exact batch_bound bch25_theorem_4_6 hg x t b
  · exact (kappa_charge v2 t z inj atom_nonneg a).trans_eq (v2_rowCost .kappa)
  · exact fold₀_charge bch25_theorem_4_6 hg x.y x.iy t b
  · exact (fold_bound bch25_theorem_4_6 hg Row.second (Fintype.card_fin _) x.z x.iz t b).trans_eq
      (v2_rowCost .fold₁).symm
  · exact sample_bound line₁_card t
  · exact residual_row hf z inj t
  · exact finalBatch_row hf z inj t
  · exact finalRounds_row hf z inj t

example : type_of% @V2.Sound.local_bound = type_of% @local_bound := rfl

theorem transcript_rows (bch25_theorem_4_6 : BCH25_Theorem_4_6 K)
    (hf : Nat.card E = (2^31-1)^5) (hg : Nat.card K = (2^31-1)^10)
    (hm : m.card = 2^31-1) (inj : Function.Injective z)
    (p : Strategy (V2.Sound.stage m z x)) (i : Test) :
    prob (rowEvent (V2.Sound.stage m z x) p i) ≤ cost i :=
  StarkGen.integrate _ cost p i (StarkGen.V2.local_bound m z x bch25_theorem_4_6 hf hg hm inj i)

example : type_of% @V2.Sound.transcript_rows = type_of% @transcript_rows := rfl

theorem transcript (p : Strategy (V2.Sound.stage m z x)) (bch25_theorem_4_6 : BCH25_Theorem_4_6 K)
    (hf : Nat.card E = (2^31-1)^5) (hg : Nat.card K = (2^31-1)^10)
    (hm : m.card = 2^31-1) (inj : Function.Injective z) :
    prob (V2.Sound.failure m z x p) ≤ R ∧ R < unit133 := by
  refine ⟨(prob_mono (V2.Sound.accounted m z x p)).trans ?_, v2_errorBound ▸ v2_errorBound_lt⟩
  rw [← v2_errorBound]
  refine (StarkGen.one_submission _ v2.rowCost fun i => ?_)
  rw [v2_rowCost]
  exact StarkGen.V2.transcript_rows m z x bch25_theorem_4_6 hf hg hm inj p i

example : type_of% @V2.Sound.transcript = type_of% @transcript := rfl

#print axioms local_bound
#print axioms transcript_rows
#print axioms transcript

end StarkGen.V2
