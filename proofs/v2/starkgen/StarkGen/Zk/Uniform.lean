import Compat.PMFUniform
import Mathlib.Probability.ProbabilityMassFunction.Monad
import Mathlib.Algebra.Group.Equiv.Basic
import Mathlib.Tactic.Abel

/-! Finite uniform reindexing for a fixed verifier tape. The first two
proofs are from Priv.P16.SimOracle, without the payment imports. -/
noncomputable section
namespace StarkGen.Zk
open V2.ZK
set_option autoImplicit false

theorem bind_uniform_equiv {A B V : Type} [Fintype A] [Fintype B] [Nonempty A] [Nonempty B]
    (e : A ≃ B) (f : B → PMF V) :
    (uniformOfFintype A).bind (fun a => f (e a)) = (uniformOfFintype B).bind f := by
  ext v
  simp only [PMF.bind_apply, tsum_fintype, uniformOfFintype_apply, Fintype.card_congr e]
  exact Fintype.sum_equiv e _ _ (fun _ => rfl)

theorem uniform_prod_bind {A B V : Type} [Fintype A] [Fintype B] [Nonempty A] [Nonempty B]
    (f : A × B → PMF V) :
    (uniformOfFintype A).bind (fun a => (uniformOfFintype B).bind (fun b => f (a, b))) =
      (uniformOfFintype (A × B)).bind f := by
  ext v
  simp only [PMF.bind_apply, tsum_fintype, uniformOfFintype_apply, Fintype.card_prod, Nat.cast_mul,
    Fintype.sum_prod_type]
  rw [ENNReal.mul_inv (Or.inl (Nat.cast_ne_zero.mpr Fintype.card_ne_zero))
    (Or.inl (ENNReal.natCast_ne_top _))]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b _
  rw [mul_assoc]

variable {P A Y : Type} [AddCommGroup P] [AddCommGroup A]
    [Fintype P]

/-- Reindex the independent draw by a preimage of the offset, as in
V2Model.B3.Rank.translate. The continuation may inspect the whole joint image. -/
theorem translate (L : P →+ A) (onto : Function.Surjective L)
    (a : A) (f : A → PMF Y) :
    (uniformOfFintype P).bind (fun p => f (L p + a)) =
      (uniformOfFintype P).bind (fun p => f (L p)) := by
  obtain ⟨p, rfl⟩ := onto a
  simp_rw [← map_add]
  exact bind_uniform_equiv (Equiv.addRight p) (fun x => f (L x))

/-- Full row rank gives a joint uniform law, also for a fixed active offset. -/
theorem fullRank [Fintype A] (L : P →+ A) (onto : Function.Surjective L)
    (a : A) (f : A → PMF Y) :
    (uniformOfFintype P).bind (fun p => f (L p + a)) =
      (uniformOfFintype A).bind f := by
  rw [translate L onto]
  have h := PMF.bind_comm (uniformOfFintype P) (uniformOfFintype A)
    (fun p b => f (L p + b))
  have left (p : P) : (uniformOfFintype A).bind (fun b => f (L p + b)) =
      (uniformOfFintype A).bind f :=
    bind_uniform_equiv (Equiv.addLeft (L p)) f
  simp_rw [left, translate L onto, PMF.bind_const] at h
  exact h.symm

#print axioms fullRank
end StarkGen.Zk
