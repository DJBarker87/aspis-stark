import StarkGen.Config
import Sound.QueryBinding

/-!
# Layer 5: final sumcheck, query residuals and the copy test, for any configuration

Model theorems. The final sumcheck has `f` rounds with quadratic round
polynomials and one table, charged `2·f·a` through `sequence_bound`. The two
query residual polynomials have degree `q - 1` in the residual challenge,
charged `2·(q-1)·a`; the final batch is one linear test, charged `a`. The copy
test combines `L` pairs of independent trials; each trial conceals either a
product of `links` differences of degree `dLink` or a numerator/denominator
test of degree `4·links`, giving the charge `L·(copyDeg·a)²`.

The deterministic step `chain_start` of `Sound/QueryBinding.lean` is already
parametric in the number of rounds and is reused unchanged.
-/

open Polynomial Finset
open scoped Classical
open V2.Sound

noncomputable section
namespace StarkGen

variable {E K : Type} [Fintype E] [Field K]

/-! ## Final sumcheck -/

theorem finalRounds_charge {A : Type} [Fintype A] [Nonempty A] (cfg : Config)
    (z : A → K) (inj : Function.Injective z) (ha : 0 ≤ cfg.a)
    (h : 1 / (Fintype.card A : ℚ) ≤ cfg.a) (t : Sequence A K cfg.f 1 2) :
    prob (event (erased z t)) ≤ cfg.rowCost .finalRounds :=
  (sequence_bound z inj ha h t).trans_eq (by simp only [Config.rowCost]; push_cast; ring)

theorem residual_charge (cfg : Config) (t : Polys K 2 (cfg.q - 1)) (z : E → K)
    (inj : Function.Injective z) (ha : 0 ≤ cfg.a) (h : 1 / (Fintype.card E : ℚ) ≤ cfg.a) :
    prob (event fun w => cancel t (z w)) ≤ cfg.rowCost .residual :=
  (cancels t ha z inj h).trans_eq (by simp only [Config.rowCost]; push_cast; ring)

theorem finalBatch_charge (cfg : Config) (t : Polys K 1 1) (z : E → K)
    (inj : Function.Injective z) (ha : 0 ≤ cfg.a) (h : 1 / (Fintype.card E : ℚ) ≤ cfg.a) :
    prob (event fun w => cancel t (z w)) ≤ cfg.rowCost .finalBatch :=
  (cancels t ha z inj h).trans_eq (by simp only [Config.rowCost]; push_cast; ring)

/-- The deterministic chain step, reused from V2 (already parametric). -/
theorem chain_start {n : ℕ} {s t : Fin (n+1) → K[X]} {r : Fin (n+1) → K} {a b z : K}
    (hs : IOP.Chain s r a z) (ht : IOP.Chain t r b z)
    (step : ∀ i, (s i).eval (r i) = (t i).eval (r i) → s i = t i) : a = b :=
  IOP.chain_start hs ht step

/-! ## Copy test -/

/-- The first polynomial is the product of up to `links` differences of
degree `dLink`; the second may depend on λ and has degree `4·links`. -/
abbrev CopyTrial (K : Type) [Field K] (d₁ d₂ : ℕ) := Polys K 1 d₁ × (K → Polys K 1 d₂)

def conceal {d₁ d₂ : ℕ} (t : CopyTrial K d₁ d₂) (w : K × K) :=
  cancel t.1 w.1 ∨ cancel (t.2 w.1) w.2

variable [Fintype K]

theorem conceal_bound {d₁ d₂ : ℕ} (t : CopyTrial K d₁ d₂) {a : ℚ} (ha : 0 ≤ a)
    (h : 1 / (Fintype.card K : ℚ) ≤ a) :
    prob (event (conceal t)) ≤ (d₁ + d₂ : ℕ) * a := by
  have p := sections (Equiv.refl (K × K)) (fun _ => event (cancel t.1))
    (fun _ => cancels t.1 ha id Function.injective_id h)
  have q := sections (Equiv.prodComm K K) (fun x => event (cancel (t.2 x)))
    (fun x => cancels (t.2 x) ha id Function.injective_id h)
  apply le_trans _ ((prob_join p q).trans_eq (by push_cast; ring))
  apply prob_mono
  intro w hw
  simp only [mem_union, occurs, Equiv.refl_apply, Equiv.prodComm_apply] at *
  exact hw

abbrev Copies (K : Type) [Field K] (L d₁ d₂ : ℕ) := Fin L → CopyTrial K d₁ d₂ × CopyTrial K d₁ d₂

def both {L d₁ d₂ : ℕ} (t : Copies K L d₁ d₂) (w : (K × K) × K × K) :=
  ∃ j, conceal (t j).1 w.1 ∧ conceal (t j).2 w.2

theorem copies_bound {L d₁ d₂ : ℕ} (t : Copies K L d₁ d₂) {a : ℚ} (ha : 0 ≤ a)
    (h : 1 / (Fintype.card K : ℚ) ≤ a) :
    prob (event (both t)) ≤ L * ((d₁ + d₂ : ℕ) * a)^2 := by
  let D := fun j => event fun w : (K × K) × K × K =>
    conceal (t j).1 w.1 ∧ conceal (t j).2 w.2
  have b (j) : prob (D j) ≤ ((d₁ + d₂ : ℕ) * a)^2 := by
    unfold D
    rw [independent (conceal (t j).1) (conceal (t j).2), sq]
    exact mul_le_mul (conceal_bound _ ha h) (conceal_bound _ ha h)
      (by unfold prob; positivity) (mul_nonneg (Nat.cast_nonneg _) ha)
  have sz : ((univ : Finset (Fin L)).card : ℚ) = L := by simp
  rw [← sz]
  apply charge univ D _ (fun j _ => b j)
  intro w hw
  obtain ⟨j,hj⟩ := occurs.mp hw
  exact ⟨j,mem_univ _,occurs.mpr hj⟩

/-- The copy charge of the configuration. -/
theorem copy_charge (cfg : Config) (t : Copies K cfg.L (cfg.links * cfg.dLink) (4 * cfg.links))
    (ha : 0 ≤ cfg.a) (h : 1 / (Fintype.card K : ℚ) ≤ cfg.a) :
    prob (event (both t)) ≤ cfg.rowCost .copy :=
  copies_bound t ha h

#print axioms finalRounds_charge
#print axioms residual_charge
#print axioms finalBatch_charge
#print axioms chain_start
#print axioms conceal_bound
#print axioms copies_bound
#print axioms copy_charge

end StarkGen
