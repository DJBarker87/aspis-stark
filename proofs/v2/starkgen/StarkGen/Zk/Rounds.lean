import StarkGen.Zk.Uniform
import Mathlib.Tactic.Ring

/-! Additive masks, in initial-sum and positive-degree coordinates. -/
noncomputable section
namespace StarkGen.Zk
open V2.ZK
open scoped Classical
set_option autoImplicit false

variable {F I J Y : Type} [Field F] [Fintype I] [Fintype J]

/-- One constant per round, and all the positive coefficients. -/
abbrev Masks (F I J : Type) := (I → F) × (I → J → F)
abbrev Rounds (F I J : Type) := F × (I → J → F)

/-- c is the half-cube size and b i is the size of the suffix cube. -/
def roundMap (c : F) (b : I → F) : Masks F I J →+ Rounds F I J where
  toFun p := (c * (2 * (∑ i, p.1 i) + ∑ i, ∑ j, p.2 i j),
    fun i j => b i * p.2 i j)
  map_zero' := by simp; rfl
  map_add' p q := by
    apply Prod.ext
    · simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, Finset.sum_add_distrib]
      ring
    · funext i j
      exact mul_add _ _ _

theorem roundOnto (i₀ : I) {c : F} {b : I → F} (hc : c ≠ 0)
    (hb : ∀ i, b i ≠ 0) (two : (2 : F) ≠ 0) :
    Function.Surjective (roundMap (J := J) c b) := by
  rintro ⟨s, y⟩
  let p := fun i j => y i j / b i
  let k := (s / c - ∑ i, ∑ j, p i j) / 2
  refine ⟨(fun i => if i = i₀ then k else 0, p), ?_⟩
  apply Prod.ext
  · change c * (2 * (∑ i, if i = i₀ then k else 0) + ∑ i, ∑ j, p i j) = s
    rw [Finset.sum_ite_eq' _ i₀, ite_eq_left (Finset.mem_univ _)]
    unfold k
    rw [mul_div_cancel₀ _ two, sub_add_cancel, mul_div_cancel₀ _ hc]
  · funext i j
    exact mul_div_cancel₀ _ (hb i)

/-- Conditional on all ordinary columns, any fixed positive-degree
offset leaves the initial sum and all adjusted coefficients uniform. -/
theorem roundUniform [Fintype F] (i₀ : I) {c : F} {b : I → F} (hc : c ≠ 0)
    (hb : ∀ i, b i ≠ 0) (two : (2 : F) ≠ 0)
    (offset : I → J → F) (f : Rounds F I J → PMF Y) :
    (uniformOfFintype (Masks F I J)).bind
      (fun p => f (roundMap c b p + (0, offset))) =
    (uniformOfFintype (Rounds F I J)).bind f :=
  fullRank _ (roundOnto i₀ hc hb two) _ _

/-- At any running claim, replace the linear coefficient by the constant.
The other entries are coefficients of degrees two through d. -/
def wire (claim : F) (two : (2 : F) ≠ 0) : F × (J → F) ≃ F × (J → F) where
  toFun p := ((claim - p.1 - ∑ j, p.2 j) / 2, p.2)
  invFun p := (claim - 2 * p.1 - ∑ j, p.2 j, p.2)
  left_inv p := by
    refine Prod.ext ?_ rfl
    dsimp
    rw [mul_div_cancel₀ _ two]
    ring
  right_inv p := by
    refine Prod.ext ?_ rfl
    dsimp
    apply (div_eq_iff two).2
    ring

theorem wireUniform [Fintype F] (claim : F) (two : (2 : F) ≠ 0)
    (f : F × (J → F) → PMF Y) :
    (uniformOfFintype (F × (J → F))).bind (fun p => f (wire claim two p)) =
      (uniformOfFintype (F × (J → F))).bind f :=
  bind_uniform_equiv _ _

#print axioms roundUniform
#print axioms wireUniform
end StarkGen.Zk
