import StarkGen.OOD
import StarkGen.V2Batching

/-!
# Layer 3 at the V2 configuration

Each theorem has exactly the statement of the V2 theorem in `Sound/OOD.lean`,
`Sound/Opening.lean` or `Sound/ListCaps.lean` and is proved from the
parametric theorem of `StarkGen/OOD.lean`. The three V2 draws form a `Triple`;
the parametric theorem uses `Fin 3 → A`, and `transport` along the evident
equivalence identifies the two probabilities.
-/

open Polynomial Finset
open scoped Classical
open V2.Sound

noncomputable section
namespace StarkGen.V2

section OODFile
variable {K J Ω : Type} [Field K] [Fintype Ω]

theorem simultaneous (list : Finset (J → K[X])) {d : ℕ}
    (deg : ∀ u ∈ list, ∀ j, (u j).natDegree ≤ d)
    (X Y Z : Ω → Option K) {c : ℚ} (hc : 0 ≤ c)
    (ax : ∀ x, prob {w | X w = some x} ≤ c)
    (ay : ∀ y, prob {w | Y w = some y} ≤ c)
    (az : ∀ z, prob {w | Z w = some z} ≤ c)
    (ind : ∀ x y z, prob {w | X w = some x ∧ Y w = some y ∧ Z w = some z} =
      prob {w | X w = some x} * prob {w | Y w = some y} * prob {w | Z w = some z})
    (E : Finset Ω) (hit : ∀ w ∈ E, ∃ u ∈ list, ∃ v ∈ list, u ≠ v ∧
      ∃ x y z, X w = some x ∧ Y w = some y ∧ Z w = some z ∧
        agree u v x ∧ agree u v y ∧ agree u v z) :
    prob E ≤ list.card.choose 2 * (d * c)^3 := by
  refine StarkGen.simultaneous (k := 3) list deg ![X, Y, Z] hc ?_ E ?_
  · intro x
    have e : ∀ w, (∀ i, (![X, Y, Z] : Fin 3 → Ω → Option K) i w = some (x i)) ↔
        (X w = some (x 0) ∧ Y w = some (x 1) ∧ Z w = some (x 2)) := by
      intro w
      constructor
      · intro h
        exact ⟨h 0, h 1, h 2⟩
      · rintro ⟨h0,h1,h2⟩ i
        fin_cases i
        · exact h0
        · exact h1
        · exact h2
    simp only [e]
    rw [ind, show c^3 = c * c * c by ring]
    exact mul_le_mul (mul_le_mul (ax _) (ay _) (by unfold prob; positivity) hc) (az _)
      (by unfold prob; positivity) (mul_nonneg hc hc)
  · intro w hw
    obtain ⟨u,hu,v,hv,ne,x,y,z,hx,hy,hz,h1,h2,h3⟩ := hit w hw
    refine ⟨u,hu,v,hv,ne,![x,y,z],?_,?_⟩
    · intro i
      fin_cases i
      · exact hx
      · exact hy
      · exact hz
    · intro i
      fin_cases i
      · exact h1
      · exact h2
      · exact h3

theorem ood469 (list : Finset (J → K[X])) (cap : list.card ≤ 469)
    (deg : ∀ u ∈ list, ∀ j, (u j).natDegree ≤ 1024)
    (X Y Z : Ω → Option K) {c : ℚ} (hc : 0 ≤ c)
    (ax : ∀ x, prob {w | X w = some x} ≤ c)
    (ay : ∀ y, prob {w | Y w = some y} ≤ c)
    (az : ∀ z, prob {w | Z w = some z} ≤ c)
    (ind : ∀ x y z, prob {w | X w = some x ∧ Y w = some y ∧ Z w = some z} =
      prob {w | X w = some x} * prob {w | Y w = some y} * prob {w | Z w = some z})
    (E : Finset Ω) (hit : ∀ w ∈ E, ∃ u ∈ list, ∃ v ∈ list, u ≠ v ∧
      ∃ x y z, X w = some x ∧ Y w = some y ∧ Z w = some z ∧
        agree u v x ∧ agree u v y ∧ agree u v z) :
    prob E ≤ 109746 * (1024 * c)^3 := by
  have h := simultaneous list deg X Y Z hc ax ay az ind E hit
  have size : (list.card.choose 2 : ℚ) ≤ (469 : ℕ).choose 2 := by
    exact_mod_cast Nat.choose_le_choose 2 cap
  rw [pair_count] at size
  push_cast at h size
  exact h.trans (mul_le_mul_of_nonneg_right size (by positivity))

end OODFile

example : type_of% @V2.Sound.simultaneous = type_of% @simultaneous := rfl
example : type_of% @V2.Sound.ood469 = type_of% @ood469 := rfl

section OpeningFile
variable {A K : Type} [Fintype A] [Nonempty A] [Field K]

/-- The V2 candidate lists are the parametric lists with 30 columns, cap 469
and degree 1024. -/
def candOfV2 (t : V2.Sound.Candidates K) : StarkGen.Candidates K 30 469 1024 :=
  ⟨t.list, t.cap, t.deg⟩

/-- Three coordinates as a function on `Fin 3`. -/
def tripleEquiv (A : Type) : (Fin 3 → A) ≃ Triple A where
  toFun w := (w 0, w 1, w 2)
  invFun t := ![t.1, t.2.1, t.2.2]
  left_inv w := by
    funext i
    fin_cases i <;> rfl
  right_inv _ := rfl

theorem triple_bound (t : V2.Sound.Candidates K) (z : A → K) (inj : Function.Injective z)
    (h : 1 / (Fintype.card A : ℚ) ≤ accepted) :
    prob (event (V2.Sound.ambiguous t z)) ≤ 109746 * (1024 * accepted)^3 := by
  rw [← transport (tripleEquiv A) (V2.Sound.ambiguous t z)]
  have b := points_bound (k := 3) (candOfV2 t) z inj accepted_bound.1 h
  rw [pair_count] at b
  push_cast at b
  refine le_trans (prob_mono ?_) b
  intro w hw
  obtain ⟨u,hu,v,hv,ne,h1,h2,h3⟩ := occurs.mp hw
  refine occurs.mpr ⟨u,hu,v,hv,ne,?_⟩
  intro i
  fin_cases i
  · exact h1
  · exact h2
  · exact h3

end OpeningFile

example : type_of% @V2.Sound.triple_bound = type_of% @triple_bound := rfl

section ListCapsFile
variable {I J K : Type} [Fintype I] [Field K] {n d T L : ℕ}

theorem circle_candidates (x : Circle → K) (inj : Function.Injective x)
    (W : Circle → Fin 30 → K) :
    ∃ t : V2.Sound.Candidates K, ↑t.list = matching x W 1024 101951 := by
  obtain ⟨t, eq⟩ := StarkGen.circle_candidates (cfg := v2) v2_wf circle_card x inj W
  exact ⟨⟨t.list, t.cap, t.deg⟩, eq⟩

end ListCapsFile

example : type_of% @V2.Sound.circle_candidates = type_of% @circle_candidates := rfl

/-- The out-of-domain charge of the V2 configuration is the V2 row cost. -/
theorem ood_charge {K A : Type} [Field K] [Fintype A] [Nonempty A]
    (t : V2.Sound.Candidates K) (z : A → K) (inj : Function.Injective z) (h : 1 / (Fintype.card A : ℚ) ≤ accepted) :
    prob (event (StarkGen.ambiguous (k := 3) (candOfV2 t) z)) ≤ cost .ood :=
  (StarkGen.ood_charge v2 (candOfV2 t) z inj accepted_bound.1 h).trans_eq (v2_rowCost .ood)

#print axioms simultaneous
#print axioms ood469
#print axioms triple_bound
#print axioms circle_candidates
#print axioms ood_charge

end StarkGen.V2
