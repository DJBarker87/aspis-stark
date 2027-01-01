import Sound.ListCaps
import StarkGen.Config

/-!
# Layer 3: out-of-domain sampling, for any configuration

Model theorems. Two distinct candidate tuples of degree at most `d` agree at
`k` sampled points with probability at most `(d·c)^k` when each joint outcome
of the `k` draws has mass at most `c^k`; a union over the `C(L,2)` pairs of a
list of at most `L` candidates gives the out-of-domain charge. The candidate
list is the full Johnson list of the received word, whose size is bounded by
`L` under `Config.WF.list₀`. This generalises `V2.Sound.simultaneous`,
`ood469`, `triple_bound` and `circle_candidates` from three points, 30
columns, `L = 469` and degree 1024.
-/

open Polynomial Finset
open scoped Classical
open V2.Sound

noncomputable section
namespace StarkGen

variable {Ω J K : Type} [Fintype Ω] [Field K]

/-- `k` draws (each may be exhausted, `none`) with a joint atom `c^k`. -/
theorem simultaneous {k d : ℕ} (list : Finset (J → K[X]))
    (deg : ∀ u ∈ list, ∀ j, (u j).natDegree ≤ d)
    (S : Fin k → Ω → Option K) {c : ℚ} (hc : 0 ≤ c)
    (joint : ∀ x : Fin k → K, prob {w | ∀ i, S i w = some (x i)} ≤ c^k)
    (E : Finset Ω) (hit : ∀ w ∈ E, ∃ u ∈ list, ∃ v ∈ list, u ≠ v ∧
      ∃ x : Fin k → K, (∀ i, S i w = some (x i)) ∧ ∀ i, agree u v (x i)) :
    prob E ≤ list.card.choose 2 * (d * c)^k := by
  let D : Finset (J → K[X]) → Finset Ω := fun pair =>
    {w | ∃ x : Fin k → K, (∀ i, S i w = some (x i)) ∧
      ∀ u ∈ pair, ∀ v ∈ pair, ∀ i, agree u v (x i)}
  rw [← card_powersetCard]
  apply charge _ D
  · intro w hw
    obtain ⟨u,hu,v,hv,hne,x,hx,hag⟩ := hit w hw
    have sub : ({u,v} : Finset _) ⊆ list := by
      intro t ht
      simp only [mem_insert, mem_singleton] at ht
      rcases ht with rfl|rfl <;> assumption
    refine ⟨{u,v}, mem_powersetCard.mpr ⟨sub, by simp [hne]⟩,
      mem_filter.mpr ⟨mem_univ _,x,hx,?_⟩⟩
    intro a ha b hb i
    simp only [mem_insert, mem_singleton] at ha hb
    rcases ha with rfl|rfl <;> rcases hb with rfl|rfl
    · exact fun _ => rfl
    · exact hag i
    · exact fun j => (hag i j).symm
    · exact fun _ => rfl
  intro pair hp
  obtain ⟨sub, size⟩ := mem_powersetCard.mp hp
  obtain ⟨u,v,ne,rfl⟩ := card_eq_two.mp size
  have hu : u ∈ ({u,v} : Finset _) := by simp
  have hv : v ∈ ({u,v} : Finset _) := by simp
  obtain ⟨s,hs,h⟩ := agreement_roots ne (deg u (sub hu)) (deg v (sub hv))
  let T := Fintype.piFinset fun _ : Fin k => s
  let B : (Fin k → K) → Finset Ω := fun x => {w | ∀ i, S i w = some (x i)}
  have ht : T.card ≤ d^k := by
    simp only [T, Fintype.card_piFinset, prod_const, card_univ, Fintype.card_fin]
    exact Nat.pow_le_pow_left hs k
  rw [mul_pow, ← Nat.cast_pow]
  apply le_trans _ (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ht) (pow_nonneg hc k))
  apply charge T B
  · intro w hw
    obtain ⟨x,hx,he⟩ := (mem_filter.mp hw).2
    exact ⟨x, Fintype.mem_piFinset.mpr fun i => h _ (he u hu v hv i),
      mem_filter.mpr ⟨mem_univ _,hx⟩⟩
  · intro x _
    exact joint x

/-- The out-of-domain charge for a list of at most `L` candidates of degree
at most `dO`. -/
theorem ood_bound {k L dO : ℕ} (list : Finset (J → K[X])) (cap : list.card ≤ L)
    (deg : ∀ u ∈ list, ∀ j, (u j).natDegree ≤ dO)
    (S : Fin k → Ω → Option K) {c : ℚ} (hc : 0 ≤ c)
    (joint : ∀ x : Fin k → K, prob {w | ∀ i, S i w = some (x i)} ≤ c^k)
    (E : Finset Ω) (hit : ∀ w ∈ E, ∃ u ∈ list, ∃ v ∈ list, u ≠ v ∧
      ∃ x : Fin k → K, (∀ i, S i w = some (x i)) ∧ ∀ i, agree u v (x i)) :
    prob E ≤ L.choose 2 * (dO * c)^k :=
  (simultaneous list deg S hc joint E hit).trans
    (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.choose_le_choose 2 cap) (by positivity))

/-- A list of at most `L` tuples of `cols` polynomials of degree at most `dO`. -/
structure Candidates (K : Type) [Field K] (cols L dO : ℕ) where
  list : Finset (Fin cols → K[X])
  cap : list.card ≤ L
  deg : ∀ u ∈ list, ∀ j, (u j).natDegree ≤ dO

variable {A : Type} {cols L dO k : ℕ}

def ambiguous (t : Candidates K cols L dO) (z : A → K) (w : Fin k → A) : Prop :=
  ∃ u ∈ t.list, ∃ v ∈ t.list, u ≠ v ∧ ∀ i, agree u v (z (w i))

/-- `k` independent uniform draws from `A`, embedded injectively. -/
theorem points_bound [Fintype A] [Nonempty A] (t : Candidates K cols L dO) (z : A → K)
    (inj : Function.Injective z) {c : ℚ} (hc : 0 ≤ c) (h : 1 / (Fintype.card A : ℚ) ≤ c) :
    prob (event (ambiguous (k := k) t z)) ≤ L.choose 2 * (dO * c)^k := by
  refine ood_bound t.list t.cap t.deg (fun i w => some (z (w i))) hc ?_ _ ?_
  · intro x
    have size : ({w : Fin k → A | ∀ i, some (z (w i)) = some (x i)} : Finset _).card ≤ 1 := by
      apply Finset.card_le_one.mpr
      intro u hu v hv
      funext i
      have a := (mem_filter.mp hu).2 i
      have b := (mem_filter.mp hv).2 i
      exact inj (Option.some_injective _ (a.trans b.symm))
    unfold prob
    rw [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]
    have size' : ((({w : Fin k → A | ∀ i, some (z (w i)) = some (x i)} : Finset _).card : ℚ)) ≤ 1 := by
      exact_mod_cast size
    apply le_trans (div_le_div_of_nonneg_right size' (by positivity))
    rw [← one_div_pow]
    exact pow_le_pow_left₀ (by positivity) h k
  · intro w hw
    obtain ⟨u,hu,v,hv,ne,he⟩ := occurs.mp hw
    exact ⟨u,hu,v,hv,ne,fun i => z (w i),fun _ => rfl,he⟩

/-- The out-of-domain charge of the configuration. -/
theorem ood_charge [Fintype A] [Nonempty A] (cfg : Config)
    (t : Candidates K cfg.cols cfg.L cfg.dO) (z : A → K) (inj : Function.Injective z)
    (hc : 0 ≤ cfg.c) (h : 1 / (Fintype.card A : ℚ) ≤ cfg.c) :
    prob (event (ambiguous (k := cfg.k) t z)) ≤ cfg.rowCost .ood :=
  points_bound t z inj hc h

/-- The candidate list of a received word on `N` nodes is the full Johnson
list; it has at most `L` members under the list condition. -/
theorem candidates {I : Type} [Fintype I] {T : ℕ} (x : I → K) (inj : Function.Injective x)
    (W : I → Fin cols → K) (hd : dO ≤ T) (strict : Fintype.card I * dO < T^2)
    (cap : Fintype.card I * (T - dO) / (T^2 - Fintype.card I * dO) ≤ L) :
    ∃ t : Candidates K cols L dO, ↑t.list = matching x W dO T := by
  obtain ⟨s,eq,hs⟩ := full_list x inj W hd strict
  have deg (u) (hu : u ∈ s) := (show u ∈ matching x W dO T from eq ▸
    (show u ∈ (↑s : Set _) from hu)).1
  exact ⟨⟨s,hs.trans cap,deg⟩,eq⟩

/-- The circle-code candidate list of the configuration. -/
theorem circle_candidates {I : Type} [Fintype I] {cfg : Config} (wf : cfg.WF)
    (card : Fintype.card I = cfg.N₀) (x : I → K) (inj : Function.Injective x)
    (W : I → Fin cfg.cols → K) :
    ∃ t : Candidates K cfg.cols cfg.L cfg.dO, ↑t.list = matching x W cfg.dO cfg.T₀ := by
  obtain ⟨hd, strict, cap⟩ := wf.list₀
  exact candidates x inj W hd (card ▸ strict) (card ▸ cap)

#print axioms simultaneous
#print axioms ood_bound
#print axioms points_bound
#print axioms ood_charge
#print axioms candidates
#print axioms circle_candidates

end StarkGen
