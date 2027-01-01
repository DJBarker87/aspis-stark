import Sound.Opening
import StarkGen.Config

/-!
# Layer 2: claim batching, for any configuration

Model theorems. The four scalar batching challenges (θ over the constraint
lanes, μ over the helper sums, η over the total, κ over the claim vectors) are
charged by the root bound for the registered discrepancy polynomials. The
affine batch of the `cols - 1` free columns is charged by the exceptional sets
of the circle code and by two linear tests per candidate. The proximity
statement enters as the per-code premise `Prox`; it is BCH+25 Theorem 4.6
(ECCC TR25-169, pp. 28–29), proved in ArkLib, in the form used by
`lean-arklib/BCH/Bridge.lean`.
-/

open Polynomial Finset
open scoped Classical
open V2.Sound

noncomputable section
namespace StarkGen

/-! ## Scalar batching challenges -/

section Scalar
variable {E K : Type} [Field E] [Fintype E] [Field K]

theorem theta_charge (cfg : Config) (t : Polys E cfg.L (cfg.lanes - 1)) (ha : 0 ≤ cfg.a)
    (h : 1 / (Fintype.card E : ℚ) ≤ cfg.a) :
    prob (event (cancel t)) ≤ cfg.rowCost .theta := by
  have c := cancels t ha id Function.injective_id h
  simp only [id] at c
  exact c.trans_eq (by simp only [Config.rowCost])

theorem mu_charge (cfg : Config) (t : Polys E cfg.L cfg.helpers) (ha : 0 ≤ cfg.a)
    (h : 1 / (Fintype.card E : ℚ) ≤ cfg.a) :
    prob (event (cancel t)) ≤ cfg.rowCost .mu := by
  have c := cancels t ha id Function.injective_id h
  simp only [id] at c
  exact c.trans_eq (by simp only [Config.rowCost])

theorem eta_charge (cfg : Config) (t : Polys E cfg.L 1) (ha : 0 ≤ cfg.a)
    (h : 1 / (Fintype.card E : ℚ) ≤ cfg.a) :
    prob (event (cancel t)) ≤ cfg.rowCost .eta := by
  have c := cancels t ha id Function.injective_id h
  simp only [id] at c
  exact c.trans_eq (by simp only [Config.rowCost, Nat.cast_one, one_mul])

omit [Field E] in
/-- κ combines the `openings + k` claim vectors and the inactive value; the
challenge is drawn in `E` and embedded in `K` by `z`. -/
theorem kappa_charge (cfg : Config) (t : Polys K cfg.L cfg.claims) (z : E → K)
    (inj : Function.Injective z) (ha : 0 ≤ cfg.a) (h : 1 / (Fintype.card E : ℚ) ≤ cfg.a) :
    prob (event fun w => cancel t (z w)) ≤ cfg.rowCost .kappa :=
  (cancels t ha z inj h).trans_eq (by simp only [Config.rowCost])

end Scalar

/-! ## Proximity premise -/

section Proximity
variable {K : Type} [Field K] [Fintype K]

/-- BCH+25 Theorem 4.6 for one Reed–Solomon code: for every injective
evaluation map on `n` points and every curve of `D+1` words, at most `cap`
challenges fail to lift interpolation of degree `d` on `T` common points. -/
def Prox (K : Type) [Field K] [Fintype K] (n d T D cap : ℕ) : Prop :=
  ∀ {I : Type} [Fintype I], Fintype.card I = n → ∀ x : I → K, Function.Injective x →
    ∀ u : Fin (D+1) → I → K, ({z | ¬ lifts x d T u z} : Finset K).card ≤ cap

/-- The V2 proposition gives the premise for each of its three rows. -/
theorem prox_of_row (bch : BCH25_Theorem_4_6 K) (order : Nat.card K = (2^31-1)^10)
    {n d T D cap : ℕ} (row : Row n d T D cap) : Prox K n d T D cap :=
  fun hcard x inj u => bch row order hcard x inj u

theorem correlated {Ω I : Type} [Fintype Ω] [Fintype I] [Nonempty Ω]
    {n d T D cap : ℕ} (prox : Prox K n d T D cap)
    (length : Fintype.card I = n) (x : I → K) (inj : Function.Injective x)
    {P : Type} [Fintype P] {past : Ω → P} {z : Ω → K} {b : ℚ} (hb : 0 ≤ b)
    (law : Fresh past z b) (words : P → Fin (D+1) → I → K) :
    prob {w ∈ (univ : Finset Ω) | ¬ lifts x d T (words (past w)) (z w)} ≤ cap * b := by
  apply adaptive hb law (fun i => {t | ¬ lifts x d T (words i) t})
  · exact fun i => prox length x inj (words i)
  · exact fun _ hw => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hw).2⟩

end Proximity

/-! ## Affine batch of `m` free columns -/

section Affine
variable {K I : Type} [Field K] {m L : ℕ}

abbrev Coeff (K : Type) (m : ℕ) := Fin m → K
abbrev Other (K : Type) {m : ℕ} (i : Fin m) := {j // j ≠ i} → K

def rest (i : Fin m) (w : Coeff K m) := ((Equiv.funSplitAt i K) w).2

/-- A free direction chosen before sampling, with a linear test for each
setting of the other coefficients. -/
abbrev Direction (K : Type) [Field K] (m : ℕ) := Σ i : Fin m, Other K i → Polys K 1 1

structure Batch (K : Type) [Field K] (m L : ℕ) (I : Type) where
  line : ∀ i : Fin m, Other K i → Fin 2 → I → K
  checks : Fin 2 × Fin L → Direction K m

def exceptional (x : I → K) (dO T : ℕ) (t : Batch K m L I) (w : Coeff K m) :=
  ∃ i, ¬ lifts x dO T (t.line i (rest i w)) (w i)

def projected (t : Batch K m L I) (w : Coeff K m) :=
  ∃ j, let c := t.checks j
       cancel (c.2 (rest c.1 w)) (w c.1)

theorem batch_bound [Fintype K] [Fintype I] {n dO T cap : ℕ}
    (prox : Prox K n dO T 1 cap) (card : Fintype.card I = n) (x : I → K)
    (inj : Function.Injective x)
    (t : Batch K m L I) {b : ℚ} (hb : 0 ≤ b) (h : 1 / (Fintype.card K : ℚ) ≤ b) :
    prob (event fun w => exceptional x dO T t w ∨ projected t w) ≤ (m * cap + 2 * L) * b := by
  have bi (i : Fin m) := correlated prox card x inj hb
    (independent_draw (Equiv.funSplitAt i K) id id Function.injective_id h) (t.line i)
  have c (q : Direction K m) :
      prob (event fun w : Coeff K m => cancel (q.2 (rest q.1 w)) (w q.1)) ≤ b := by
    have e := sections (Equiv.funSplitAt q.1 K) (fun r => event (cancel (q.2 r)))
      (fun r => cancels (q.2 r) hb id Function.injective_id h)
    refine le_trans ?_ (e.trans_eq (by simp))
    apply prob_mono
    intro w hw
    simp only [occurs] at *
    exact hw
  have ca : prob (event (exceptional x dO T t)) ≤ m * (cap * b) := by
    rw [show (m:ℚ) = (↑(univ : Finset (Fin m)).card : ℚ) by simp]
    apply charge univ _ _ (fun i _ => bi i)
    intro w hw
    obtain ⟨i,hi⟩ := occurs.mp hw
    exact ⟨i,mem_univ _,mem_filter.mpr ⟨mem_univ _,hi⟩⟩
  have cb : prob (event (projected t)) ≤ (2 * L) * b := by
    rw [show (2:ℚ) * L = (↑(univ : Finset (Fin 2 × Fin L)).card : ℚ) by simp]
    apply charge univ _ _ (fun j _ => c (t.checks j))
    intro w hw
    obtain ⟨j,hj⟩ := occurs.mp hw
    exact ⟨j, mem_univ _, occurs.mpr hj⟩
  apply le_trans _ ((prob_join ca cb).trans_eq (by ring))
  exact prob_mono (by intro w; simp)

/-- The affine-batch charge of the configuration, for a batch of the
`cols - 1` free columns on the circle domain of `N₀` points. -/
theorem affine_charge [Fintype K] [Fintype I] (cfg : Config)
    (prox : Prox K cfg.N₀ cfg.dO cfg.T₀ 1 cfg.K₀) (card : Fintype.card I = cfg.N₀)
    (x : I → K) (inj : Function.Injective x) (t : Batch K (cfg.cols - 1) cfg.L I)
    (hb : 0 ≤ cfg.b) (h : 1 / (Fintype.card K : ℚ) ≤ cfg.b) :
    prob (event fun w => exceptional x cfg.dO cfg.T₀ t w ∨ projected t w) ≤
      cfg.rowCost .affineBatch :=
  (batch_bound prox card x inj t hb h).trans_eq (by simp only [Config.rowCost])

/-- Fixing all free coefficients except `j` gives the `j`-th line; outside
the exceptional sets every column and the constant column interpolate on any
set of at least `T` points on which the batch interpolates. -/
theorem affine (x : I → K) {dO T : ℕ} (A : Finset I) (ha : T ≤ A.card)
    (W : I → K) (U : Fin m → I → K) (g : Fin m → K)
    (batch : I → K) (eq : ∀ i, batch i = W i + ∑ j, g j * U j i)
    (line : Fin m → Fin 2 → I → K)
    (dir : ∀ j, line j 1 = U j) (at_g : ∀ j, mix (line j) (g j) = batch)
    (good : ∀ j, lifts x dO T (line j) (g j))
    (hb : fits x dO A batch) :
    fits x dO A W ∧ ∀ j, fits x dO A (U j) := by
  have all : ∀ j, fits x dO A (U j) := fun j =>
    dir j ▸ good j A ha (by rw [at_g]; exact hb) 1
  refine ⟨?_, all⟩
  unfold fits at all
  choose f hf ef using all
  obtain ⟨b, db, eb⟩ := hb
  refine ⟨b - ∑ j, C (g j) * f j, (natDegree_sub_le _ _).trans (max_le db ?_), ?_⟩
  · exact natDegree_sum_le_of_forall_le _ _ fun j _ =>
      (natDegree_C_mul_le _ _).trans (hf j)
  · intro i hi
    rw [eval_sub, eb i hi, eq, eval_finsetSum]
    simp only [eval_mul, eval_C, fun j => ef j i hi, add_sub_cancel_right]

end Affine

#print axioms theta_charge
#print axioms mu_charge
#print axioms eta_charge
#print axioms kappa_charge
#print axioms prox_of_row
#print axioms correlated
#print axioms batch_bound
#print axioms affine_charge
#print axioms affine

end StarkGen
