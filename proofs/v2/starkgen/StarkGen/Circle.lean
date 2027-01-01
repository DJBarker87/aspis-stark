import StarkGen.Lines

/-! # Circle polynomials for arbitrary trace lengths
Generalisation of Geom/CircleBasis. With first line degree δ, clearing the
denominator requires exponent 2δ + 2. The even part vanishes at −1 and
division by 1 + X leaves two parts of degree at most 2δ + 1. -/

open Polynomial Finset V2.Sound.IOP V2.Sound.Geom
open scoped Classical
noncomputable section
namespace StarkGen.Domain
variable {k : ℕ}
abbrev lineDegree (k : ℕ) := 2^(2+k) - 1

private theorem poly_as_sum {K : Type} [Field K] {d : ℕ} (P : K[X]) (hP : P.natDegree ≤ d) :
    P = ∑ i ∈ range (d + 1), C (P.coeff i) * X ^ i := by
  conv_lhs => rw [P.as_sum_range' (d + 1) (Nat.lt_succ_of_le hP)]
  refine sum_congr rfl fun i _ => C_mul_X_pow_eq_monomial.symm

/-- Clear the rational substitution at the first fold. -/
def liftLine (k : ℕ) (K : Type) [Field K] (f : K[X]) : K[X] :=
  ∑ idx ∈ range (lineDegree k + 1), C (f.coeff idx) * (1 - C 6 * X + X ^ 2) ^ idx * ((1 + X) ^ 2) ^ ((lineDegree k) - idx)

theorem liftLine_eq_homog {K : Type} [Field K] {f : K[X]} (hf : f.natDegree ≤ (lineDegree k)) :
    liftLine k K f = homog (lineDegree k * 2) (f.comp (C 2 * X ^ 2 - 1)) := by
  have hf_sum := poly_as_sum f hf
  have hd2 : (C 2 * X ^ 2 - 1 : K[X]).natDegree ≤ 2 := by
    refine (natDegree_sub_le _ _).trans (max_le ?_ (by simp))
    exact (natDegree_C_mul_le _ _).trans (by simp)
  have h2x : homog 2 (C 2 * X ^ 2 - 1 : K[X]) = 1 - C 6 * X + X ^ 2 := by
    simp [homog, Finset.sum_range_succ, coeff_X_pow, coeff_one, map_ofNat]
    ring
  conv_rhs => rw [hf_sum, Polynomial.sum_comp, homog_sum]
  unfold liftLine
  refine sum_congr rfl fun idx hk => ?_
  have hidx : idx ≤ (lineDegree k) := Nat.lt_succ_iff.mp (mem_range.mp hk)
  rw [Polynomial.mul_comp, C_comp, Polynomial.pow_comp, X_comp, homog_C_mul]
  have hdegk : ((C 2 * X ^ 2 - 1 : K[X]) ^ idx).natDegree ≤ idx * 2 :=
    natDegree_pow_le.trans (Nat.mul_le_mul_left idx hd2)
  have hm := homog_mul (K := K) (d₁ := idx * 2) (d₂ := ((lineDegree k) - idx) * 2) hdegk (by simp : (1 : K[X]).natDegree ≤ _)
  rw [show idx * 2 + ((lineDegree k) - idx) * 2 = (lineDegree k * 2) by omega, mul_one] at hm
  rw [hm, homog_pow hd2 idx, h2x, homog_one, mul_comm ((lineDegree k) - idx) 2, pow_mul, mul_assoc]

attribute [local irreducible] homog

theorem liftLine_natDegree {K : Type} [Field K] (f : K[X]) :
    (liftLine k K f).natDegree ≤ (lineDegree k * 2) := by
  unfold liftLine
  refine natDegree_sum_le_of_forall_le _ _ fun idx hk => ?_
  have hkd : idx ≤ (lineDegree k) := Nat.lt_succ_iff.mp (mem_range.mp hk)
  have h1 : ((1 - C 6 * X + X ^ 2 : K[X]) ^ idx).natDegree ≤ 2 * idx := by
    refine natDegree_pow_le.trans ?_
    have hdeg : (1 - C 6 * X + X ^ 2 : K[X]).natDegree ≤ 2 := by
      refine (natDegree_add_le _ _).trans (max_le ?_ (by simp))
      refine (natDegree_sub_le _ _).trans (max_le (by simp) ?_)
      exact (natDegree_C_mul_le _ _).trans (by simp)
    have := Nat.mul_le_mul_left idx hdeg
    omega
  have h2 : (((1 + X : K[X]) ^ 2) ^ ((lineDegree k) - idx)).natDegree ≤ 2 * ((lineDegree k) - idx) := by
    rw [← pow_mul]
    refine natDegree_pow_le.trans ?_
    have hdeg : (1 + X : K[X]).natDegree ≤ 1 :=
      (natDegree_add_le _ _).trans (max_le (by simp) (by simp))
    have := Nat.mul_le_mul_left (2 * ((lineDegree k) - idx)) hdeg
    omega
  have h3 : (C (f.coeff idx) * (1 - C 6 * X + X ^ 2) ^ idx).natDegree ≤ 2 * idx :=
    (natDegree_C_mul_le _ _).trans h1
  exact natDegree_mul_le.trans ((Nat.add_le_add h3 h2).trans (by omega))

theorem liftLine_map {K₁ K₂ : Type} [Field K₁] [Field K₂] (φ : K₁ →+* K₂) (f : K₁[X]) :
    (liftLine k K₁ f).map φ = liftLine k K₂ (f.map φ) := by
  unfold liftLine
  rw [Polynomial.map_sum]
  refine sum_congr rfl fun idx _ => ?_
  simp [coeff_map, map_ofNat]

theorem liftLine_add {K : Type} [Field K] (f g : K[X]) :
    liftLine k K (f + g) = liftLine k K f + liftLine k K g := by
  unfold liftLine
  rw [← sum_add_distrib]
  refine sum_congr rfl fun idx _ => ?_
  rw [coeff_add, map_add]; ring

theorem liftLine_smul {K : Type} [Field K] (r : K) (f : K[X]) :
    liftLine k K (r • f) = C r * liftLine k K f := by
  unfold liftLine
  rw [Finset.mul_sum]
  refine sum_congr rfl fun idx _ => ?_
  rw [coeff_smul, smul_eq_mul, map_mul]; ring

theorem liftLine_eval {K : Type} [Field K] {f : K[X]} (hf : f.natDegree ≤ (lineDegree k))
    {t : K} (ht : 1 + t ^ 2 ≠ 0) :
    (liftLine k K f).eval (t ^ 2) =
      (1 + t ^ 2) ^ (lineDegree k * 2) * f.eval (2 * ((1 - t ^ 2) / (1 + t ^ 2)) ^ 2 - 1) := by
  have hfrac : 2 * ((1 - t ^ 2) / (1 + t ^ 2)) ^ 2 - 1 =
      (1 - 6 * t ^ 2 + (t ^ 2) ^ 2) / (1 + t ^ 2) ^ 2 := by
    field_simp [ht]; ring
  rw [hfrac]
  unfold liftLine
  rw [eval_finsetSum, f.eval_eq_sum_range' (Nat.lt_succ_of_le hf), Finset.mul_sum]
  refine sum_congr rfl fun idx hk => ?_
  have hidx : idx ≤ (lineDegree k) := Nat.lt_succ_iff.mp (mem_range.mp hk)
  simp only [eval_mul, eval_pow, eval_add, eval_sub, eval_C, eval_X, eval_one]
  rw [div_pow]
  have hpower : (1 + t ^ 2) ^ (lineDegree k * 2) = ((1 + t ^ 2) ^ 2) ^ idx * ((1 + t ^ 2) ^ 2) ^ ((lineDegree k) - idx) := by
    rw [← pow_add, show idx + ((lineDegree k) - idx) = (lineDegree k) by omega, ← pow_mul, Nat.mul_comm 2]
  have hden : ((1 + t ^ 2) ^ 2) ^ idx ≠ 0 := pow_ne_zero _ (pow_ne_zero _ ht)
  rw [hpower]
  field_simp [hden]

def circlePoly (k : ℕ) (K : Type) [Field K] : Basis (Full k) K :=
  ⟨{ toFun := fun c =>
       ∑ b : Lane, circleLane K b *
         (liftLine k K ((middlePoly k K).poly (fun m => c (m, b)))).comp (X ^ 2)
     map_add' := fun x y => by
       rw [← sum_add_distrib]
       refine sum_congr rfl fun b _ => ?_
       have h : (fun m => (x + y) (m, b)) = (fun m => x (m, b)) + (fun m => y (m, b)) := rfl
       rw [h, map_add, liftLine_add, Polynomial.add_comp, mul_add]
     map_smul' := fun r x => by
       rw [smul_sum]
       refine sum_congr rfl fun b _ => ?_
       have h : (fun m => (r • x) (m, b)) = r • (fun m => x (m, b)) := rfl
       rw [h, map_smul, liftLine_smul, Polynomial.mul_comp, C_comp, RingHom.id_apply, smul_eq_C_mul]
       ring }⟩

theorem circlePoly_apply (K : Type) [Field K] (c : (Full k) → K) :
    (circlePoly k K).poly c =
      ∑ b : Lane, circleLane K b *
        (liftLine k K ((middlePoly k K).poly (fun m => c (m, b)))).comp (X ^ 2) := rfl

attribute [local irreducible] liftLine

theorem circlePoly_natDegree {K : Type} [Field K] (c : (Full k) → K) :
    ((circlePoly k K).poly c).natDegree ≤ (4*(lineDegree k + 1)) := by
  rw [circlePoly_apply]
  refine natDegree_sum_le_of_forall_le _ _ fun b _ => ?_
  have h1 := circleLane_natDegree (K := K) b
  have h2 : ((liftLine k K ((middlePoly k K).poly (fun m => c (m, b)))).comp (X ^ 2)).natDegree ≤ (4*(lineDegree k)) := by
    rw [natDegree_comp, natDegree_X_pow]
    have := liftLine_natDegree (k := k) ((middlePoly k K).poly (fun m => c (m, b)))
    omega
  exact natDegree_mul_le.trans (by omega)

theorem circlePoly_map {K₁ K₂ : Type} [Field K₁] [Field K₂] (φ : K₁ →+* K₂) (c : (Full k) → K₁) :
    ((circlePoly k K₁).poly c).map φ = (circlePoly k K₂).poly (fun r => φ (c r)) := by
  rw [circlePoly_apply, circlePoly_apply, Polynomial.map_sum]
  refine sum_congr rfl fun b _ => ?_
  rw [Polynomial.map_mul, circleLane_map, Polynomial.map_comp, Polynomial.map_pow, map_X,
    liftLine_map, middlePoly_map]

/-- Even/odd decomposition of `circlePoly` in `U = T^2`. -/
theorem circlePoly_evenOdd {K : Type} [Field K] (c : (Full k) → K) :
    let U := fun b : Lane => liftLine k K ((middlePoly k K).poly (fun m => c (m, b)))
    (circlePoly k K).poly c =
      ((1 + X) * ((1 + X) * U 0 + (1 - X) * U 2)).comp (X ^ 2) +
      X * (C 2 * ((1 + X) * U 1 + (1 - X) * U 3)).comp (X ^ 2) := by
  intro U
  rw [circlePoly_apply, Fin.sum_univ_four]
  simp only [circleLane, Fin.val_zero, Fin.val_one, show (2 : Lane).val = 2 from rfl,
    show (3 : Lane).val = 3 from rfl, show (1 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 0 by decide,
    show (2 : ℕ) ≠ 1 by decide, show (3 : ℕ) ≠ 0 by decide, show (3 : ℕ) ≠ 1 by decide,
    show (3 : ℕ) ≠ 2 by decide, ↓reduceIte, Polynomial.mul_comp, Polynomial.add_comp,
    Polynomial.sub_comp, Polynomial.one_comp, X_comp, C_comp]
  ring

theorem circlePoly_eval {K : Type} [Field K] (h2 : (2 : K) ≠ 0) (c : (Full k) → K)
    {t : K} (ht : 1 + t ^ 2 ≠ 0) :
    let x := (1 - t ^ 2) / (1 + t ^ 2)
    let y := (2 * t) / (1 + t ^ 2)
    let h := fun b : Lane => ((middlePoly k K).poly (fun m => c (m, b))).eval (2 * x ^ 2 - 1)
    ((circlePoly k K).poly c).eval t = (1 + t ^ 2) ^ (lineDegree k * 2 + 2) * (h 0 + y * h 1 + x * h 2 + x * y * h 3) := by
  intro x y h
  rw [circlePoly_apply, eval_finsetSum, Fin.sum_univ_four]
  have hev (b : Lane) :
      ((liftLine k K ((middlePoly k K).poly (fun m => c (m, b)))).comp (X ^ 2)).eval t =
        (1 + t ^ 2) ^ (lineDegree k * 2) * h b := by
    rw [eval_comp, eval_pow, eval_X]
    exact liftLine_eval (middlePoly_degree h2 _) ht
  simp only [eval_mul, hev, circleLane, Fin.val_zero, Fin.val_one,
    show (2 : Lane).val = 2 from rfl, show (3 : Lane).val = 3 from rfl,
    show (1 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide,
    show (3 : ℕ) ≠ 0 by decide, show (3 : ℕ) ≠ 1 by decide, show (3 : ℕ) ≠ 2 by decide,
    ↓reduceIte, eval_pow, eval_add, eval_sub, eval_C, eval_X, eval_one]
  dsimp only [x, y]
  have hclear : (1 + t ^ 2) ^ (lineDegree k * 2 + 2) = (1 + t ^ 2) ^ 2 * (1 + t ^ 2) ^ (lineDegree k * 2) := by
    rw [← pow_add, Nat.add_comm 2]
  rw [hclear]
  generalize (1 + t ^ 2) ^ (lineDegree k * 2) = D
  field_simp [ht]

/-- Alternating even-coefficient parity functional `∑_{m=0}^{(lineDegree k * 2 + 2)} (-1)^m P.coeff (2*m)`. -/
def parity (k : ℕ) (K : Type) [Field K] : K[X] →ₗ[K] K where
  toFun P := ∑ m ∈ range (lineDegree k * 2 + 2 + 1), (-1 : K) ^ m * P.coeff (2 * m)
  map_add' P Q := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun m _ => by rw [coeff_add, mul_add]
  map_smul' c P := by
    simp only [RingHom.id_apply, smul_eq_mul, Finset.mul_sum]
    refine sum_congr rfl fun m _ => by rw [coeff_smul, smul_eq_mul]; ring

theorem parity_apply (K : Type) [Field K] (P : K[X]) :
    parity k K P = ∑ m ∈ range (lineDegree k * 2 + 2 + 1), (-1 : K) ^ m * P.coeff (2 * m) := by
  simp only [parity, LinearMap.coe_mk, AddHom.coe_mk]

private theorem coeff_comp_X_sq_even {K : Type} [Field K] (Q : K[X]) (m : ℕ) :
    (Q.comp (X ^ 2)).coeff (2 * m) = Q.coeff m := by
  have hQ := poly_as_sum Q (le_max_left Q.natDegree m)
  conv_lhs => rw [hQ, Polynomial.sum_comp, finsetSum_coeff]
  conv_rhs => rw [hQ, finsetSum_coeff]
  refine sum_congr rfl fun idx _ => ?_
  rw [Polynomial.mul_comp, C_comp, Polynomial.pow_comp, X_comp, ← pow_mul,
    coeff_C_mul, coeff_C_mul, coeff_X_pow, coeff_X_pow]
  by_cases h : m = idx
  · subst h; simp
  · simp [h, show 2 * m ≠ 2 * idx by omega]

private theorem coeff_comp_X_sq_odd {K : Type} [Field K] (Q : K[X]) (m : ℕ) :
    (Q.comp (X ^ 2)).coeff (2 * m + 1) = 0 := by
  have hQ := poly_as_sum Q (le_refl Q.natDegree)
  conv_lhs => rw [hQ, Polynomial.sum_comp, finsetSum_coeff]
  apply Finset.sum_eq_zero
  intro idx _
  rw [Polynomial.mul_comp, C_comp, Polynomial.pow_comp, X_comp, ← pow_mul,
    coeff_C_mul, coeff_X_pow, ite_eq_right (by omega), mul_zero]

private theorem coeff_X_mul_comp_X_sq_even {K : Type} [Field K] (Q : K[X]) (m : ℕ) :
    (X * Q.comp (X ^ 2)).coeff (2 * m) = 0 := by
  cases m with
  | zero => simp
  | succ m =>
    rw [show 2 * (m + 1) = (2 * m + 1) + 1 by omega, coeff_X_mul, coeff_comp_X_sq_odd]

private theorem coeff_X_mul_comp_X_sq_odd {K : Type} [Field K] (Q : K[X]) (m : ℕ) :
    (X * Q.comp (X ^ 2)).coeff (2 * m + 1) = Q.coeff m := by
  rw [coeff_X_mul, coeff_comp_X_sq_even]

theorem parity_comp_X_sq {K : Type} [Field K] {Q : K[X]} (hQ : Q.natDegree ≤ (lineDegree k * 2 + 2)) :
    parity k K (Q.comp (X ^ 2)) = Q.eval (-1) := by
  rw [parity_apply, Q.eval_eq_sum_range' (Nat.lt_succ_of_le hQ)]
  refine sum_congr rfl fun m _ => ?_
  rw [coeff_comp_X_sq_even, mul_comm]

theorem parity_X_mul_comp_X_sq {K : Type} [Field K] (Q : K[X]) :
    parity k K (X * Q.comp (X ^ 2)) = 0 := by
  rw [parity_apply]
  apply Finset.sum_eq_zero
  intro m _
  rw [coeff_X_mul_comp_X_sq_even, mul_zero]

theorem parity_circlePoly {K : Type} [Field K] (c : (Full k) → K) :
    parity k K ((circlePoly k K).poly c) = 0 := by
  rw [circlePoly_evenOdd]
  dsimp only
  rw [map_add, parity_X_mul_comp_X_sq, add_zero]
  have hdeg : ((1 + X) * ((1 + X) * liftLine k K ((middlePoly k K).poly (fun m => c (m, 0))) +
      (1 - X) * liftLine k K ((middlePoly k K).poly (fun m => c (m, 2))))).natDegree ≤ (lineDegree k * 2 + 2) := by
    have hd1p : (1 + X : K[X]).natDegree ≤ 1 := (natDegree_add_le _ _).trans (max_le (by simp) (by simp))
    have hd1m : (1 - X : K[X]).natDegree ≤ 1 := (natDegree_sub_le _ _).trans (max_le (by simp) (by simp))
    have h0 := liftLine_natDegree (k := k) ((middlePoly k K).poly (fun m => c (m, 0)))
    have h2 := liftLine_natDegree (k := k) ((middlePoly k K).poly (fun m => c (m, 2)))
    have hsum : ((1 + X) * liftLine k K ((middlePoly k K).poly (fun m => c (m, 0))) +
        (1 - X) * liftLine k K ((middlePoly k K).poly (fun m => c (m, 2)))).natDegree ≤ (lineDegree k * 2 + 1) := by
      refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
      · exact natDegree_mul_le.trans (by omega)
      · exact natDegree_mul_le.trans (by omega)
    exact natDegree_mul_le.trans (by omega)
  rw [parity_comp_X_sq hdeg]
  simp

private theorem evenOdd_eq_zero {K : Type} [Field K] {E O : K[X]}
    (h : E.comp (X ^ 2) + X * O.comp (X ^ 2) = 0) : E = 0 ∧ O = 0 := by
  constructor
  · ext m
    have hm := congrArg (fun P : K[X] => P.coeff (2 * m)) h
    rw [coeff_add, coeff_comp_X_sq_even, coeff_X_mul_comp_X_sq_even, add_zero, coeff_zero] at hm
    exact hm
  · ext m
    have hm := congrArg (fun P : K[X] => P.coeff (2 * m + 1)) h
    rw [coeff_add, coeff_comp_X_sq_odd, coeff_X_mul_comp_X_sq_odd, zero_add, coeff_zero] at hm
    exact hm

private theorem evenOdd_decomp {K : Type} [Field K] (P : K[X]) (hP : P.natDegree ≤ (4*(lineDegree k + 1))) :
    ∃ E O : K[X], E.natDegree ≤ (lineDegree k * 2 + 2) ∧ O.natDegree ≤ (lineDegree k * 2 + 1) ∧
      P = E.comp (X ^ 2) + X * O.comp (X ^ 2) := by
  let E : K[X] := ∑ m ∈ range (lineDegree k * 2 + 2 + 1), C (P.coeff (2 * m)) * X ^ m
  let O : K[X] := ∑ m ∈ range (lineDegree k * 2 + 2), C (P.coeff (2 * m + 1)) * X ^ m
  have hEdeg : E.natDegree ≤ (lineDegree k * 2 + 2) :=
    natDegree_sum_le_of_forall_le _ _ fun m hm =>
      (natDegree_C_mul_le _ _).trans (by rw [natDegree_X_pow]; exact Nat.lt_succ_iff.mp (mem_range.mp hm))
  have hOdeg : O.natDegree ≤ (lineDegree k * 2 + 1) :=
    natDegree_sum_le_of_forall_le _ _ fun m hm =>
      (natDegree_C_mul_le _ _).trans (by rw [natDegree_X_pow]; exact Nat.lt_succ_iff.mp (mem_range.mp hm))
  have hEcoeff (m : ℕ) : E.coeff m = if m < (lineDegree k * 2 + 2 + 1) then P.coeff (2 * m) else 0 := by
    simp only [E, finsetSum_coeff, coeff_C_mul, coeff_X_pow]
    by_cases hm : m < (lineDegree k * 2 + 2 + 1)
    · simp only [hm, ↓reduceIte]
      rw [Finset.sum_eq_single m]
      · simp
      · intro idx _ hk; simp [Ne.symm hk]
      · intro h; exact (h (mem_range.mpr hm)).elim
    · simp only [hm, ↓reduceIte]
      apply Finset.sum_eq_zero
      intro idx hk
      have hkm : m ≠ idx := by have := mem_range.mp hk; omega
      simp [hkm]
  have hOcoeff (m : ℕ) : O.coeff m = if m < (lineDegree k * 2 + 2) then P.coeff (2 * m + 1) else 0 := by
    simp only [O, finsetSum_coeff, coeff_C_mul, coeff_X_pow]
    by_cases hm : m < (lineDegree k * 2 + 2)
    · simp only [hm, ↓reduceIte]
      rw [Finset.sum_eq_single m]
      · simp
      · intro idx _ hk; simp [Ne.symm hk]
      · intro h; exact (h (mem_range.mpr hm)).elim
    · simp only [hm, ↓reduceIte]
      apply Finset.sum_eq_zero
      intro idx hk
      have hkm : m ≠ idx := by have := mem_range.mp hk; omega
      simp [hkm]
  refine ⟨E, O, hEdeg, hOdeg, ?_⟩
  ext n
  rw [coeff_add]
  rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
  · rw [coeff_comp_X_sq_even, coeff_X_mul_comp_X_sq_even, add_zero, hEcoeff]
    split_ifs with hm
    · rfl
    · exact coeff_eq_zero_of_natDegree_lt (by omega)
  · rw [coeff_comp_X_sq_odd, coeff_X_mul_comp_X_sq_odd, zero_add, hOcoeff]
    split_ifs with hm
    · rfl
    · exact coeff_eq_zero_of_natDegree_lt (by omega)

private theorem pair_eq {K : Type} [Field K] {f g : K[X]}
    (hf : f.natDegree ≤ (lineDegree k)) (hg : g.natDegree ≤ (lineDegree k)) :
    (1 + X) * liftLine k K f + (1 - X) * liftLine k K g =
      homog (lineDegree k * 2 + 1) (f.comp (C 2 * X ^ 2 - 1) + X * g.comp (C 2 * X ^ 2 - 1)) := by
  have hd2 : (C 2 * X ^ 2 - 1 : K[X]).natDegree ≤ 2 := by
    refine (natDegree_sub_le _ _).trans (max_le ?_ (by simp))
    exact (natDegree_C_mul_le _ _).trans (by simp)
  have hfc : (f.comp (C 2 * X ^ 2 - 1)).natDegree ≤ (lineDegree k * 2) :=
    natDegree_comp_le.trans (Nat.mul_le_mul hf hd2)
  have hgc : (g.comp (C 2 * X ^ 2 - 1)).natDegree ≤ (lineDegree k * 2) :=
    natDegree_comp_le.trans (Nat.mul_le_mul hg hd2)
  rw [homog_add, liftLine_eq_homog hf, liftLine_eq_homog hg]
  congr 1
  · have hm := homog_mul (K := K) (d₁ := 1) (d₂ := (lineDegree k * 2)) (by simp : (1 : K[X]).natDegree ≤ 1) hfc
    rw [Nat.add_comm 1, one_mul, homog_one, pow_one] at hm
    exact hm.symm
  · have hm := homog_mul (K := K) (d₁ := 1) (d₂ := (lineDegree k * 2)) (by simp : (X : K[X]).natDegree ≤ 1) hgc
    have hX : homog 1 (X : K[X]) = 1 - X := by simpa using homog_X_pow (K := K) (d := 1) (k := 1) le_rfl
    rw [Nat.add_comm 1, hX] at hm
    exact hm.symm

theorem circlePoly_inj {K : Type} [Field K] (h2 : (2 : K) ≠ 0) :
    Function.Injective (circlePoly k K).poly := by
  rw [injective_iff_map_eq_zero]
  intro c hc
  rw [circlePoly_evenOdd] at hc
  dsimp only at hc
  obtain ⟨hE, hO⟩ := evenOdd_eq_zero hc
  have h1p_ne : (1 + X : K[X]) ≠ 0 := by
    intro h0
    have := congrArg (fun P : K[X] => P.coeff 0) h0
    simp at this
  have hC2_ne : (C 2 : K[X]) ≠ 0 := C_ne_zero.mpr h2
  have hE' := (mul_eq_zero.mp hE).resolve_left h1p_ne
  have hO' := (mul_eq_zero.mp hO).resolve_left hC2_ne
  have cancel_pair : ∀ (a b : Lane),
      (1 + X) * liftLine k K ((middlePoly k K).poly (fun m => c (m, a))) +
      (1 - X) * liftLine k K ((middlePoly k K).poly (fun m => c (m, b))) = 0 →
      (∀ m, c (m, a) = 0) ∧ (∀ m, c (m, b) = 0) := by
    intro a b hab
    let fa := (middlePoly k K).poly (fun m => c (m, a))
    let fb := (middlePoly k K).poly (fun m => c (m, b))
    have hfa : fa.natDegree ≤ (lineDegree k) := middlePoly_degree h2 _
    have hfb : fb.natDegree ≤ (lineDegree k) := middlePoly_degree h2 _
    have hd2 : (C 2 * X ^ 2 - 1 : K[X]).natDegree ≤ 2 :=
      (natDegree_sub_le _ _).trans (max_le ((natDegree_C_mul_le _ _).trans (by simp)) (by simp))
    have hRdeg : (fa.comp (C 2 * X ^ 2 - 1) + X * fb.comp (C 2 * X ^ 2 - 1)).natDegree ≤ (lineDegree k * 2 + 1) := by
      have h1 : (fa.comp (C 2 * X ^ 2 - 1)).natDegree ≤ (lineDegree k * 2) :=
        natDegree_comp_le.trans (Nat.mul_le_mul hfa hd2)
      have h2' : (fb.comp (C 2 * X ^ 2 - 1)).natDegree ≤ (lineDegree k * 2) :=
        natDegree_comp_le.trans (Nat.mul_le_mul hfb hd2)
      refine (natDegree_add_le _ _).trans (max_le (by omega) ?_)
      exact natDegree_mul_le.trans (by rw [natDegree_X]; omega)
    rw [pair_eq hfa hfb] at hab
    have hinv := congrArg (homog (lineDegree k * 2 + 1)) hab
    rw [homog_zero, homog_invol hRdeg] at hinv
    have hR0 : fa.comp (C 2 * X ^ 2 - 1) + X * fb.comp (C 2 * X ^ 2 - 1) = 0 :=
      (mul_eq_zero.mp hinv).resolve_left (C_ne_zero.mpr (pow_ne_zero (lineDegree k * 2 + 1) h2))
    have hsplit : (fa.comp (C 2 * X - 1)).comp (X ^ 2) +
        X * (fb.comp (C 2 * X - 1)).comp (X ^ 2) = 0 := by
      simpa only [Polynomial.comp_assoc, Polynomial.sub_comp, Polynomial.mul_comp, C_comp,
        X_comp, Polynomial.one_comp] using hR0
    obtain ⟨ha0, hb0⟩ := evenOdd_eq_zero hsplit
    have inv_lin (P : K[X]) (hP : P.comp (C 2 * X - 1) = 0) : P = 0 := by
      have hcomp := congrArg (fun Q : K[X] => Q.comp (C (2⁻¹ : K) * (X + 1))) hP
      rw [Polynomial.comp_assoc, Polynomial.zero_comp] at hcomp
      have hid : (C 2 * X - 1 : K[X]).comp (C (2⁻¹ : K) * (X + 1)) = X := by
        simp only [Polynomial.sub_comp, Polynomial.mul_comp, C_comp, X_comp, Polynomial.one_comp]
        rw [← mul_assoc, ← C_mul, mul_inv_cancel₀ h2, C_1, one_mul, add_sub_cancel_right]
      rw [hid, Polynomial.comp_X] at hcomp
      exact hcomp
    have hfa0 : fa = 0 := inv_lin fa ha0
    have hfb0 : fb = 0 := inv_lin fb hb0
    exact ⟨fun m => congrFun (middlePoly_inj h2 (hfa0.trans (map_zero _).symm)) m,
      fun m => congrFun (middlePoly_inj h2 (hfb0.trans (map_zero _).symm)) m⟩
  obtain ⟨hc0, hc2⟩ := cancel_pair 0 2 hE'
  obtain ⟨hc1, hc3⟩ := cancel_pair 1 3 hO'
  ext ⟨m, ⟨b, hb⟩⟩
  have hcases : b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 3 := by omega
  rcases hcases with rfl | rfl | rfl | rfl
  · exact hc0 m
  · exact hc1 m
  · exact hc2 m
  · exact hc3 m

private theorem split_pair {K : Type} [Field K] (h2 : (2 : K) ≠ 0) (Q : K[X]) (hQ : Q.natDegree ≤ (lineDegree k * 2 + 1)) :
    ∃ f g : K[X], f.natDegree ≤ (lineDegree k) ∧ g.natDegree ≤ (lineDegree k) ∧
      (1 + X) * liftLine k K f + (1 - X) * liftLine k K g = Q := by
  let R : K[X] := C (((2 : K) ^ (lineDegree k * 2 + 1))⁻¹) * homog (lineDegree k * 2 + 1) Q
  have hRdeg : R.natDegree ≤ (lineDegree k * 2 + 1) := (natDegree_C_mul_le _ _).trans (homog_natDegree (lineDegree k * 2 + 1) Q)
  have hhomR : homog (lineDegree k * 2 + 1) R = Q := by
    rw [homog_C_mul, homog_invol hQ, ← mul_assoc, ← C_mul,
      inv_mul_cancel₀ (pow_ne_zero (lineDegree k * 2 + 1) h2), C_1, one_mul]
  obtain ⟨E, O, _, _, hEO⟩ := evenOdd_decomp (k := k) R (hRdeg.trans (by omega))
  have heven : E.natDegree ≤ (lineDegree k) := by
    rw [natDegree_le_iff_coeff_eq_zero]
    intro m hm
    have hcoeff := congrArg (fun P : K[X] => P.coeff (2 * m)) hEO
    rw [coeff_add, coeff_comp_X_sq_even, coeff_X_mul_comp_X_sq_even, add_zero] at hcoeff
    rw [← hcoeff]
    exact coeff_eq_zero_of_natDegree_lt (by omega)
  have hodd : O.natDegree ≤ (lineDegree k) := by
    rw [natDegree_le_iff_coeff_eq_zero]
    intro m hm
    have hcoeff := congrArg (fun P : K[X] => P.coeff (2 * m + 1)) hEO
    rw [coeff_add, coeff_comp_X_sq_odd, coeff_X_mul_comp_X_sq_odd, zero_add] at hcoeff
    rw [← hcoeff]
    exact coeff_eq_zero_of_natDegree_lt (by omega)
  let lin : K[X] := C (2⁻¹ : K) * (X + 1)
  have hlin_deg : lin.natDegree ≤ 1 :=
    (natDegree_C_mul_le _ _).trans ((natDegree_add_le _ _).trans (max_le (by simp) (by simp)))
  let f : K[X] := E.comp lin
  let g : K[X] := O.comp lin
  have hfdeg : f.natDegree ≤ (lineDegree k) := natDegree_comp_le.trans (by simpa using Nat.mul_le_mul heven hlin_deg)
  have hgdeg : g.natDegree ≤ (lineDegree k) := natDegree_comp_le.trans (by simpa using Nat.mul_le_mul hodd hlin_deg)
  have hcomp_id : lin.comp (C 2 * X ^ 2 - 1) = X ^ 2 := by
    simp only [lin, Polynomial.mul_comp, Polynomial.add_comp, C_comp, X_comp, Polynomial.one_comp]
    rw [sub_add_cancel, ← mul_assoc, ← C_mul, inv_mul_cancel₀ h2, C_1, one_mul]
  refine ⟨f, g, hfdeg, hgdeg, ?_⟩
  rw [pair_eq hfdeg hgdeg]
  have hR_eq : f.comp (C 2 * X ^ 2 - 1) + X * g.comp (C 2 * X ^ 2 - 1) = R := by
    simp only [f, g, Polynomial.comp_assoc, hcomp_id]
    exact hEO.symm
  rw [hR_eq, hhomR]

theorem circlePoly_spans {K : Type} [Field K] (h2 : (2 : K) ≠ 0) (P : K[X])
    (hP : P.natDegree ≤ (4*(lineDegree k + 1))) (hpar : parity k K P = 0) :
    ∃ c : (Full k) → K, (circlePoly k K).poly c = P := by
  obtain ⟨E, O, hEdeg, hOdeg, hEO⟩ := evenOdd_decomp P hP
  have hEval : E.eval (-1) = 0 := by
    rw [hEO, map_add, parity_X_mul_comp_X_sq, add_zero, parity_comp_X_sq hEdeg] at hpar
    exact hpar
  have hdvd : (X - C (-1) : K[X]) ∣ E := dvd_iff_isRoot.mpr hEval
  obtain ⟨Q₀, hQ₀⟩ := hdvd
  have h1p : (X - C (-1) : K[X]) = 1 + X := by rw [map_neg, map_one, sub_neg_eq_add, add_comm]
  rw [h1p] at hQ₀
  have hQ₀deg : Q₀.natDegree ≤ (lineDegree k * 2 + 1) := by
    by_cases h0 : Q₀ = 0
    · simp [h0]
    · have h1p_ne : (1 + X : K[X]) ≠ 0 := by
        intro h; have := congrArg (fun q : K[X] => q.coeff 0) h; simp at this
      have h1p_deg : (1 + X : K[X]).natDegree = 1 := by
        rw [add_comm]; exact natDegree_X_add_C 1
      have := natDegree_mul h1p_ne h0
      rw [← hQ₀, h1p_deg] at this
      omega
  let Q₁ : K[X] := C (2⁻¹ : K) * O
  have hQ₁deg : Q₁.natDegree ≤ (lineDegree k * 2 + 1) := (natDegree_C_mul_le _ _).trans hOdeg
  obtain ⟨f0, f2, hf0, hf2, h02⟩ := split_pair h2 Q₀ hQ₀deg
  obtain ⟨f1, f3, hf1, hf3, h13⟩ := split_pair h2 Q₁ hQ₁deg
  obtain ⟨c0, hc0⟩ := middlePoly_spans h2 f0 hf0
  obtain ⟨c1, hc1⟩ := middlePoly_spans h2 f1 hf1
  obtain ⟨c2, hc2⟩ := middlePoly_spans h2 f2 hf2
  obtain ⟨c3, hc3⟩ := middlePoly_spans h2 f3 hf3
  let c : (Full k) → K := fun r =>
    if r.2.val = 0 then c0 r.1
    else if r.2.val = 1 then c1 r.1
    else if r.2.val = 2 then c2 r.1
    else c3 r.1
  refine ⟨c, ?_⟩
  rw [circlePoly_evenOdd]
  have hfun0 : (fun m => c (m, 0)) = c0 := by funext m; simp [c]
  have hfun1 : (fun m => c (m, 1)) = c1 := by funext m; simp [c]
  have hfun2 : (fun m => c (m, 2)) = c2 := by funext m; simp [c]
  have hfun3 : (fun m => c (m, 3)) = c3 := by funext m; simp [c]
  dsimp only
  rw [hfun0, hfun1, hfun2, hfun3, hc0, hc1, hc2, hc3, h02, h13, ← hQ₀]
  have h2Q₁ : C 2 * Q₁ = O := by
    simp only [Q₁, ← mul_assoc, ← C_mul, mul_inv_cancel₀ h2, C_1, one_mul]
  rw [h2Q₁, ← hEO]

private theorem fwd₀_quad {K : Type} [Field K] (xu yu : K) (ds h : Lane → K) :
    (ds 0 * (h 0 + yu * h 1 + xu * h 2 + xu * yu * h 3) = fwd₀Fun xu yu ds h 0) ∧
    (ds 1 * (h 0 + (-yu) * h 1 + xu * h 2 + xu * (-yu) * h 3) = fwd₀Fun xu yu ds h 1) ∧
    (ds 2 * (h 0 + (-yu) * h 1 + (-xu) * h 2 + (-xu) * (-yu) * h 3) = fwd₀Fun xu yu ds h 2) ∧
    (ds 3 * (h 0 + yu * h 1 + (-xu) * h 2 + (-xu) * yu * h 3) = fwd₀Fun xu yu ds h 3) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [fwd₀Fun, Fin.val_zero, ↓reduceIte]
  · simp only [fwd₀Fun, Fin.val_one, show (1 : ℕ) ≠ 0 by decide, ↓reduceIte]; ring
  · simp only [fwd₀Fun, show (2 : Lane).val = 2 from rfl, show (2 : ℕ) ≠ 0 by decide,
      show (2 : ℕ) ≠ 1 by decide, ↓reduceIte]; ring
  · simp only [fwd₀Fun, show (3 : Lane).val = 3 from rfl, show (3 : ℕ) ≠ 0 by decide,
      show (3 : ℕ) ≠ 1 by decide, show (3 : ℕ) ≠ 2 by decide, ↓reduceIte]; ring

theorem circlePoly_localEval {K : Type} [Field K] (h2 : (2 : K) ≠ 0)
    (c : (Full k) → K) (xu yu yv : K) (ts : Lane → K)
    (hx : xu ≠ 0) (hy : yu ≠ 0) (ht : ∀ s, 1 + (ts s) ^ 2 ≠ 0)
    (hyv : 2 * xu ^ 2 - 1 = yv)
    (hx0 : (1 - (ts 0) ^ 2) / (1 + (ts 0) ^ 2) = xu)
    (hy0 : (2 * ts 0) / (1 + (ts 0) ^ 2) = yu)
    (hx1 : (1 - (ts 1) ^ 2) / (1 + (ts 1) ^ 2) = xu)
    (hy1 : (2 * ts 1) / (1 + (ts 1) ^ 2) = -yu)
    (hx2 : (1 - (ts 2) ^ 2) / (1 + (ts 2) ^ 2) = -xu)
    (hy2 : (2 * ts 2) / (1 + (ts 2) ^ 2) = -yu)
    (hx3 : (1 - (ts 3) ^ 2) / (1 + (ts 3) ^ 2) = -xu)
    (hy3 : (2 * ts 3) / (1 + (ts 3) ^ 2) = yu)
    (b : Lane) :
    inv₀Equiv h2 hx hy (fun s => pow_ne_zero (lineDegree k * 2 + 2) (ht s))
      (fun s => ((circlePoly k K).poly c).eval (ts s)) b =
      ((middlePoly k K).poly (fun m => c (m, b))).eval yv := by
  let ds : Lane → K := fun s => (1 + (ts s) ^ 2) ^ (lineDegree k * 2 + 2)
  let h : Lane → K := fun j => ((middlePoly k K).poly (fun m => c (m, j))).eval yv
  obtain ⟨hq0, hq1, hq2, hq3⟩ := fwd₀_quad xu yu ds h
  have heval : (fun s => ((circlePoly k K).poly c).eval (ts s)) = fwd₀Fun xu yu ds h := by
    funext s
    have hcases : s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 := by
      rcases s with ⟨v, hv⟩
      have : v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 := by omega
      rcases this with rfl | rfl | rfl | rfl
      · left; rfl
      · right; left; rfl
      · right; right; left; rfl
      · right; right; right; rfl
    rcases hcases with rfl | rfl | rfl | rfl
    · rw [circlePoly_eval h2 c (ht 0)]; dsimp only; rw [hx0, hy0, hyv]; exact hq0
    · rw [circlePoly_eval h2 c (ht 1)]; dsimp only; rw [hx1, hy1, hyv]; exact hq1
    · rw [circlePoly_eval h2 c (ht 2)]; dsimp only; rw [hx2, hy2, neg_sq, hyv]; exact hq2
    · rw [circlePoly_eval h2 c (ht 3)]; dsimp only; rw [hx3, hy3, neg_sq, hyv]; exact hq3
  rw [heval]
  exact congrFun (inv₀_fwd₀ h2 hx hy (fun s => pow_ne_zero (lineDegree k * 2 + 2) (ht s)) h) b


#print axioms circlePoly_natDegree
#print axioms circlePoly_inj
#print axioms circlePoly_spans
#print axioms parity_circlePoly
#print axioms circlePoly_localEval
end StarkGen.Domain
