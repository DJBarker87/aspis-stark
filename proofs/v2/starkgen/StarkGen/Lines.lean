import Geom.CircleBasis

/-! # Chebyshev bases for a tail of length 2^k
Parametric version of Geom/LineBasis. Split off the low two bits of the
index and use the degree grading to invert each of the two line bases. -/

open Polynomial Finset V2.Sound.IOP V2.Sound.Geom
open scoped Classical
noncomputable section
namespace StarkGen.Domain
variable {k : ℕ}

abbrev EndRow (k : ℕ) := Fin (2 ^ k)
abbrev Middle (k : ℕ) := EndRow k × Lane
abbrev Full (k : ℕ) := Middle k × Lane

private theorem testBit_mod_two_pow {j n b : ℕ} (hb : b < n) :
    (j % 2 ^ n).testBit b = j.testBit b := by
  rw [Nat.testBit_mod_two_pow]
  simp [hb]

theorem splitBits (K : Type) [Field K] (t : (EndRow k)) (a : Lane) :
    NpolyK K (2+k) (4 * t.val + a.val) = lanePoly K a * (NpolyK K k t.val).comp (Dpoly K 2) := by
  unfold NpolyK lanePoly
  rw [Finset.prod_range_add]
  congr 1
  · refine prod_congr rfl fun b hb => ?_
    have hlt : b < 2 := Finset.mem_range.mp hb
    have hbit : (4 * t.val + a.val).testBit b = a.val.testBit b := by
      have ha : a.val < 2 ^ 2 := a.isLt
      have hmod : (4 * t.val + a.val) % 2 ^ 2 = a.val := by omega
      rw [← testBit_mod_two_pow hlt, hmod]
    rw [hbit]
  · rw [Polynomial.prod_comp]
    refine prod_congr rfl fun b _ => ?_
    have hbit : (4 * t.val + a.val).testBit (2 + b) = t.val.testBit b := by
      rw [Nat.testBit, Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow,
        pow_add, ← Nat.div_div_eq_div_mul]
      have ha : a.val < 4 := a.isLt
      have hdiv : (4 * t.val + a.val) / 2 ^ 2 = t.val := by omega
      rw [hdiv]
    rw [hbit]
    split_ifs
    · exact (Dpoly_comp 2 b).symm
    · simp

/-! ### Part 2: Generic degree-graded basis lemmas (`deg B_j = j`) -/

private theorem graded_deg {K : Type} [Field K] {N : ℕ} (B : Fin N → K[X])
    (hdeg : ∀ j : Fin N, (B j).natDegree = j.val) (c : Fin N → K) :
    (∑ j : Fin N, C (c j) * B j).natDegree ≤ N - 1 := by
  refine natDegree_sum_le_of_forall_le _ _ fun j _ => ?_
  exact (natDegree_C_mul_le _ _).trans (by rw [hdeg j]; omega)

private theorem graded_inj {K : Type} [Field K] {N : ℕ} (B : Fin N → K[X])
    (hdeg : ∀ j : Fin N, (B j).natDegree = j.val) (hne : ∀ j : Fin N, B j ≠ 0) :
    Function.Injective (fun c : Fin N → K => ∑ j : Fin N, C (c j) * B j) := by
  intro c₁ c₂ heq
  have hsub : ∑ j : Fin N, C (c₁ j - c₂ j) * B j = 0 := by
    simp only [map_sub, sub_mul, sum_sub_distrib, heq, sub_self]
  suffices ∀ d : Fin N, c₁ d - c₂ d = 0 by
    ext d; exact sub_eq_zero.mp (this d)
  by_contra hnot
  push Not at hnot
  let S : Finset (Fin N) := univ.filter fun j => c₁ j - c₂ j ≠ 0
  have hS : S.Nonempty := by
    obtain ⟨d, hd⟩ := hnot
    exact ⟨d, mem_filter.mpr ⟨mem_univ _, hd⟩⟩
  let m := S.max' hS
  have hm_mem : m ∈ S := max'_mem S hS
  have hm_ne : c₁ m - c₂ m ≠ 0 := (mem_filter.mp hm_mem).2
  have hcoeff : (∑ j : Fin N, C (c₁ j - c₂ j) * B j).coeff m.val =
      (c₁ m - c₂ m) * (B m).coeff m.val := by
    rw [finsetSum_coeff, Finset.sum_eq_single m]
    · rw [coeff_C_mul]
    · intro j _ hjm
      by_cases hj : c₁ j - c₂ j = 0
      · simp [hj]
      · have hle : j ≤ m := le_max' S j (mem_filter.mpr ⟨mem_univ _, hj⟩)
        have hlt : j.val < m.val := lt_of_le_of_ne hle (fun h => hjm (Fin.ext h))
        rw [coeff_C_mul, coeff_eq_zero_of_natDegree_lt (by rw [hdeg j]; exact hlt), mul_zero]
    · intro h; exact (h (mem_univ _)).elim
  rw [hsub, coeff_zero] at hcoeff
  have hlc : (B m).coeff m.val ≠ 0 := by
    rw [← hdeg m]
    exact leadingCoeff_ne_zero.mpr (hne m)
  exact (mul_ne_zero hm_ne hlc) hcoeff.symm

private theorem graded_spans {K : Type} [Field K] {N : ℕ} (B : Fin N → K[X])
    (hdeg : ∀ j : Fin N, (B j).natDegree = j.val) (hne : ∀ j : Fin N, B j ≠ 0) :
    ∀ d : ℕ, d < N → ∀ P : K[X], P.natDegree ≤ d →
      ∃ c : Fin N → K, ∑ j : Fin N, C (c j) * B j = P := by
  intro d
  induction d with
  | zero =>
    intro hN P hP
    let j0 : Fin N := ⟨0, hN⟩
    have hB0 : B j0 = C ((B j0).coeff 0) := eq_C_of_natDegree_le_zero (by rw [hdeg j0])
    have hlc : (B j0).coeff 0 ≠ 0 := by
      intro h0
      apply hne j0
      rw [hB0, h0, map_zero]
    refine ⟨Pi.single j0 (P.coeff 0 / (B j0).coeff 0), ?_⟩
    rw [Finset.sum_eq_single j0]
    · rw [Pi.single_eq_same]
      calc C (P.coeff 0 / (B j0).coeff 0) * B j0
          = C (P.coeff 0 / (B j0).coeff 0) * C ((B j0).coeff 0) := by rw [← hB0]
        _ = C (P.coeff 0 / (B j0).coeff 0 * (B j0).coeff 0) := C_mul.symm
        _ = C (P.coeff 0) := by rw [div_mul_cancel₀ _ hlc]
        _ = P := (eq_C_of_natDegree_le_zero hP).symm
    · intro j _ hj; rw [Pi.single_eq_of_ne hj, map_zero, zero_mul]
    · intro h; exact (h (mem_univ _)).elim
  | succ d ih =>
    intro hN P hP
    let jd : Fin N := ⟨d + 1, hN⟩
    have hlc : (B jd).coeff (d + 1) ≠ 0 := by
      have : (B jd).natDegree = d + 1 := hdeg jd
      rw [← this]
      exact leadingCoeff_ne_zero.mpr (hne jd)
    let α : K := P.coeff (d + 1) / (B jd).coeff (d + 1)
    let Q : K[X] := P - C α * B jd
    have hQdeg : Q.natDegree ≤ d := by
      rw [natDegree_le_iff_coeff_eq_zero]
      intro m hm
      simp only [Q, coeff_sub, coeff_C_mul]
      by_cases hmeq : m = d + 1
      · subst hmeq
        simp only [α, div_mul_cancel₀ _ hlc, sub_self]
      · have hgt : d + 1 < m := by omega
        rw [coeff_eq_zero_of_natDegree_lt (by omega : P.natDegree < m),
          coeff_eq_zero_of_natDegree_lt (by rw [hdeg jd]; exact hgt), mul_zero, sub_zero]
    obtain ⟨c, hc⟩ := ih (by omega) Q hQdeg
    refine ⟨fun j => c j + if j = jd then α else 0, ?_⟩
    have hsum : (∑ j : Fin N, C (c j + if j = jd then α else 0) * B j) =
        (∑ j : Fin N, C (c j) * B j) + C α * B jd := by
      simp only [map_add, add_mul, sum_add_distrib]
      congr 1
      rw [Finset.sum_eq_single jd]
      · simp
      · intro j _ hj; simp [hj]
      · intro h; exact (h (mem_univ _)).elim
    rw [hsum, hc]
    simp [Q]
def tailPoly (k : ℕ) (K : Type) [Field K] : Basis (EndRow k) K :=
  ⟨{ toFun := fun c => ∑ t : (EndRow k), C (c t) * NpolyK K k t.val
     map_add' := fun x y => by simp only [Pi.add_apply, map_add, add_mul, sum_add_distrib]
     map_smul' := fun r x => by
       simp only [Pi.smul_apply, smul_eq_mul, map_mul, RingHom.id_apply, mul_assoc, ← mul_sum,
         smul_eq_C_mul] }⟩

def middlePoly (k : ℕ) (K : Type) [Field K] : Basis (Middle k) K :=
  ⟨{ toFun := fun c => ∑ m : (Middle k), C (c m) * NpolyK K (2+k) (4 * m.1.val + m.2.val)
     map_add' := fun x y => by simp only [Pi.add_apply, map_add, add_mul, sum_add_distrib]
     map_smul' := fun r x => by
       simp only [Pi.smul_apply, smul_eq_mul, map_mul, RingHom.id_apply, mul_assoc, ← mul_sum,
         smul_eq_C_mul] }⟩

theorem tailPoly_apply (K : Type) [Field K] (c : (EndRow k) → K) :
    (tailPoly k K).poly c = ∑ t : (EndRow k), C (c t) * NpolyK K k t.val := by
  simp only [tailPoly, LinearMap.coe_mk, AddHom.coe_mk]

theorem middlePoly_apply (K : Type) [Field K] (c : (Middle k) → K) :
    (middlePoly k K).poly c = ∑ m : (Middle k), C (c m) * NpolyK K (2+k) (4 * m.1.val + m.2.val) := by
  simp only [middlePoly, LinearMap.coe_mk, AddHom.coe_mk]

attribute [local irreducible] NpolyK

private def midEquiv : (Middle k) ≃ Fin (2^(2+k)) :=
  finProdFinEquiv.trans (finCongr (by rw [pow_add, mul_comm]; rfl))

private theorem midEquiv_val (m : (Middle k)) : (midEquiv m).val = 4 * m.1.val + m.2.val := by
  change (finProdFinEquiv m).val = 4 * m.1.val + m.2.val
  simp only [finProdFinEquiv, Equiv.coe_fn_mk]
  omega

theorem tailPoly_degree {K : Type} [Field K] (h2 : (2 : K) ≠ 0) (c : (EndRow k) → K) :
    ((tailPoly k K).poly c).natDegree ≤ (2^k - 1) := by
  rw [tailPoly_apply]
  exact graded_deg (fun t : (EndRow k) => NpolyK K k t.val) (fun t => NpolyK_natDegree h2 t.isLt) c

theorem tailPoly_inj {K : Type} [Field K] (h2 : (2 : K) ≠ 0) :
    Function.Injective (tailPoly k K).poly := by
  intro c₁ c₂ h
  rw [tailPoly_apply, tailPoly_apply] at h
  exact graded_inj (fun t : (EndRow k) => NpolyK K k t.val)
    (fun t => NpolyK_natDegree h2 t.isLt) (fun t => NpolyK_ne_zero h2 t.isLt) h

theorem tailPoly_spans {K : Type} [Field K] (h2 : (2 : K) ≠ 0) (P : K[X]) (hP : P.natDegree ≤ (2^k - 1)) :
    ∃ c, (tailPoly k K).poly c = P := by
  obtain ⟨c, hc⟩ := graded_spans (fun t : (EndRow k) => NpolyK K k t.val)
    (fun t => NpolyK_natDegree h2 t.isLt) (fun t => NpolyK_ne_zero h2 t.isLt) (2^k - 1) (Nat.sub_lt (by positivity) Nat.one_pos) P hP
  exact ⟨c, (tailPoly_apply K c).trans hc⟩

theorem tailPoly_map {K₁ K₂ : Type} [Field K₁] [Field K₂] (f : K₁ →+* K₂) (c : (EndRow k) → K₁) :
    ((tailPoly k K₁).poly c).map f = (tailPoly k K₂).poly (fun t => f (c t)) := by
  rw [tailPoly_apply, tailPoly_apply, Polynomial.map_sum]
  refine sum_congr rfl fun t _ => ?_
  rw [Polynomial.map_mul, map_C, NpolyK_map]

theorem middlePoly_reindex (K : Type) [Field K] (c : (Middle k) → K) :
    (middlePoly k K).poly c = ∑ i : Fin (2^(2+k)), C (c (midEquiv.symm i)) * NpolyK K (2+k) i.val := by
  rw [middlePoly_apply, ← Equiv.sum_comp midEquiv]
  refine sum_congr rfl fun m _ => ?_
  rw [Equiv.symm_apply_apply, midEquiv_val]

theorem middlePoly_degree {K : Type} [Field K] (h2 : (2 : K) ≠ 0) (c : (Middle k) → K) :
    ((middlePoly k K).poly c).natDegree ≤ (2^(2+k) - 1) := by
  rw [middlePoly_reindex]
  exact graded_deg (fun i : Fin (2^(2+k)) => NpolyK K (2+k) i.val) (fun i => NpolyK_natDegree h2 i.isLt) _

theorem middlePoly_inj {K : Type} [Field K] (h2 : (2 : K) ≠ 0) :
    Function.Injective (middlePoly k K).poly := by
  intro c₁ c₂ h
  rw [middlePoly_reindex, middlePoly_reindex] at h
  have h' := graded_inj (fun i : Fin (2^(2+k)) => NpolyK K (2+k) i.val)
    (fun i => NpolyK_natDegree h2 i.isLt) (fun i => NpolyK_ne_zero h2 i.isLt) h
  ext m
  have := congrFun h' (midEquiv m)
  simpa only [Equiv.symm_apply_apply] using this

theorem middlePoly_spans {K : Type} [Field K] (h2 : (2 : K) ≠ 0) (P : K[X]) (hP : P.natDegree ≤ (2^(2+k) - 1)) :
    ∃ c, (middlePoly k K).poly c = P := by
  obtain ⟨c', hc'⟩ := graded_spans (fun i : Fin (2^(2+k)) => NpolyK K (2+k) i.val)
    (fun i => NpolyK_natDegree h2 i.isLt) (fun i => NpolyK_ne_zero h2 i.isLt) (2^(2+k) - 1) (Nat.sub_lt (by positivity) Nat.one_pos) P hP
  refine ⟨fun m => c' (midEquiv m), ?_⟩
  rw [middlePoly_reindex]
  simpa only [Equiv.apply_symm_apply] using hc'

theorem middlePoly_map {K₁ K₂ : Type} [Field K₁] [Field K₂] (f : K₁ →+* K₂) (c : (Middle k) → K₁) :
    ((middlePoly k K₁).poly c).map f = (middlePoly k K₂).poly (fun m => f (c m)) := by
  rw [middlePoly_apply, middlePoly_apply, Polynomial.map_sum]
  refine sum_congr rfl fun m _ => ?_
  rw [Polynomial.map_mul, map_C, NpolyK_map]

theorem middlePoly_decomp (K : Type) [Field K] (c : (Middle k) → K) :
    (middlePoly k K).poly c =
      ∑ a : Lane, lanePoly K a * ((tailPoly k K).poly (fun t => c (t, a))).comp (Dpoly K 2) := by
  rw [middlePoly_apply, Fintype.sum_prod_type_right]
  refine sum_congr rfl fun a _ => ?_
  rw [tailPoly_apply, Polynomial.sum_comp, Finset.mul_sum]
  refine sum_congr rfl fun t _ => ?_
  rw [splitBits, Polynomial.mul_comp, C_comp]
  ring

theorem middlePoly_localEval {K : Type} [Field K] (h2 : (2 : K) ≠ 0)
    {lx ly lz zn : K} (hlx : lx ≠ 0) (hly : ly ≠ 0) (hlz : lz ≠ 0)
    (y : Lane → K) (hy0 : y 0 = lx) (hy1 : y 1 = -lx) (hy2 : y 2 = -ly) (hy3 : y 3 = ly)
    (hzx : 2 * lx ^ 2 - 1 = lz) (hzy : 2 * ly ^ 2 - 1 = -lz)
    (hphi : ∀ k : Lane, (Dpoly K 2).eval (y k) = zn)
    (c : (Middle k) → K) (a : Lane) :
    inv₁Equiv h2 hlx hly hlz (fun i => ((middlePoly k K).poly c).eval (y i)) a =
      ((tailPoly k K).poly (fun t => c (t, a))).eval zn := by
  let h : Lane → K := fun b => ((tailPoly k K).poly (fun t => c (t, b))).eval zn
  have heval : (fun i => ((middlePoly k K).poly c).eval (y i)) = fwd₁Fun lx ly lz h := by
    ext ⟨k, hk⟩
    rw [middlePoly_decomp, eval_finsetSum, Fin.sum_univ_four]
    simp only [eval_mul, eval_comp, hphi, lanePoly_0, lanePoly_1, lanePoly_2, lanePoly_3,
      eval_one, eval_X, eval_sub, eval_pow, eval_C]
    have hcases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
    rcases hcases with rfl | rfl | rfl | rfl
    · change 1 * h 0 + y 0 * h 1 + (2 * y 0 ^ 2 - 1) * h 2 + y 0 * (2 * y 0 ^ 2 - 1) * h 3 = _
      rw [hy0, hzx]; simp [fwd₁Fun]
    · change 1 * h 0 + y 1 * h 1 + (2 * y 1 ^ 2 - 1) * h 2 + y 1 * (2 * y 1 ^ 2 - 1) * h 3 = _
      rw [hy1, neg_sq, hzx]; simp [fwd₁Fun]; ring
    · change 1 * h 0 + y 2 * h 1 + (2 * y 2 ^ 2 - 1) * h 2 + y 2 * (2 * y 2 ^ 2 - 1) * h 3 = _
      rw [hy2, neg_sq, hzy]; simp [fwd₁Fun]; ring
    · change 1 * h 0 + y 3 * h 1 + (2 * y 3 ^ 2 - 1) * h 2 + y 3 * (2 * y 3 ^ 2 - 1) * h 3 = _
      rw [hy3, hzy]; simp [fwd₁Fun]; ring
  rw [heval]
  exact congrFun (inv₁_fwd₁ h2 hlx hly hlz h) a


#print axioms tailPoly_spans
#print axioms middlePoly_spans
#print axioms middlePoly_localEval


end StarkGen.Domain
