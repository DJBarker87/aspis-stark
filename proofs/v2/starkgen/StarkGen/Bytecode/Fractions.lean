import StarkGen.Bytecode.Cube

/-! The residue identity of P6/Residues at arbitrary field and link count,
and the pointwise consequence of the cleared bytecode equation. -/
noncomputable section
namespace StarkGen.Bytecode
open Polynomial Finset
open scoped Classical
open StarkGen.IOP
namespace Fractions
variable {c : Config} {F : Type} [Field F] (L : Links c F) (z : F × F)

def reciprocal (v : Fin c.links → F[X]) :=
  ∑ i ∈ L.enabled, (z.2 - (v i).eval z.1)⁻¹

attribute [local irreducible] Links.guard Links.factor
theorem safeAux {K : Type} [Field K] (L : Links c K) (z : K × K) (s : Finset (Fin c.links))
    (h : (X * ∏ j ∈ s, L.factor z.1 j).eval z.2 ≠ 0) :
    z.2 ≠ 0 ∧ ∀ i ∈ s, z.2 - (L.src i).eval z.1 ≠ 0 ∧ z.2 - (L.dst i).eval z.1 ≠ 0 := by
  rw [eval_mul,eval_X,eval_prod,mul_ne_zero_iff,prod_ne_zero_iff] at h
  refine ⟨h.1,fun i hi => ?_⟩
  simpa only [Links.factor,eval_mul,eval_sub,eval_X,eval_C,mul_ne_zero_iff] using h.2 i hi

theorem safe (h : (L.guard z.1).eval z.2 ≠ 0) :
    z.2 ≠ 0 ∧ ∀ i, z.2 - (L.src i).eval z.1 ≠ 0 ∧ z.2 - (L.dst i).eval z.1 ≠ 0 := by
  unfold Links.guard at h
  obtain ⟨a,b⟩ := safeAux L z univ h
  exact ⟨a,fun i => b i (mem_univ _)⟩

theorem residues (v : Fin c.links → F[X]) (h : ∀ i, z.2 - (v i).eval z.1 ≠ 0) :
    (L.residues z.1 v).eval z.2 = (Links.roots (L.values z.1 v)).eval z.2 *
      reciprocal L z v := by
  unfold reciprocal
  rw [← sum_fiberwise_of_maps_to (g := fun i => (v i).eval z.1)
    (t := L.values z.1 v) (fun i hi => mem_image_of_mem _ hi)]
  rw [Links.residues,eval_finsetSum,Finset.mul_sum]
  apply sum_congr rfl
  intro x hx
  have nz : z.2 - x ≠ 0 := by
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    exact h i
  have eq : (∑ i ∈ L.enabled.filter (fun i => (v i).eval z.1 = x),
      (z.2 - (v i).eval z.1)⁻¹) = (L.mult z.1 v x : F) * (z.2-x)⁻¹ := by
    apply (sum_congr rfl (g := fun _ => (z.2-x)⁻¹)
      (fun i hi => by rw [(mem_filter.mp hi).2])).trans
    rw [sum_const,nsmul_eq_mul]
    rfl
  rw [eq,eval_mul,eval_C,Links.roots,Links.roots,← mul_prod_erase _ _ hx,
    eval_mul,eval_sub,eval_X,eval_C]
  field_simp

theorem quotient (h : (L.guard z.1).eval z.2 ≠ 0) :
    (L.numerator z.1).eval z.2 = (L.reduced z.1).eval z.2 *
      (reciprocal L z L.src - reciprocal L z L.dst) := by
  rw [Links.numerator,Links.reduced,eval_sub,eval_mul,eval_mul,eval_mul,
    residues _ _ _ (fun i => ((safe L z h).2 i).1),
    residues _ _ _ (fun i => ((safe L z h).2 i).2)]
  ring

#print axioms safeAux
#print axioms safe
#print axioms residues
#print axioms quotient
end Fractions
variable {E : Type} [Field E]

theorem cofactor_sum (s : Finset ℕ) (δ w : ℕ → E) (hn : ∀ i, δ i ≠ 0) :
    (∑ i ∈ s, w i * ∏ j ∈ s.erase i, δ j) = (∏ j ∈ s, δ j) * ∑ i ∈ s, w i * (δ i)⁻¹ := by
  rw [mul_sum]
  refine sum_congr rfl fun i hi => ?_
  rw [← mul_prod_erase _ _ hi]
  have := hn i
  field_simp

theorem logup_row (tb : Table) (v w : ℕ → E) (act chi h : E)
    (hn : ∀ i, chi - v i ≠ 0) (hz : logupFinal tb v w act chi h = 0) :
    act * h = act * ((∑ i ∈ range tb.nP, w i * (chi - v i)⁻¹) -
      ∑ i ∈ Ico tb.nP (tb.nP + tb.nC), w i * (chi - v i)⁻¹) := by
  by_cases ha : act = 0
  · simp [ha]
  let δ := fun i => chi - v i
  let p := range tb.nP
  let c := Ico tb.nP (tb.nP + tb.nC)
  have hp : (∏ i ∈ p, δ i) ≠ 0 := prod_ne_zero_iff.mpr fun i _ => hn i
  have hc : (∏ i ∈ c, δ i) ≠ 0 := prod_ne_zero_iff.mpr fun i _ => hn i
  change act * (∏ i ∈ p, δ i) * (∏ i ∈ c, δ i) * _ = 0 at hz
  have eq := (mul_eq_zero.mp hz).resolve_left (mul_ne_zero (mul_ne_zero ha hp) hc)
  rw [cofactor_sum p δ w hn, cofactor_sum c δ w hn] at eq
  apply congrArg (act * ·)
  apply mul_left_cancel₀ (mul_ne_zero hp hc)
  linear_combination eq

#print axioms logup_row
end StarkGen.Bytecode
