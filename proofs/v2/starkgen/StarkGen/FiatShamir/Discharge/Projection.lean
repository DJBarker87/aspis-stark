import StarkGen.FiatShamir.Discharge.FibreGeometry
import StarkGen.FiatShamir.Discharge.Residual

/-! The five checked inverses determine the two projections used in
joint_base_g and line_sums_and_cubic_g. -/
open V2.Sound V2.Sound.RO Finset
open StarkGen.Bytecode StarkGen.Domain
open scoped Classical V2.Sound.Concrete
noncomputable section
namespace StarkGen.FiatShamir.Discharge.Rust

private theorem flat_cell {K : Type} (z : K) (n k : ℕ) (f : ℕ → ℕ → K)
    (j : Fin n) (s : Fin k) :
    ((List.range k).flatMap (fun a => (List.range n).map (f a))).getD (s.val*n+j.val) z =
      f s.val j.val := by
  induction k with
  | zero => exact Fin.elim0 s
  | succ k ih =>
    have len : ((List.range k).flatMap (fun a => (List.range n).map (f a))).length = k*n := by
      simp [List.length_flatMap]
    rw [List.range_succ,List.flatMap_append,List.flatMap_singleton]
    by_cases he : s.val = k
    · rw [he,List.getD,List.getElem?_append_right (by omega),len,Nat.add_sub_cancel_left]
      simp [j.isLt]
    · have lt : s.val < k := by omega
      have b := Nat.mul_le_mul_right n lt
      rw [Nat.succ_mul] at b
      rw [List.getD,List.getElem?_append_left (by omega)]
      exact ih ⟨s.val,lt⟩

def circleScale (x y : F) (k : Fin 4) : F :=
  [1,y⁻¹,x⁻¹,x⁻¹*y⁻¹].getD k.val 0

theorem circle_projection (d : Description) (reg : Registered d)
    {qs : List ℕ} {hints : Bytes} {geo : Geometry}
    (ok : checkedGeometry d qs hints = some geo)
    (j : Fin (cfgOf d).q) (u : First (depthOf d reg)) (hq : qs.getD j.val 0 = idx u)
    (r : F) (k : Fin 4) :
    (projected (powersF r (cfgOf d).q) geo).circle.getD (k.val*(cfgOf d).q+j.val) 0 =
      r^j.val / 4 * circleScale (toF (fibrePt u).1) (toF (fibrePt u).2) k := by
  have h := (geometry_row d reg qs hints geo ok j u hq).1
  have len : (powersF r (cfgOf d).q).length = (cfgOf d).q := by simp [powersF]
  simp only [projected,len]
  rw [flat_cell _ _ _ _ j k,power_at,h]
  simp [circleScale,List.getD]

theorem line_projection (d : Description) (reg : Registered d)
    {qs : List ℕ} {hints : Bytes} {geo : Geometry}
    (ok : checkedGeometry d qs hints = some geo)
    (j : Fin (cfgOf d).q) (u : First (depthOf d reg)) (hq : qs.getD j.val 0 = idx u)
    (r : F) :
    (projected (powersF r (cfgOf d).q) geo).line.getD j.val (0,0) =
      (r^j.val / 4,r^j.val / 4 * (toF (lineZ u.1))⁻¹) := by
  have h := (geometry_row d reg qs hints geo ok j u hq).1
  have len : (powersF r (cfgOf d).q).length = (cfgOf d).q := by simp [powersF]
  simp only [projected,len,List.getD,List.getElem?_map,List.getElem?_range,j.isLt,
    Option.map_some,Option.getD_some]
  simp [powersF,List.getD] at h ⊢
  rw [h]
  simp

theorem circle_channel {K : Type} [Field K] (x y : K) (den v a : Fin 4 → K)
    (cancel : ∀ i, v i / den i = a i) (k : Fin 4) :
    Geom.inv₀Fun x y den v k =
      channels4 (a 0) (a 1) (a 2) (a 3) 1 1 k *
        ([1,y⁻¹,x⁻¹,x⁻¹*y⁻¹].getD k.val 0 / 4) := by
  fin_cases k <;> simp [Geom.inv₀Fun,cancel,channels4,List.getD,div_eq_mul_inv] <;> ring_nf <;> simp

theorem line_channel {K : Type} [Field K] (x y z : K) (v : Fin 4 → K) (k : Fin 4) :
    Geom.inv₁Fun x y z v k =
      channels4 (v 0) (v 1) (v 2) (v 3) x⁻¹ y⁻¹ k *
        (if k.val < 2 then 1/4 else 1/4*z⁻¹) := by
  fin_cases k <;> simp [Geom.inv₁Fun,channels4,div_eq_mul_inv] <;> ring_nf <;> simp

theorem cubic_sum {n : ℕ} (z : G) (v : Fin 4 → Fin n → G) (r : Fin n → G) :
    cubicG z (fun k => ∑ i, v k i * r i) =
      ∑ i, mix v z i * r i := by
  simp only [cubicG,sum_mul,← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  change _ = (∑ j : Fin 4, z^j.val * v j i) * r i
  rw [Fin.sum_univ_four]
  norm_num
  ring

#print axioms circle_projection
#print axioms line_projection
#print axioms circle_channel
#print axioms line_channel
#print axioms cubic_sum
end StarkGen.FiatShamir.Discharge.Rust
