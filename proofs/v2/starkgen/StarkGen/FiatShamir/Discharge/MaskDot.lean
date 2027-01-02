import StarkGen.FiatShamir.Discharge.TableWeight
import StarkGen.FiatShamir.Discharge.MaskIndex

open V2.Sound V2.Sound.RO
open StarkGen.Bytecode
open scoped Classical V2.Sound.Concrete
noncomputable section
namespace StarkGen.FiatShamir.Discharge.Rust
open V2.Sound.Record (excluded)
open StarkGen.Domain Finset
open V2.Sound.IOP (dual)

private theorem dual_sum {X : Type} (a : G) (w : X × Fin 4 → G) (i : X) :
    dual a w i = (∑ u : Fin 4, a^perm u * w (i,u)) / 4 := by
  rw [dual,Fin.sum_univ_four]
  change _ = (a^0*w (i,0) + a^3*w (i,1) + a^2*w (i,2) + a^1*w (i,3)) / 4
  ring

theorem matrix_dot (a b : G) (w : ℕ → F) {n : ℕ} (r : Fin n → F) :
    let eq := (equalityTables (List.ofFn r)).1
    tableEval a b (toG ∘ r) (fun i => toG (w ((i.1.1.val*4+i.1.2.val)*4+i.2.val))) =
      matrixFold a b (fun u v => ∑ k ∈ range eq.length,
        w (16*k+4*v.val+u.val) * eq.getD k 0) / 16 := by
  intro eq
  let m := fun (k : ℕ) (u v : Fin 4) => w (16*k+4*v.val+u.val)
  let W := fun i : Full n => toG (w ((i.1.1.val*4+i.1.2.val)*4+i.2.val))
  have step : dual b (dual a W) = fun i : EndRow n => matrixFold a b (m i.val) / 16 := by
    funext i
    rw [dual_sum]
    simp only [dual_sum,← mul_div_assoc,← Finset.sum_div,← div_mul_eq_div_div]
    rw [show (4:G)*4 = 16 by norm_num]
    unfold matrixFold
    apply congrArg (· / (16 : G))
    refine sum_congr rfl fun v _ => congrArg (_ * ·) (sum_congr rfl fun u _ => ?_)
    simp only [W,m,show (i.val*4+v.val)*4+u.val = 16*i.val+4*v.val+u.val by omega]
  change V2.Sound.IOP.Cube.evaluate n (dual b (dual a W)) (toG ∘ r) = _
  rw [step,cube_dot (fun k => matrixFold a b (m k) / 16)]
  change (∑ k ∈ range eq.length, matrixFold a b (m k) / 16 * toG (eq.getD k 0)) =
    matrixFold a b (fun u v => ∑ k ∈ range eq.length, m k u v * eq.getD k 0) / 16
  simp only [matrixFold,map_sum,map_mul,mul_sum,sum_div,sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun v _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem mask_digit (u v : Fin 4) (j : ℕ) (eq : List F) (lt : j < eq.length*16) (x : F) :
    (∑ k ∈ range eq.length, (if j = 16*k+4*v.val+u.val then x else 0) * eq.getD k 0) =
      if j%4 = u.val ∧ (j/4)%4 = v.val then x * eq.getD (j/16) 0 else 0 := by
  rw [sum_eq_single_of_mem (j/16) (mem_range.mpr (by omega))]
  · split_ifs <;> first | rfl | omega | simp
  · intro k _ ne
    rw [ite_eq_right (show j ≠ 16*k+4*v.val+u.val by omega),zero_mul]

#print axioms matrix_dot
#print axioms mask_digit
end StarkGen.FiatShamir.Discharge.Rust
