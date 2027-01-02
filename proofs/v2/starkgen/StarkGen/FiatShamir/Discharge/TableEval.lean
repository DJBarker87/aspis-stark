import StarkGen.FiatShamir.Discharge.CubeProducts
import StarkGen.FiatShamir.Discharge.Weights

/-! Linearity of the last evaluation and the two dual folds. -/
open V2.Sound V2.Sound.RO Finset Polynomial
open V2.Sound.IOP (dual)
open V2.Sound.IOP.Cube (lower sectionAt)
open StarkGen.Domain StarkGen.Bytecode
open scoped Classical V2.Sound.Concrete
noncomputable section
namespace StarkGen.FiatShamir.Discharge.Rust
local notation "ev" => V2.Sound.IOP.Cube.evaluate

variable {n : ℕ} {J : Type} [Fintype J]

def tableEval (a b : G) (r : Fin n → G) (W : Full n → G) :=
  ev n (dual b (dual a W)) r

private theorem dual_linear {I : Type} (a : G) (v : J → I × Fin 4 → G) (g : J → G) :
    dual a (fun i => ∑ j, v j i * g j) = fun i => ∑ j, dual a (v j) i * g j := by
  funext i
  simp only [dual, mul_sum, ← sum_add_distrib, sum_div]
  exact sum_congr rfl fun j _ => by ring

theorem table_sum (a b : G) (r : Fin n → G) (v : J → Full n → G) (g : J → G) :
    tableEval a b r (fun i => ∑ j, v j i * g j) = ∑ j, tableEval a b r (v j) * g j := by
  unfold tableEval
  rw [dual_linear a v, dual_linear b (fun j => dual a (v j)), cube_sum]

theorem table_add (a b : G) (r : Fin n → G) (x y : Full n → G) :
    tableEval a b r (fun i => x i + y i) = tableEval a b r x + tableEval a b r y := by
  have h := table_sum a b r (fun j : Bool => if j then y else x) (fun _ => 1)
  simpa [Fintype.sum_bool,add_comm] using h

theorem cube_scale (r : Fin n → G) (v : EndRow n → G) (g : G) :
    ev n (fun i => v i * g) r = ev n v r * g := by
  simpa using cube_sum (fun _ : Unit => v) (fun _ => g) r

def digitSum (a : G) (v : Fin 4 → G) := ∑ u : Fin 4, a ^ perm u * v u

private theorem dual_digit {I : Type} (a : G) (x : I → G) (v : Fin 4 → G) :
    dual a (fun i => x i.1 * v i.2) = fun i => x i * (digitSum a v / 4) := by
  funext i
  rw [dual,digitSum,Fin.sum_univ_four]
  change (_ + _ + _ + _) / 4 = x i * ((a^0*v 0 + a^3*v 1 + a^2*v 2 + a^1*v 3) / 4)
  ring

theorem table_product (a b : G) (r : Fin n → G) (t : EndRow n → G) (u v : Fin 4 → G) :
    tableEval a b r (fun i => t i.1.1 * v i.1.2 * u i.2) =
      digitSum a u * digitSum b v * ev n t r / 16 := by
  unfold tableEval
  rw [dual_digit a (fun m : Middle n => t m.1 * v m.2) u]
  have e : (fun i : Middle n => t i.1 * v i.2 * (digitSum a u / 4)) =
      fun i => (t i.1 * (digitSum a u / 4)) * v i.2 := by
    funext i; ring
  rw [e,dual_digit b (fun i => t i * (digitSum a u / 4)) v,cube_scale,cube_scale]
  rw [show (16 : G) = 4 * 4 by norm_num]
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

theorem pair_prod {K : Type} [CommMonoid K] (f : ℕ → K) (k : ℕ) :
    (∏ i ∈ range (2*k), f i) = ∏ i ∈ range k, f (2*i) * f (2*i+1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ,prod_range_succ,prod_range_succ,ih,prod_range_succ,mul_assoc]

def pickProduct {K : Type} [Field K] (q : ℕ → K) (n i : ℕ) :=
  ∏ j ∈ range n, pick (i.testBit j) (q j)

theorem pick_step {K : Type} [Field K] (q : ℕ → K) (n i : ℕ) :
    pickProduct q (n+1) i = pick (i.testBit 0) (q 0) *
      pickProduct (fun j => q (j+1)) n (i/2) := by
  unfold pickProduct
  rw [prod_range_succ']
  simp only [Nat.testBit_succ, mul_comm]

theorem cube_pick {K : Type} [Field K] (q r : ℕ → K) (n : ℕ) (z : K) :
    ev n (fun i => pickProduct q n i.val * z) (fun i => r i.val) =
      (∏ j ∈ range n, (1-r j+q j*(2*r j-1))) * z := by
  induction n generalizing q r z with
  | zero => simp [V2.Sound.IOP.Cube.evaluate,pickProduct]
  | succ n ih =>
    have e : lower (n := n) (fun i => pickProduct q (n+1) i.val * z) (r 0) =
        fun i => pickProduct (fun j => q (j+1)) n i.val * ((1-r 0+q 0*(2*r 0-1))*z) := by
      funext i
      simp only [V2.Sound.IOP.Cube.lower,sectionAt,eval_add,eval_C,eval_mul,eval_X]
      change pickProduct q (n+1) (0+2*i.val)*z +
        (pickProduct q (n+1) (1+2*i.val)*z - pickProduct q (n+1) (0+2*i.val)*z)*r 0 = _
      rw [pick_step,pick_step q n (1+2*i.val),Nat.testBit_zero,Nat.testBit_zero,
        show (0+2*i.val)%2 = 0 by omega,show (1+2*i.val)%2 = 1 by omega,
        show (0+2*i.val)/2 = i.val by omega,show (1+2*i.val)/2 = i.val by omega]
      simp only [pick,decide_eq_true_eq,Nat.zero_ne_one,ite_false,ite_true]
      ring
    rw [V2.Sound.IOP.Cube.evaluate,Fin.val_zero,e,prod_range_succ']
    refine (ih (fun j => q (j+1)) (fun j => r (j+1)) _).trans ?_
    ring

#print axioms table_sum
#print axioms table_add
#print axioms table_product
#print axioms cube_pick
end StarkGen.FiatShamir.Discharge.Rust
