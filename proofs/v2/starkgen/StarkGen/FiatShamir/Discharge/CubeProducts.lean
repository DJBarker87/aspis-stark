import StarkGen.Lines
import StarkGen.Bytecode.AirOf

/-! Evaluation of a product of bit weights and linear combinations
of these vectors in the last sumcheck. -/
open Polynomial Finset V2.Sound.Geom
open V2.Sound.IOP.Cube (lower sectionAt)
open StarkGen.Bytecode StarkGen.Domain
open scoped Classical
noncomputable section
namespace StarkGen.FiatShamir.Discharge.Rust
local notation "ev" => V2.Sound.IOP.Cube.evaluate
variable {K : Type} [Field K] {n : ℕ}

theorem cube_sum {J : Type} [Fintype J] (v : J → Fin (2^n) → K)
    (g : J → K) (r : Fin n → K) :
    ev n (fun i => ∑ j, v j i * g j) r = ∑ j, ev n (v j) r * g j := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [V2.Sound.IOP.Cube.evaluate]
    have e : lower (fun i => ∑ j, v j i * g j) (r 0) =
        fun i => ∑ j, lower (v j) (r 0) i * g j := by
      funext i
      simp only [V2.Sound.IOP.Cube.lower,sectionAt,eval_add,eval_C,eval_mul,eval_X,
        ← sum_sub_distrib,sum_mul,← sum_add_distrib]
      exact sum_congr rfl fun j _ => by ring
    rw [e,ih]
    rfl

def bitProduct (v : ℕ → K) (n i : ℕ) : K :=
  ∏ j ∈ range n, if i.testBit j then v j else 1

theorem product_step (v : ℕ → K) (n i : ℕ) :
    bitProduct v (n+1) i = (if i%2 = 1 then v 0 else 1) *
      bitProduct (fun j => v (j+1)) n (i/2) := by
  unfold bitProduct
  rw [prod_range_succ']
  simp only [Nat.testBit_succ, Nat.testBit_zero, decide_eq_true_eq]
  ring

theorem cube_product (v : ℕ → K) (r : ℕ → K) (n : ℕ) (z : K) :
    ev n (fun i => bitProduct v n i.val * z) (fun i => r i.val) =
      (∏ j ∈ range n, (1+r j*(v j-1))) * z := by
  induction n generalizing v r z with
  | zero => simp [V2.Sound.IOP.Cube.evaluate,bitProduct]
  | succ n ih =>
    have e : lower (n := n) (fun i => bitProduct v (n+1) i.val * z) (r 0) =
        fun i => bitProduct (fun j => v (j+1)) n i.val * ((1+r 0*(v 0-1))*z) := by
      funext i
      simp only [V2.Sound.IOP.Cube.lower,sectionAt,eval_add,eval_C,eval_mul,eval_X]
      change bitProduct v (n+1) (0+2*i.val)*z +
        (bitProduct v (n+1) (1+2*i.val)*z - bitProduct v (n+1) (0+2*i.val)*z)*r 0 = _
      rw [product_step,product_step v n (1+2*i.val),ite_eq_left (show (1+2*i.val)%2 = 1 by omega),
        ite_eq_right (show ¬ (0+2*i.val)%2 = 1 by omega),show (0+2*i.val)/2 = i.val by omega,
        show (1+2*i.val)/2 = i.val by omega]
      ring
    rw [V2.Sound.IOP.Cube.evaluate,Fin.val_zero,e,prod_range_succ']
    refine (ih (fun j => v (j+1)) (fun j => r (j+1)) _).trans ?_
    ring

theorem cube_basis (x : K) (r : ℕ → K) (n : ℕ) :
    ev n (basisWeight (tailPoly n K) x) (fun i => r i.val) =
      ∏ j ∈ range n, (1+r j*((Dpoly K j).eval x-1)) := by
  have e : basisWeight (tailPoly n K) x = fun i =>
      bitProduct (fun j => (Dpoly K j).eval x) n i.val * 1 := by
    funext i
    rw [basisWeight,tailPoly_apply,sum_eq_single i]
    · simp only [Pi.single_eq_same,map_one,one_mul,mul_one,NpolyK,eval_prod,bitProduct]
      refine prod_congr rfl fun j _ => ?_
      split <;> simp
    · intro j _ ne
      simp [Pi.single_eq_of_ne ne]
    · simp
  rw [e,cube_product,mul_one]

#print axioms cube_sum
#print axioms cube_product
#print axioms cube_basis
end StarkGen.FiatShamir.Discharge.Rust
