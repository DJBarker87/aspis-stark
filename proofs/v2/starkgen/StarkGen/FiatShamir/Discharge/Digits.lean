import StarkGen.FiatShamir.Discharge.Coordinates
import StarkGen.FiatShamir.Discharge.Weights
import StarkGen.FiatShamir.Discharge.Instances

/-! Logical rows and coefficient digits in the current opening.
Evaluate the current-point contribution on the all-zero tail vertex.
Both fold challenges and the sumcheck point are explicit. -/

open V2.Sound
open V2.Sound.IOP (dual)
open StarkGen.Bytecode
open scoped Classical V2.Sound.Concrete

noncomputable section
namespace StarkGen.FiatShamir.Discharge
open Rust

/-- Logical row 64 has its only one in bit 6 (coordinate 3 of 10). -/
def at64 (j : Fin 10) : F := if j.val = 3 then 1 else 0

theorem logical_zero (k : Fin 4) :
    openW (c := cfgOf payD) .identity at64 ((0,0),k) = 0 := by
  have row : rowIdx (c := cfgOf payD) ((0,0),k) = k.val := Nat.zero_add _
  unfold openW eqAt
  rw [row]
  apply Finset.prod_eq_zero (Finset.mem_univ (3 : Fin 10))
  have h : k.val.testBit 6 = false := Nat.testBit_lt_two_pow (by omega)
  change pick (k.val.testBit 6) (1 : F) = 0
  rw [h]
  exact sub_self _

/-- The identity-opening term of the two dual folds in AirModel. -/
def logicalFold : G :=
  dual 0 (dual 1 (fun r : StarkGen.IOP.Row (cfgOf payD) =>
    Geom.eHom (openW (c := cfgOf payD) .identity at64 r))) 0

/-- Slot zero of the AIR used by the decoded theorem, at any OOD points. -/
theorem air_fold (pub : ℕ → F) (bit : ℕ → Bool) (ξ : F)
    (pts : Fin (cfgOf payD).k → F) :
    let D := StarkGen.Domain.geometry (cfgOf payD) (StarkGen.Domain.depthOf payD payR)
    let A := airOf payD pub bit ξ D (verifierZk payD)
    dual 0 (dual 1 (A.weight at64 pts ⟨0,by decide⟩)) 0 = logicalFold := rfl

theorem logical_fold_zero : logicalFold = 0 := by
  simp only [logicalFold, dual, zero_mul, zero_pow (by decide : 2 ≠ 0),
    zero_pow (by decide : 3 ≠ 0), add_zero, logical_zero, map_zero, mul_zero, zero_div]

theorem wire_term_one :
    openingTerm payD (List.ofFn at64) (1,0) (List.replicate 6 0) 1 0 = 1 := by
  let q := openingPoint .identity (List.ofFn at64)
  have h₁ : scaleG q 3 1 = 1 := by simp [scaleG]
  have h₂ : scaleG q 4 0 = 1 := by
    have hx : q.getD (q.length-1-2*4) 0 = 0 := by rfl
    have hy : q.getD (q.length-2-2*4) 0 = 0 := by rfl
    simp only [scaleG, hx, hy]
    simp
  have h₃ (i : ℕ) (hi : i ∈ Finset.range 6) :
      q.getD (10-1-2*payD.shape.tau.getD (2+i/2) 0-i%2) 0 = 0 := by
    have lt := Finset.mem_range.mp hi
    interval_cases i <;> rfl
  unfold openingTerm
  change scaleG q 3 1 * scaleG q 4 0 *
    toG ((∏ i ∈ Finset.range 6,
      (1 - (List.replicate 6 (0:F)).getD i 0 +
        q.getD (10-1-2*payD.shape.tau.getD (2+i/2) 0-i%2) 0 *
          (2*(List.replicate 6 (0:F)).getD i 0-1))) * (1:F)^(1+0)) = 1
  rw [h₁,h₂, Finset.prod_eq_one (fun i hi => by
    rw [h₃ i hi, zero_mul, add_zero]
    have lt := Finset.mem_range.mp hi
    interval_cases i <;> simp [List.getD])]
  simp

/-- The current opening contributes different weights before summing
the other opening and OOD terms. This comparison concerns the weight
functions, independently of the existence of a proof with these coins. -/
theorem payment_digit_order :
    Registered payD ∧ Scope payD ∧ payD.masked = false ∧
    payD.protocol.zk = true ∧ payD.shape.tau = [3,4,2,0,1] ∧
    openingTerm payD (List.ofFn at64) (1,0) (List.replicate 6 0) 1 0 / 16 ≠ logicalFold := by
  refine ⟨payR, payS, rfl, rfl, rfl, ?_⟩
  rw [wire_term_one, logical_fold_zero]
  have hM : (16:M) ≠ 0 := by decide
  have hF : (16:F) ≠ 0 := fun h => hM (toF.injective (by rw [map_ofNat,map_zero,h]))
  exact div_ne_zero one_ne_zero (fun h => hF (toG.injective (by rw [map_ofNat,map_zero,h])))

theorem payment_coordinate : logicalIndex payD 1 = 64 :=
  one_digit payD 0 (by decide)

theorem fib_coordinates :
    ∀ j < 4^(fibD.shape.n / 2), logicalIndex fibD j = j := by
  apply (direct_coordinates fibD).mpr
  intro i hi
  change i < 5 at hi
  interval_cases i <;> rfl

#print axioms payment_coordinate
#print axioms fib_coordinates
#print axioms air_fold
#print axioms logical_fold_zero
#print axioms wire_term_one
#print axioms payment_digit_order
end StarkGen.FiatShamir.Discharge
