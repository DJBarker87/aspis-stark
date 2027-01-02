import StarkGen.FiatShamir.Discharge.TableEval
import StarkGen.FiatShamir.Discharge.Attempts

/-! The denominator of a circle slot cancels the homogenisation factor.
The next digit is evaluated at the first double of the x-coordinate. -/
open V2.Sound V2.Sound.RO Finset Polynomial
open V2.Sound.Geom (lanePoly lanePoly_0 lanePoly_1 lanePoly_2 lanePoly_3
  Dpoly Dpoly_eval_succ NpolyK)
open V2.Sound.Record (excluded)
open StarkGen.Bytecode StarkGen.Domain
open scoped Classical V2.Sound.Concrete
noncomputable section
namespace StarkGen.FiatShamir.Discharge.Rust

variable {n : ℕ}

def factors {K : Type} [Field K] (x y : K) : Fin 4 → K := ![1,x,y,x*y]

theorem iter_eval (x : F) (i j : ℕ) :
    (Dpoly G j).eval (toG ((doubleX^[i]) x)) = toG ((doubleX^[i+j]) x) := by
  induction j with
  | zero => simp [Dpoly]
  | succ j ih =>
    rw [Dpoly_eval_succ,ih,← Nat.add_assoc,Function.iterate_succ_apply' doubleX (i+j)]
    simp only [doubleX,map_sub,map_mul,map_ofNat,map_pow,map_one]

private theorem lane_eval (x : F) (v : Fin 4) :
    (lanePoly G v).eval (toG x) = toG (factors x (doubleX x) v) := by
  fin_cases v <;> simp [lanePoly_0,lanePoly_1,lanePoly_2,lanePoly_3,factors,doubleX,map_ofNat]

private theorem middle_weight (x : F) (i : EndRow n) (v : Fin 4) :
    basisWeight (middlePoly n G) (toG (doubleX x)) (i,v) =
      basisWeight (tailPoly n G) (toG ((doubleX^[3]) x)) i *
        toG (factors (doubleX x) (doubleX (doubleX x)) v) := by
  have tail : basisWeight (tailPoly n G) (toG ((doubleX^[3]) x)) i =
      (NpolyK G n i.val).eval (toG ((doubleX^[3]) x)) := by
    rw [basisWeight,tailPoly_apply,sum_eq_single i]
    · simp
    · intro j _ ne; simp [Pi.single_eq_of_ne ne]
    · simp
  rw [tail,basisWeight,middlePoly_apply,sum_eq_single (i,v)]
  · simp only [Pi.single_eq_same,map_one,one_mul,splitBits,eval_mul,eval_comp,lane_eval]
    have h : (Dpoly G 2).eval (toG (doubleX x)) = toG ((doubleX^[3]) x) := iter_eval x 1 2
    rw [h,mul_comm]
  · intro j _ ne; simp [Pi.single_eq_of_ne ne]
  · simp

private theorem circle_weight (t : G) (nz : 1+t^2 ≠ 0) (m : Middle n) (u : Fin 4) :
    let x := (1-t^2)/(1+t^2)
    let y := 2*t/(1+t^2)
    basisWeight (circlePoly n G) t (m,u) / (1+t^2)^(lineDegree n*2+2) =
      basisWeight (middlePoly n G) (doubleX x) m * factors y x u := by
  intro x y
  rw [basisWeight,circlePoly_eval Geom.two_ne_zero_G _ nz]
  dsimp only
  rw [mul_comm ((1+t^2)^(lineDegree n*2+2)),mul_div_cancel_right₀ _ (pow_ne_zero _ nz)]
  have restrict (b : Fin 4) :
      (fun a : Middle n => (Pi.single (m,u) (1:G) : Full n → G) (a,b)) =
        if b = u then Pi.single m 1 else 0 := by
    funext a
    by_cases h : b = u <;> by_cases e : a = m <;> simp [h,e]
  rw [restrict,restrict,restrict,restrict]
  fin_cases u <;> simp [basisWeight,doubleX,x,y,factors] <;> ring

theorem scaled_circle (t : Outside excluded) (i : EndRow n) (v u : Fin 4) :
    let x := (parameter t).1
    let y := (parameter t).2
    basisWeight (circlePoly n G) (toG t.val) ((i,v),u) /
        toG ((1+t.val^2)^(lineDegree n*2+2)) =
      basisWeight (tailPoly n G) (toG ((doubleX^[3]) x)) i *
        toG (factors (doubleX x) (doubleX (doubleX x)) v) * toG (factors y x u) := by
  intro x y
  have nz : 1+t.val^2 ≠ 0 := by
    intro h
    apply V2.Sound.IOP.Payment.denominator t.val
    rw [h,zero_pow (by decide : 512 ≠ 0)]
  have nz' : 1+(toG t.val)^2 ≠ 0 := by
    intro h
    apply nz
    apply toG.injective
    rw [map_add,map_one,map_pow,map_zero]
    exact h
  have hx : (1-(toG t.val)^2)/(1+(toG t.val)^2) = toG x := by
    simp only [x,parameter,map_div₀,map_sub,map_add,map_pow,map_one]
  have hy : 2*toG t.val/(1+(toG t.val)^2) = toG y := by
    simp only [y,parameter,map_div₀,map_mul,map_ofNat,map_add,map_pow,map_one]
  have hd : doubleX (toG x) = toG (doubleX x) := by
    simp only [doubleX,map_sub,map_mul,map_pow,map_ofNat,map_one]
  rw [map_pow,map_add,map_one,map_pow,circle_weight _ nz']
  rw [hx,hy,hd,middle_weight]
  congr 1
  fin_cases u <;> simp [factors]

#print axioms iter_eval
#print axioms scaled_circle
end StarkGen.FiatShamir.Discharge.Rust
