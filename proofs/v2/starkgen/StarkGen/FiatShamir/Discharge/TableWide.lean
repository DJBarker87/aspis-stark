import StarkGen.FiatShamir.Discharge.TableCircle

/-! The four-term dot product for digit i uses the Chebyshev factors
at doubles 2i+3 and 2i+4 of the sampled x-coordinate. -/
open V2.Sound V2.Sound.RO Finset
open V2.Sound.Record (excluded)
open StarkGen.Bytecode StarkGen.Domain
open scoped Classical V2.Sound.Concrete
noncomputable section
namespace StarkGen.FiatShamir.Discharge.Rust

def wideDigits (levels : ℕ) (p : F × F) : List Digit :=
  (List.range levels).map fun i =>
    let x := if i = 0 then p.2 else (doubleX^[2*i-1]) p.1
    factors x (if i = 0 then p.1 else doubleX x)

def wideTail (wf ds : List Digit) :=
  ∏ i ∈ range ds.length, ∑ k : Fin 4, ds.getD i 0 k * wf.getD (i+2) 0 k

private theorem digit_dot (r : List F) (i : ℕ) (h : i < r.length/2) (x y : F) :
    (∑ k : Fin 4, (equalityTables r).2.getD i 0 k * factors x y k) =
      (1+r.getD (2*i) 0*(x-1)) * (1+r.getD (2*i+1) 0*(y-1)) := by
  rw [Fin.sum_univ_four]
  simp [equalityTables,List.getD,h,factors]
  ring

theorem wide_tail (levels : ℕ) (p : F × F) (r : List F)
    (len : levels = 2 + r.length/2) (even : r.length%2 = 0) :
    wideTail (wideDigits levels p) (equalityTables r).2 =
      ∏ j ∈ range r.length, (1+r.getD j 0*((doubleX^[3+j]) p.1-1)) := by
  let v := fun j => 1+r.getD j 0*((doubleX^[3+j]) p.1-1)
  have e := (pair_prod v (r.length/2)).symm
  rw [show 2*(r.length/2) = r.length by omega] at e
  refine Eq.trans ?_ e
  rw [wideTail,show (equalityTables r).2.length = r.length/2 by simp [equalityTables]]
  refine prod_congr rfl fun i hi => ?_
  have h := mem_range.mp hi
  have dig : (wideDigits levels p).getD (i+2) 0 =
      factors ((doubleX^[3+2*i]) p.1) ((doubleX^[3+(2*i+1)]) p.1) := by
    rw [show 3+(2*i+1) = (3+2*i)+1 by omega,Function.iterate_succ_apply']
    simp [wideDigits,List.getD,show i+2 < levels by omega,show 2*(i+2)-1 = 3+2*i by omega]
  rw [dig,digit_dot r i h]

theorem wide_cube {n : ℕ} (levels : ℕ) (p : F × F) (r : Fin n → F)
    (len : levels = 2 + n/2) (even : n%2 = 0) :
    V2.Sound.IOP.Cube.evaluate n (basisWeight (tailPoly n G) (toG ((doubleX^[3]) p.1)))
      (toG ∘ r) =
    toG (wideTail (wideDigits levels p) (equalityTables (List.ofFn r)).2) := by
  let R := fun i => toG ((List.ofFn r).getD i 0)
  have hr : toG ∘ r = fun i => R i.val := by funext i; simp [R,List.getD]
  rw [hr,cube_basis _ R,wide_tail levels p _ (by simpa using len) (by simpa using even),
    List.length_ofFn,map_prod]
  refine prod_congr rfl fun j _ => ?_
  rw [iter_eval,map_add,map_one,map_mul,map_sub,map_one]

def outsideWeight (n : ℕ) (t : Outside excluded) (i : Full n) :=
  basisWeight (circlePoly n G) (toG t.val) i / toG ((1+t.val^2)^(lineDegree n*2+2))

def matrixFold (a b : G) (m : Fin 4 → Fin 4 → F) :=
  ∑ v : Fin 4, b^perm v * ∑ u : Fin 4, a^perm u * toG (m u v)

theorem wide_eval {n : ℕ} (a b : G) (r : Fin n → F) (levels : ℕ)
    (len : levels = 2+n/2) (even : n%2 = 0) (t : Outside excluded) :
    tableEval a b (toG ∘ r) (outsideWeight n t) =
      matrixFold a b (wideTerm (wideDigits levels (parameter t))
        (equalityTables (List.ofFn r)).2) / 16 := by
  let p := parameter t
  let wf := wideDigits levels p
  let u := factors p.2 p.1
  let v := factors (doubleX p.1) (doubleX (doubleX p.1))
  let tail := basisWeight (tailPoly n G) (toG ((doubleX^[3]) p.1))
  have h0 : wf.getD 0 0 = u := by
    simp [wf,u,wideDigits,List.getD,show 0 < levels by omega]
  have h1 : wf.getD 1 0 = v := by
    simp [wf,v,wideDigits,List.getD,show 1 < levels by omega]
  have split : outsideWeight n t =
      fun i => tail i.1.1 * (toG ∘ v) i.1.2 * (toG ∘ u) i.2 :=
    funext fun i => scaled_circle t i.1.1 i.1.2 i.2
  rw [split,table_product,wide_cube levels p r len even]
  change _ = matrixFold a b (wideTerm wf _) / 16
  congr 1
  unfold digitSum matrixFold
  rw [sum_mul]
  simp only [sum_mul,mul_sum,wideTerm,h0,h1,map_mul,Function.comp_apply,wideTail]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

#print axioms wide_tail
#print axioms wide_cube
#print axioms wide_eval
end StarkGen.FiatShamir.Discharge.Rust
