import StarkGen.FiatShamir.Discharge.Weights

/-! The equality table doubles in length at each step. A block
of consecutive entries corresponds to the variables eliminated first. -/
open V2.Sound V2.Sound.RO Finset Polynomial
open V2.Sound.RO.Exchange.Strict.Sequential (readG)
open scoped Classical V2.Sound.Concrete
noncomputable section
namespace StarkGen.FiatShamir.Discharge.Rust

private def doubleTable (t : List F) (x : F) :=
  t.map (fun a => a-a*x) ++ t.map (· * x)

private def blockDot (v : ℕ → G) (t : List F) (j : ℕ) :=
  ∑ k ∈ range t.length, v (j*t.length+k) * toG (t.getD k 0)

private theorem double_dot (v : ℕ → G) (t : List F) (x : F) (j : ℕ) :
    blockDot v (doubleTable t x) j =
      blockDot v t (2*j) + (blockDot v t (2*j+1) - blockDot v t (2*j)) * toG x := by
  have len : (doubleTable t x).length = t.length+t.length := by simp [doubleTable]
  unfold blockDot
  rw [len,sum_range_add,← sum_sub_distrib,sum_mul,← sum_add_distrib,← sum_add_distrib]
  apply sum_congr rfl
  intro k hk
  have h := mem_range.mp hk
  have lo : (doubleTable t x).getD k 0 = t.getD k 0 - t.getD k 0*x := by
    simp [doubleTable,List.getD,List.getElem?_append,h]
  have hi : (doubleTable t x).getD (t.length+k) 0 = t.getD k 0*x := by
    simp [doubleTable,List.getD,h]
  rw [lo,hi,map_sub,map_mul,
    show j*(t.length+t.length)+k = 2*j*t.length+k by ring,
    show j*(t.length+t.length)+(t.length+k) = (2*j+1)*t.length+k by ring]
  ring

private theorem blocks (v : ℕ → G) (n : ℕ) (r : Fin n → F) (t : List F) :
    blockDot v ((List.ofFn r).foldl doubleTable t) 0 =
      V2.Sound.IOP.Cube.evaluate n (fun j => blockDot v t j.val) (toG ∘ r) := by
  induction n generalizing t with
  | zero => rw [List.ofFn_zero,List.foldl_nil,V2.Sound.IOP.Cube.evaluate]; rfl
  | succ n ih =>
    rw [List.ofFn_succ,List.foldl_cons,ih,V2.Sound.IOP.Cube.evaluate]
    refine congrArg (fun u => V2.Sound.IOP.Cube.evaluate n u _) ?_
    funext j
    rw [double_dot]
    simp only [V2.Sound.IOP.Cube.lower,V2.Sound.IOP.Cube.sectionAt,eval_add,eval_mul,eval_C,eval_X,Function.comp_apply]
    change _ = blockDot v t (0+2*j.val) + (blockDot v t (1+2*j.val) -
      blockDot v t (0+2*j.val)) * toG (r 0)
    rw [zero_add,add_comm 1]

theorem equality_length {n : ℕ} (r : Fin n → F) :
    (equalityTables (List.ofFn r)).1.length = 2^n := by
  have len (xs t : List F) : (xs.foldl doubleTable t).length = 2^xs.length*t.length := by
    induction xs generalizing t with
    | nil => simp
    | cons x xs ih =>
      rw [List.foldl_cons,ih,List.length_cons,pow_succ]
      simp only [doubleTable,List.length_append,List.length_map]
      ring
  have h := len (List.ofFn r) [1]
  rw [List.length_ofFn,List.length_singleton,mul_one] at h
  exact h

theorem cube_dot (v : ℕ → G) {n : ℕ} (r : Fin n → F) :
    let eq := (equalityTables (List.ofFn r)).1
    V2.Sound.IOP.Cube.evaluate n (fun j => v j.val) (toG ∘ r) =
      ∑ j ∈ range eq.length, v j * toG (eq.getD j 0) := by
  have h := (blocks v n r [1]).symm
  simp [blockDot,List.getD] at h
  exact h

#print axioms equality_length
#print axioms cube_dot

theorem final_message (msg : Bytes) {n : ℕ} (r : Fin n → F) :
    finalMessageAtG msg (equalityTables (List.ofFn r)).1 =
      V2.Sound.IOP.Cube.evaluate n (fun j => readG msg j.val) (toG ∘ r) := by
  have h : ∀ (t : List F), blockDot (readG msg) t 0 = finalMessageAtG msg t := by
    intro t
    simp only [blockDot,zero_mul,zero_add,finalMessageAtG]
  refine (h _).symm.trans ((blocks (readG msg) n r [1]).trans ?_)
  simp [blockDot,List.getD]

#print axioms final_message
end StarkGen.FiatShamir.Discharge.Rust
