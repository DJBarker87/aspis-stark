import StarkGen.FiatShamir.Discharge.PacketChecks

/-! The scalar update in each sumcheck is the value of the polynomial
in the book at the current challenge. -/
open V2.Sound V2.Sound.RO Polynomial Finset
open V2.Sound.IOP.Sequential (restore skip running)
open V2.Sound.RO.Exchange.Strict.Sequential (readF readG quad)
open StarkGen.Bytecode
open scoped Classical V2.Sound.Concrete
noncomputable section
namespace StarkGen.FiatShamir.Discharge.Rust

variable {K : Type} [Field K] {d : ℕ}

theorem horner (a : Fin d → K) (x : K) :
    (ofFn d a).eval x = (List.ofFn a).foldr (fun c y => c + x*y) 0 := by
  simp only [ofFn_eq_sum_monomial, eval_finsetSum, eval_monomial]
  induction d with
  | zero => simp
  | succ d ih =>
    rw [List.ofFn_succ, List.foldr_cons, Fin.sum_univ_succ, ← ih, mul_sum]
    simp [pow_succ, mul_left_comm, mul_comm]

theorem skip_values (a : Fin (d+1) → K) (x : K) :
    (skip a).val.eval x =
      a 0 + x*(0 + x*((List.ofFn fun j : Fin d => a j.succ).foldr (fun c y => c + x*y) 0)) := by
  rw [skip, horner, List.ofFn_succ, List.ofFn_succ]
  simp only [List.foldr_cons, Fin.val_zero, Fin.val_succ, Nat.add_one_ne_zero,
    Nat.succ.injEq, Nat.succ_sub_one, ite_false, ite_true]
  rfl

theorem restore_values (a : Fin (d+1) → K) (u x : K) :
    let cs := List.ofFn fun j : Fin d => a j.succ
    (restore (skip a) u).val.eval x =
      (a 0 :: (u - (2*a 0 + cs.sum)) :: cs).foldr (fun c y => c + x*y) 0 := by
  have sum (ys : List K) : ys.foldr (fun c y => c + y) 0 = ys.sum := by
    induction ys with
    | nil => rfl
    | cons c ys ih => rw [List.foldr_cons, ih, List.sum_cons]
  simp only [restore, V2.Sound.IOP.boundary, eval_add, eval_mul, eval_C, eval_X, skip_values,
    List.foldr_cons, zero_mul, one_mul, sum]
  ring

theorem decoded_coefficients (x : Bytes) (n : ℕ) (l : List F)
    (h : decodeFSlice x n = some l) :
    l = List.ofFn (fun i : Fin n => readF x i.val) := by
  have e : l = (List.range n).map (readF x) := by
    unfold decodeFSlice at h
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
    obtain ⟨_,_,_,_,he⟩ := h
    exact he.symm
  rw [e]
  apply List.ext_getElem
  · simp
  · intro i h₁ h₂
    simp

theorem round_value (x : Bytes) (u t v : F)
    (ok : roundEval x (d+1) u t = some v) :
    (restore (skip (d := d) fun j => readF x j.val) u).val.eval t = v := by
  unfold roundEval at ok
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at ok
  obtain ⟨_,_,cs,hcs,h⟩ := ok
  rw [decoded_coefficients x _ _ hcs, List.ofFn_succ] at h
  rw [restore_values]
  exact Option.some.inj h

theorem cert_value (x : Bytes) (u t : G) :
    (restore (quad x) u).val.eval t =
      (readG x 1 * t + (u - readG x 0 - readG x 0 - readG x 1))*t + readG x 0 := by
  rw [quad, restore_values]
  simp only [List.ofFn_succ, List.ofFn_zero, List.sum_cons, List.sum_nil,
    List.foldr_cons, List.foldr_nil, Fin.val_succ, Fin.val_zero]
  ring

#print axioms horner
#print axioms restore_values
#print axioms round_value
#print axioms cert_value
end StarkGen.FiatShamir.Discharge.Rust
