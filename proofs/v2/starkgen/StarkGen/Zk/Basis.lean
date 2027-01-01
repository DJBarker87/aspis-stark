import StarkGen.Zk.Batch
import Mathlib.Tactic.Ring

/-! Construct the batch equivalence from the guard's two-by-two test.
Use a pair of F vectors for the low and high coordinates of a G vector. -/
noncomputable section
namespace StarkGen.Zk
set_option autoImplicit false

variable {F K : Type} [Field F]

/-- Multipliers (a,b) and (c,d) in the public quadratic basis. -/
def uvBasis (a b c d : F) (ok : a * d ≠ b * c) :
    (K → F) × (K → F) ≃+ (K → F) × (K → F) where
  toFun x := (fun j => a * x.1 j + c * x.2 j, fun j => b * x.1 j + d * x.2 j)
  invFun y := (fun j => (d * y.1 j - c * y.2 j) / (a*d - b*c),
               fun j => (a * y.2 j - b * y.1 j) / (a*d - b*c))
  map_add' x y := by
    ext j <;> simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply] <;> ring
  left_inv x := by
    ext j <;> dsimp <;> apply (div_eq_iff (sub_ne_zero.mpr ok)).2 <;> ring
  right_inv y := by
    ext j <;> dsimp <;> rw [← mul_div_assoc, ← mul_div_assoc, ← add_div] <;>
      apply (div_eq_iff (sub_ne_zero.mpr ok)).2 <;> ring

#print axioms uvBasis
end StarkGen.Zk
