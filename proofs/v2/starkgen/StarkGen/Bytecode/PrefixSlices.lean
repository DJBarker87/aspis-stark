import StarkGen.Bytecode.PrefixRounds

/-! The honest recurrence from Boolean suffix sums and exact interpolation.
Summing over all bit strings repeats the first i coordinates 2^i times. -/
noncomputable section
namespace StarkGen.Zk.Prefix
open Bytecode Finset
variable {F : Type} [Field F] {n k : ℕ}

def level (f : (Fin n → F) → F) (x : Fin n → F) (i : ℕ) : F :=
  (∑ b : Fin n → Bool, f (fun j => if j.val < i then x j else boolPt b j)) / 2^i

def slice (f : (Fin n → F) → F) (x : Fin n → F) (i : Fin n) (z : F) :=
  level f (Function.update x i z) (i.val+1)

theorem split_level (two : (2:F) ≠ 0) (f : (Fin n → F) → F)
    (x : Fin n → F) (i : Fin n) :
    level f x i.val = slice f x i 0 + slice f x i 1 := by
  let flip := fun b : Fin n → Bool => Function.update b i (!b i)
  have inv : Function.Involutive flip := by intro b; simp [flip]
  let before := fun b : Fin n → Bool =>
    f (fun j => if j.val < i.val then x j else boolPt b j)
  let after := fun (z : F) (b : Fin n → Bool) =>
    f (fun j => if j.val < i.val+1 then Function.update x i z j else boolPt b j)
  have one (b : Fin n → Bool) : before b = after (boolPt b i) b := by
    apply congrArg f
    funext j
    by_cases h : j = i
    · subst j; simp
    · rw [Function.update_of_ne h]
      split_ifs <;> first | rfl | omega
  have other (b : Fin n → Bool) (z : F) : after z (flip b) = after z b := by
    apply congrArg f
    funext j
    by_cases h : j = i
    · subst j; simp
    · simp [boolPt,flip,h]
  have pair (b : Fin n → Bool) : before b + before (flip b) = after 0 b + after 1 b := by
    rw [one,one,other]
    cases h : b i <;> simp [boolPt,flip,h,add_comm]
  have eq : (∑ b, after 0 b) + (∑ b, after 1 b) = 2 * ∑ b, before b := by
    rw [← sum_add_distrib,sum_congr rfl (fun b _ => (pair b).symm),sum_add_distrib,two_mul]
    exact congrArg (_ + ·) (Equiv.sum_comp (inv.toPerm flip) before)
  change (∑ b, before b) / 2^i.val =
    (∑ b, after 0 b) / 2^(i.val+1) + (∑ b, after 1 b) / 2^(i.val+1)
  rw [← add_div,eq,pow_succ]
  field_simp

structure Slices (f : (Fin n → F) → F) (x : Fin n → F)
    (v : Positive F n k) (z : F) : Prop where
  vanishes : (∑ b : Fin n → Bool, f (boolPt b)) = 0
  interpolates : ∀ i, ∃ a : F, ∀ y, slice f x i y = a + ∑ j, v i j * y^(j.val+1)
  atPoint : f x = z

theorem honest_levels (two : (2:F) ≠ 0) {f : (Fin n → F) → F} {x : Fin n → F}
    {v : Positive F n k} {z : F} (h : Slices f x v z) :
    Honest x v z (level f x) := by
  constructor
  · simpa [level] using h.vanishes
  · intro i
    obtain ⟨a,ha⟩ := h.interpolates i
    have hx : level f x (i.val+1) = slice f x i (x i) := by simp [slice]
    rw [hx,split_level two,ha,ha,ha]
    simp only [changeAt,zero_pow (Nat.succ_ne_zero _),one_pow,mul_zero,mul_one,
      sum_const_zero,add_zero,mul_sub,mul_one_div,sum_sub_distrib,← sum_div]
    field_simp
    ring
  · have hn (b : Fin n → Bool) :
        (fun j : Fin n => if j.val < n then x j else boolPt b j) = x := by
      funext j; simp [j.isLt]
    simp only [level,hn,h.atPoint,sum_const,card_univ,Fintype.card_fun,Fintype.card_bool,
      Fintype.card_fin,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat]
    field_simp

#print axioms honest_levels
end StarkGen.Zk.Prefix
