import StarkGen.Bytecode.PrefixProtocol

/-! Identify the abstract round coordinates with the actual Boolean
suffix sums of the additive mask plus the ordinary summand. -/
noncomputable section
namespace StarkGen.Zk.Prefix
open Bytecode Finset
open scoped Classical
variable {F : Type} [Field F] {n k : ℕ}

theorem mask_sum [Fintype F] (hf : Nat.card F = (2^31-1)^5) (m : Coeff F n k) :
    (∑ b : Fin n → Bool, evaluate (boolPt b) m) = (sampleRounds m).1 := by
  unfold evaluate
  rw [sum_comm]
  let p := fun (i : Fin n) (x : F) => m.1 i + ∑ j, m.2 i j * x^(j.val+1)
  rw [sum_congr rfl (fun i _ => cube_one hf i (p i)),← mul_sum]
  change _ = 2^(n-1) * (2 * ∑ i, m.1 i + ∑ i, ∑ j, m.2 i j)
  simp only [p,zero_pow (Nat.succ_ne_zero _),one_pow,mul_zero,mul_one,sum_const_zero,
    add_zero,sum_add_distrib,two_mul,add_assoc]

theorem mask_variation (two : (2:F) ≠ 0) (x : Fin n → F) (m : Coeff F n k)
    (i : Fin n) (y : F) :
    slice (fun r => evaluate r m) x i y - slice (fun r => evaluate r m) x i 0 =
      ∑ j, (sampleRounds m).2 i j * y^(j.val+1) := by
  let point := fun (b : Fin n → Bool) (z : F) (l : Fin n) =>
    if l.val < i.val+1 then Function.update x i z l else boolPt b l
  have diff (b : Fin n → Bool) : evaluate (point b y) m - evaluate (point b 0) m =
      ∑ j, m.2 i j * y^(j.val+1) := by
    rw [evaluate,evaluate,← sum_sub_distrib,sum_eq_single i]
    · simp [point]
    · intro l _ h
      simp [point,h]
    · simp
  change (∑ b, evaluate (point b y) m) / 2^(i.val+1) -
    (∑ b, evaluate (point b 0) m) / 2^(i.val+1) = _
  rw [← sub_div,← sum_sub_distrib,sum_congr rfl (fun b _ => diff b)]
  simp only [sum_const,card_univ,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin,
    nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat]
  change _ = ∑ j, (2:F)^(n-(i.val+1)) * m.2 i j * y^(j.val+1)
  simp only [mul_assoc,← mul_sum]
  apply (div_eq_iff (pow_ne_zero _ two)).2
  rw [show (2:F)^n = 2^(n-(i.val+1))*2^(i.val+1) by rw [← pow_add,Nat.sub_add_cancel i.isLt]]
  ring

theorem masked_slices [Fintype F] (hf : Nat.card F = (2^31-1)^5)
    (x : Fin n → F) (m : Coeff F n k) (f : (Fin n → F) → F)
    (v : Positive F n k) (z : F) (h : Slices f x v z) :
    let g := fun r => evaluate r m + f r
    let u := sampleRounds m + (0,v)
    level g x 0 = u.1 ∧ ∀ i, Interpolates k (slice g x i) (u.2 i) := by
  intro g u
  have two : (2:F) ≠ 0 := by simpa using natCast_ne_zero hf 2 (by decide) (by decide)
  constructor
  · simp [level,g,sum_add_distrib,h.vanishes,mask_sum hf,u]
  intro i
  obtain ⟨a,ha⟩ := h.interpolates i
  refine ⟨slice (fun r => evaluate r m) x i 0 + a,?_⟩
  intro y
  have splitSum : slice g x i y = slice (fun r => evaluate r m) x i y + slice f x i y := by
    simp only [slice,level,g,sum_add_distrib,add_div]
  rw [splitSum,ha]
  simp only [u,Prod.snd_add,Pi.add_apply,add_mul,sum_add_distrib]
  rw [← mask_variation two x m i y]
  ring

/-- The verifier's omitted linear coefficient is determined by the sum
of the two endpoints. Hence the sent constant and every running claim
come from the honest polynomial. -/
theorem wire_honest {c : Config} (two : (2:F) ≠ 0) (x : Fin c.n → F)
    (g : (Fin c.n → F) → F) (u : RoundsOf c F)
    (h : level g x 0 = u.1 ∧ ∀ i, Interpolates c.dR (slice g x i) (u.2 i)) :
    (∀ i ≤ c.n, running x u i = level g x i) ∧
    ∀ i y, slice g x i y = (wireRounds x u i).1 + ∑ j, u.2 i j * y^(j.val+1) := by
  have constant (i : Fin c.n) :
      ∀ y, slice g x i y = (level g x i.val - ∑ j, u.2 i j)/2 +
        ∑ j, u.2 i j * y^(j.val+1) := by
    obtain ⟨a,ha⟩ := h.2 i
    intro y
    rw [split_level two,ha,ha,ha]
    simp only [zero_pow (Nat.succ_ne_zero _),one_pow,mul_zero,mul_one,sum_const_zero,add_zero]
    field_simp
    ring
  have levels (i : ℕ) (hi : i ≤ c.n) : running x u i = level g x i := by
    induction i with
    | zero => exact h.1.symm
    | succ i ih =>
      let j : Fin c.n := ⟨i,hi⟩
      have hx : level g x (i+1) = slice g x j (x j) := by simp [slice,j]
      rw [running,dite_eq_left (show i < c.n from hi),ih (by omega),hx,constant]
      simp only [j,changeAt,mul_sub,mul_one_div,sum_sub_distrib,← sum_div]
      ring
  refine ⟨levels,fun i y => ?_⟩
  rw [constant,wireRounds,levels _ i.isLt.le]

#print axioms masked_slices
#print axioms wire_honest
end StarkGen.Zk.Prefix
