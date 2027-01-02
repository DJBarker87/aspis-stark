import StarkGen.Bytecode.PrefixRank

/-! Exact guard frequency. The first space may consist of complete
challenge block streams restricted to successful OOD and query sampling.
The second supplies the independent four multiplier blocks. -/
noncomputable section
namespace StarkGen.Zk.Prefix
open Bytecode Finset
open V2.Sound (M F)
open scoped Classical V2.Sound.Concrete

def count {Ω : Type} [Fintype Ω] (p : Ω → Prop) : ℕ := (univ.filter p).card

theorem count_joint {Ω U : Type} [Fintype Ω] [Fintype U] (p : Ω → Prop) (q : U → Prop) :
    count (fun x : Ω × U => p x.1 ∧ q x.2) = count p * count q := by
  unfold count
  rw [← card_product]
  congr 1
  ext x
  simp

theorem count_compl {Ω : Type} [Fintype Ω] (p : Ω → Prop) :
    count (fun x => ¬ p x) = Fintype.card Ω - count p := by
  unfold count
  rw [← card_univ,← card_sdiff_of_subset (filter_subset _ _)]
  congr 1
  ext
  simp

abbrev UV := (F × F) × (F × F)
variable {d : Description} {Ω U : Type} [Fintype Ω] [Fintype U]
    (reg : Registered d) (draw : Ω → Draw (cfgOf d) M F) (uv : U → UV)

theorem guard_count :
    count (fun x : Ω × U => ¬ guard reg { draw x.1 with uv := uv x.2 }) =
      Fintype.card Ω * Fintype.card U -
        count (fun a => rankTest reg (draw a)) * count (fun u => basisTest (uv u)) := by
  rw [count_compl,Fintype.card_prod,← count_joint]
  congr 1
  apply congrArg count
  funext x
  exact propext and_comm

theorem failure_probability [Nonempty Ω] [Nonempty U] :
    (count (fun x : Ω × U => ¬ guard reg { draw x.1 with uv := uv x.2 }) : ℚ) /
        Fintype.card (Ω × U) =
    1 - (count (fun a => rankTest reg (draw a)) / (Fintype.card Ω : ℚ)) *
        (count (fun u => basisTest (uv u)) / (Fintype.card U : ℚ)) := by
  have le (α : Type) [Fintype α] (p : α → Prop) : count p ≤ Fintype.card α :=
    card_le_univ _
  rw [guard_count reg draw uv,Fintype.card_prod,Nat.cast_sub
    (Nat.mul_le_mul (le _ _) (le _ _)),Nat.cast_mul,Nat.cast_mul]
  have ho : (Fintype.card Ω : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hu : (Fintype.card U : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  field_simp

/-- Number of passing ordered pairs in the unbiased field experiment. -/
theorem basis_count {L : Type} [Field L] [Fintype L] :
    count (fun x : (L × L) × (L × L) => x.1.1 * x.2.2 ≠ x.1.2 * x.2.1) =
      (Fintype.card L ^ 2 - 1) * (Fintype.card L ^ 2 - Fintype.card L) := by
  let n := Fintype.card L
  have row (a b : L) :
      (∑ y : L × L, if a * y.2 ≠ b * y.1 then 1 else 0 : ℕ) =
      if (a,b) = (0,0) then 0 else n^2-n := by
    have sub (c : L) : (∑ x : L, if x ≠ c then 1 else 0 : ℕ) = n-1 := by
      rw [← card_filter]
      have eq : univ.filter (fun x : L => x ≠ c) = univ.erase c := by ext; simp
      rw [eq,card_erase_of_mem (mem_univ c),card_univ]
    have ar : n * (n-1) = n^2-n := by rw [Nat.mul_sub,Nat.mul_one,sq]
    by_cases ha : a = 0
    · subst a
      by_cases hb : b = 0
      · simp [hb]
      rw [Fintype.sum_prod_type,sum_comm]
      simp only [zero_mul,ne_eq,eq_comm (a := (0:L)) (b := b * _),mul_eq_zero,hb,
        false_or,Prod.mk.injEq,and_false,ite_false,ne_eq]
      simp [n,← ar]
      simpa [n] using sub 0
    · have e (x y : L) : a*y ≠ b*x ↔ y ≠ b*x/a := by
        rw [ne_eq,ne_eq,eq_div_iff ha,mul_comm y]
      rw [Fintype.sum_prod_type]
      simp only [e,sub,Prod.mk.injEq,ha,false_and,ite_false,sum_const,card_univ,
        smul_eq_mul]
      exact ar
  unfold count
  rw [card_filter,Fintype.sum_prod_type]
  trans ∑ x : L × L, if x = (0,0) then 0 else n^2-n
  · apply sum_congr rfl
    rintro ⟨a,b⟩ _
    refine Eq.trans ?_ (row a b)
    apply sum_congr rfl
    intro y _
    dsimp only
    split_ifs <;> rfl
  rw [← sum_filter_of_ne (p := fun x : L × L => x ≠ (0,0)) (by intro x _ h e; exact h (ite_eq_left e))]
  have e : univ.filter (fun x : L × L => x ≠ (0,0)) = univ.erase (0,0) := by ext; simp
  rw [e]
  rw [sum_congr rfl (g := fun _ => n^2-n) (fun x hx => ite_eq_right (mem_erase.mp hx).1)]
  simp [n,card_erase_of_mem,sq]

#print axioms guard_count
#print axioms failure_probability
#print axioms basis_count
end StarkGen.Zk.Prefix
