import StarkGen.Bytecode.Selectors
open Finset
noncomputable section
namespace StarkGen.Bytecode
variable {E : Type} [Field E] {d : Description}

theorem bit_split (n l a b : ℕ) (hl : l ≤ n) (hb : b < 2^l)
    (e : Env E) :
    selprodAt e.alpha 0 (n-l) a * selprodAt e.alpha (n-l) l b =
      eqRow e.alpha n (a * 2^l + b) := by
  have hh : (a*2^l+b) / 2^l = a := by
    rw [Nat.add_comm,Nat.add_mul_div_right _ _ (Nat.two_pow_pos _),Nat.div_eq_of_lt hb,Nat.zero_add]
  have hlo : (a*2^l+b) % 2^l = b := by simp [Nat.mod_eq_of_lt hb]
  unfold eqRow
  conv => rhs; arg 1; rw [← Nat.sub_add_cancel hl]
  rw [prod_range_add]
  congr 1
  · apply prod_congr rfl
    intro i hi
    have := mem_range.mp hi
    conv => lhs; rw [← hh,Nat.testBit_div_two_pow]
    rw [Nat.zero_add,show n-l-1-i+l = n-1-i by omega]
  · apply prod_congr rfl
    intro i hi
    have := mem_range.mp hi
    conv => lhs; rw [← hlo,Nat.testBit_mod_two_pow]
    simp only [show l-1-i < l by omega,decide_true,Bool.true_and,show n-1-(n-l+i)=l-1-i by omega]

theorem sumFlat {ι : Type} (l : List ι) (f : ι → List E) :
    (l.flatMap f).sum = (l.map fun i => (f i).sum).sum := by
  induction l <;> simp_all

theorem times_list (v : E) (l : List E) : v * l.sum = (l.map (v * ·)).sum := by
  induction l <;> simp_all [mul_add]

theorem list_times (l : List E) (v : E) : l.sum * v = (l.map (· * v)).sum := by
  induction l <;> simp_all [add_mul]

theorem sel_flat (e : Env E) (s : RowSet) (hs : rowSetOk d.shape.n s = true) :
    selSet d e s = (s.rows.map (eqRow e.alpha d.shape.n)).sum := by
  simp only [rowSetOk,splitOk,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at hs
  have hl := hs.1.1.1.1.1.1.1
  have hg := hs.1.1.2
  unfold selSet RowSet.rows
  rw [List.map_flatMap, sumFlat]
  refine congrArg List.sum (List.map_congr_left fun g hm => ?_)
  simp only [Group.rows,List.map_flatMap,sumFlat,List.map_map]
  rw [list_times]
  simp only [List.map_map]
  refine congrArg List.sum (List.map_congr_left fun a _ => ?_)
  simp only [Function.comp_apply, times_list, List.map_map]
  refine congrArg List.sum (List.map_congr_left fun b hb => ?_)
  exact bit_split _ _ _ _ hl ((hg _ hm).1.1.1.2 _ hb) e

theorem eq_row_bit {n k r : ℕ} (e : Env E) (hk : k < 2^n) (hr : r < 2^n)
    (hx : ∀ i : Fin n, e.alpha i.val = bitPt n r i) :
    eqRow e.alpha n k = if k = r then 1 else 0 := by
  rw [eqRow, ← Fin.prod_univ_eq_prod_range, ← eq_indicator hk hr]
  exact prod_congr rfl fun i _ => congrArg _ (hx i)

theorem set_bound (s : RowSet) (hs : rowSetOk d.shape.n s = true) {r : ℕ} (hr : r ∈ s.rows) :
    r < 2^d.shape.n := by
  simp only [rowSetOk,splitOk,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at hs
  obtain ⟨g,hg,hr⟩ := List.mem_flatMap.mp hr
  obtain ⟨a,ha,hr⟩ := List.mem_flatMap.mp hr
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hr
  have hl := hs.1.1.1.1.1.1.1
  have ag := hs.1.1.2 _ hg
  have h1 := ag.2 _ ha
  have h2 := ag.1.1.1.2 _ hb
  have h3 := Nat.mul_le_mul_right (2^s.nl) (show a+1 ≤ 2^(d.shape.n-s.nl) from h1)
  rw [Nat.add_mul,one_mul,← pow_add,Nat.sub_add_cancel hl] at h3
  omega

theorem active_bit (e : Env E) (s : RowSet) (hs : rowSetOk d.shape.n s = true) {r : ℕ}
    (hr : r ∈ s.rows) (hx : ∀ i : Fin d.shape.n, e.alpha i.val = bitPt d.shape.n r i) :
    selSet d e s = 1 := by
  rw [sel_flat e s hs]
  have nd : s.rows.Nodup := by simp only [rowSetOk,Bool.and_eq_true,decide_eq_true_eq] at hs; exact hs.2
  rw [← List.sum_toFinset _ nd]
  rw [sum_eq_single_of_mem r (List.mem_toFinset.mpr hr)]
  · rw [eq_row_bit e (set_bound s hs hr) (set_bound s hs hr) hx]; simp
  · intro k hk hn
    rw [eq_row_bit e (set_bound s hs (List.mem_toFinset.mp hk)) (set_bound s hs hr) hx]
    simp [hn]

#print axioms active_bit
end StarkGen.Bytecode
