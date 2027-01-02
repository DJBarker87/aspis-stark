import StarkGen.Bytecode.Inputs

/-! The cut polynomial, in most significant coordinate order.
The two halves give the loop invariant of solmath-stark/src/masking.rs::below. -/
open Finset
noncomputable section
namespace StarkGen.Bytecode
variable {E : Type} [Field E] {n : ℕ} {d : Description}

def g (A : ℕ) (i : Fin n) : ℕ := if 2^(n-i.val) ∣ A then 0 else 1

private theorem low (x : Fin (n+1) → E) {a : ℕ} (ha : a ≤ 2^n) :
    below a x = (1-x 0) * below a (fun i : Fin n => x i.succ) := by
  rw [below,below,mul_sum]
  apply sum_congr rfl
  intro i hi
  rw [eqAt,Fin.prod_univ_succ]
  simp only [Fin.val_zero,Nat.add_sub_cancel,Nat.sub_zero,
    Nat.testBit_lt_two_pow ((mem_range.mp hi).trans_le ha),pick, Bool.false_eq_true,ite_false]
  congr 1
  apply prod_congr rfl
  intro j _
  simp [pick,show n-(j.val+1) = n-1-j.val by omega]

private theorem high (x : Fin (n+1) → E) {a : ℕ} (ha : a ≤ 2^n) :
    below (2^n+a) x = below (2^n) x + x 0 * below a (fun i : Fin n => x i.succ) := by
  simp only [below,sum_range_add,mul_sum]
  congr 1
  apply sum_congr rfl
  intro i hi
  rw [eqAt,Fin.prod_univ_succ]
  simp only [Fin.val_zero,Nat.add_sub_cancel,Nat.sub_zero,Nat.testBit_two_pow_add_eq,
    Nat.testBit_lt_two_pow ((mem_range.mp hi).trans_le ha),Bool.not_false,pick,ite_true]
  congr 1
  apply prod_congr rfl
  intro j _
  have hj := j.isLt
  simp only [Fin.val_succ, Nat.testBit_two_pow_add_gt (by omega : n-1-j.val < n),
    show n-(j.val+1) = n-1-j.val by omega,pick]

theorem below_full (x : Fin n → E) : below (2^n) x = 1 := by
  induction n with
  | zero => simp [below,eqAt]
  | succ n ih =>
    rw [pow_succ,mul_two,high x le_rfl,low x le_rfl,ih]
    ring

theorem below_half (x : Fin (n+1) → E) : below (2^n) x = 1 - x 0 := by
  rw [low x le_rfl,below_full,mul_one]

theorem below_step (A : ℕ) (h : A < 2^(n+1)) (x : Fin (n+1) → E) :
    below A x = stepBit (A.testBit n) (x 0)
      (below (A % 2^n) (fun i : Fin n => x i.succ)) := by
  by_cases l : A < 2^n
  · rw [Nat.testBit_lt_two_pow l,Nat.mod_eq_of_lt l,low x l.le]; rfl
  have b := Nat.testBit_of_two_pow_le_and_two_pow_add_one_gt (le_of_not_gt l) h
  rw [pow_succ] at h
  have u : A-2^n < 2^n := by omega
  rw [b,Nat.mod_eq_sub_mod (le_of_not_gt l),Nat.mod_eq_of_lt u,
    ← Nat.add_sub_of_le (le_of_not_gt l)] -- only the left endpoint is split
  rw [high x u.le,below_half]
  simp only [Nat.add_sub_cancel_left,stepBit,ite_true]
  ring

theorem below_degree (A : ℕ) (ha : A ≤ 2^n) (x : Fin n → E) (i : Fin n) :
    Slice (g A i) (fun t => below A (Function.update x i t)) := by
  induction n generalizing A with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    rcases ha.eq_or_lt with h | h
    · subst A; simp only [below_full]; exact Slice.const _
    by_cases zero : A = 0
    · subst A; simp only [below,range_zero,sum_empty]; exact Slice.const _
    simp only [below_step A h]
    induction i using Fin.cases with
    | zero =>
      have nd : ¬ 2^(n+1) ∣ A := fun e => h.not_ge (Nat.le_of_dvd (by omega) e)
      simp only [g, Fin.val_zero,Nat.sub_zero,nd,ite_false,Function.update_self,
        Function.update_of_ne (Fin.succ_ne_zero _)]
      have v : Slice 1 (fun t : E => t) := ⟨Polynomial.X,by simp,by simp⟩
      unfold stepBit
      cases A.testBit n
      · exact ((Slice.const 1).sub v).mul (Slice.const (n := 0) _)
      · exact (Slice.const 1).sub (v.mul (Slice.const (n := 0) _))
    | succ i =>
      have ht (t : E) : (fun j : Fin n => Function.update x i.succ t j.succ) =
          Function.update (fun j : Fin n => x j.succ) i t := by
        funext j
        by_cases e : j = i <;> simp [e]
      have dvd : 2^(n-i.val) ∣ 2^n := pow_dvd_pow _ (Nat.sub_le _ _)
      have eq : g A i.succ = g (A % 2^n) i := by
        simp only [g, Fin.val_succ,Nat.add_sub_add_right,Nat.dvd_mod_iff dvd]
      rw [eq]
      simp only [ht,Function.update_of_ne (Ne.symm (Fin.succ_ne_zero i))]
      have v := ih (A % 2^n) (Nat.mod_lt _ (by positivity)).le (fun j => x j.succ) i
      unfold stepBit
      cases A.testBit n
      · exact ((Slice.const (n := 0) _).mul v).mono (by simp)
      · exact (Slice.const 1).sub (((Slice.const (n := 0) _).mul
          ((Slice.const 1).sub v)).mono (by simp))

theorem valid_rows (hv : validOk d = true) (hm : d.masked = true) :
    orderedRows d.shape.n (intervals d) = true := by
  have fmt : formatOk d = true := by simp only [validOk,Bool.and_eq_true] at hv; tauto
  simp only [formatOk,Bool.and_eq_true,hm,Bool.not_true,Bool.false_or,prefixOk] at fmt
  exact fmt.2.1.1.1.1.1.2

theorem run_degree (rs : List (ℕ × ℕ)) (ok : orderedRows n rs = true)
    (x : Fin n → E) (i : Fin n) (m : ℕ) (charge : aligned rs (n-i.val) = false → 1 ≤ m) :
    Slice m (fun t => runGate rs (Function.update x i t)) := by
  simp only [orderedRows,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at ok
  have cap (p) (hp : p ∈ rs) : g p.1 i ≤ m ∧ g p.2 i ≤ m := by
    cases h : aligned rs (n-i.val)
    · have := charge h; unfold g; split_ifs <;> omega
    · simp only [aligned,List.all_eq_true,Bool.and_eq_true,decide_eq_true_eq] at h
      simp [g,(h p hp).1,(h p hp).2]
  have bounds := ok.1
  clear charge ok
  induction rs with
  | nil => simp only [runGate,List.map_nil,List.sum_nil]; exact Slice.const _
  | cons p ps ih =>
    obtain ⟨l,u⟩ := bounds p List.mem_cons_self
    obtain ⟨a,b⟩ := cap p List.mem_cons_self
    exact (((below_degree p.2 u.le x i).mono b).sub
      ((below_degree p.1 (l.trans u).le x i).mono a)).add
        (ih (fun q h => cap q (List.mem_cons_of_mem p h))
          (fun q h => bounds q (List.mem_cons_of_mem p h)))

#print axioms below_step
#print axioms below_half
#print axioms below_full
#print axioms below_degree
#print axioms run_degree
end StarkGen.Bytecode
