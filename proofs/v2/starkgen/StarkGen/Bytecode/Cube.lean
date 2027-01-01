import StarkGen.Bytecode.Preserve

/-! The row order and contraction expansion generalise P8/Boolean and P8/Interp. -/
open Polynomial Finset
open scoped Classical
noncomputable section
namespace StarkGen.Bytecode
variable {E : Type} [Field E] {c : Config} {n : ℕ} {d : Description}

theorem dim (hv : validOk d = true) : 4 ≤ (cfgOf d).n := by
  have hn : shapeOk d.shape = true := by
    simp only [validOk, Bool.and_eq_true] at hv
    tauto
  simp only [shapeOk, Bool.and_eq_true, decide_eq_true_eq] at hn
  change 4 ≤ d.shape.n
  omega

theorem rows_pow (h : 4 ≤ c.n) : 2 ^ c.n = 2 ^ (c.n - 4) * 16 := by
  conv => lhs; rw [← Nat.sub_add_cancel h, pow_add]
  rfl

theorem row_lt (h : 4 ≤ c.n) (r : IOP.Row c) : rowIdx r < 2 ^ c.n := by
  rw [rows_pow h]
  unfold rowIdx
  omega

theorem row_inverse (r : IOP.Row c) : rowOf (rowIdx r) = r := by
  have hr := r.1.1.isLt
  simp only [Prod.ext_iff, Fin.ext_iff, rowOf, rowIdx]
  have he : (r.1.1.val * 4 + r.1.2.val) * 4 + r.2.val < 2 ^ (c.n - 4) * 16 := by omega
  rw [Nat.mod_eq_of_lt (show ((r.1.1.val * 4 + r.1.2.val) * 4 + r.2.val) / 16 < 2^(c.n-4) by omega)]
  exact ⟨⟨by omega,by omega⟩,by omega⟩

theorem index_inverse (h : 4 ≤ c.n) {k : ℕ} (hk : k < 2 ^ c.n) :
    rowIdx (rowOf (c := c) k) = k := by
  rw [rows_pow h] at hk
  simp only [rowIdx,rowOf,Nat.mod_eq_of_lt (show k / 16 < 2^(c.n-4) by omega)]
  omega

def bitsOf (n k : ℕ) (i : Fin n) := k.testBit (n-1-i.val)

theorem bits_inj {a b : ℕ} (ha : a < 2^n) (hb : b < 2^n)
    (h : bitsOf n a = bitsOf n b) : a = b := by
  apply Nat.eq_of_testBit_eq
  intro k
  by_cases lt : k < n
  · simpa only [bitsOf,show n-1-(n-1-k) = k by omega] using congrFun h ⟨n-1-k,by omega⟩
  · have le := Nat.pow_le_pow_right (by omega : 0 < 2) (show n ≤ k by omega)
    rw [Nat.testBit_lt_two_pow (ha.trans_le le),Nat.testBit_lt_two_pow (hb.trans_le le)]

def rowBits (h : 4 ≤ c.n) : IOP.Row c ≃ IOP.Bits c :=
  Equiv.ofBijective (fun r => bitsOf c.n (rowIdx r)) (by
    apply (Fintype.bijective_iff_injective_and_card _).mpr
    constructor
    · intro r s he
      have eq := bits_inj (row_lt h r) (row_lt h s) he
      exact (row_inverse r).symm.trans ((congrArg rowOf eq).trans (row_inverse s))
    · simp [IOP.Bits, IOP.Row, IOP.Mid, IOP.Tail, rows_pow h, mul_assoc])

theorem bool_row (h : 4 ≤ c.n) (b : IOP.Bits c) :
    bitPt c.n (rowIdx ((rowBits h).symm b)) = boolPt (E := E) b :=
  congrArg boolPt ((rowBits h).apply_symm_apply b)

theorem eq_indicator {a b : ℕ} (ha : a < 2^n) (hb : b < 2^n) :
    eqAt n (bitPt n b) a = (if a = b then 1 else 0 : E) := by
  by_cases he : a = b
  · subst b
    simp only [ite_true]
    apply prod_eq_one
    intro i _
    simp only [pick, bitPt]; split <;> simp
  · simp only [he, ite_false]
    have ne : bitsOf n a ≠ bitsOf n b := fun h => he (bits_inj ha hb h)
    obtain ⟨i,hi⟩ := Function.ne_iff.mp ne
    apply prod_eq_zero (mem_univ i)
    change pick (bitsOf n a i) (if bitsOf n b i then (1:E) else 0) = 0
    cases hx : bitsOf n a i <;> cases hy : bitsOf n b i <;> simp_all [pick]

def weightAt (y : Fin n → E) (k : ℕ) (b x : Fin n → Bool) (j : Fin n) : E :=
  if j.val < k then (if b j then y j else 1-y j) else if b j = x j then 1 else 0

theorem expand_contract (y : Fin n → E) (f : (Fin n → Bool) → E) (k : ℕ) (hk : k ≤ n)
    (x : Fin n → Bool) :
    contract y f k x = ∑ b, f b * ∏ j, weightAt y k b x j := by
  induction k generalizing x with
  | zero =>
    rw [contract,sum_eq_single x]
    · simp [weightAt]
    · intro b _ h
      obtain ⟨j,hj⟩ := Function.ne_iff.mp h
      rw [prod_eq_zero (mem_univ j) (by simp [weightAt,hj]),mul_zero]
    · simp
  | succ k ih =>
    have h : k < n := hk
    let i : Fin n := ⟨k,h⟩
    simp only [contract,dite_eq_left h,ih (by omega),← sum_sub_distrib,sum_mul,← sum_add_distrib]
    apply sum_congr rfl
    intro b _
    have e (d : Bool) : (∏ j, weightAt y k b (Function.update x i d) j) =
        (if b i = d then 1 else 0) * ∏ j ∈ univ.erase i, weightAt y (k+1) b x j := by
      rw [← mul_prod_erase _ _ (mem_univ i)]
      congr 1
      · simp [weightAt,show i.val = k from rfl]
      · apply prod_congr rfl
        intro j hj
        have ne := (mem_erase.mp hj).1
        have v : j.val ≠ k := fun hh => ne (Fin.ext hh)
        simp only [weightAt,Function.update_of_ne ne,show j.val < k ↔ j.val < k+1 by omega]
    rw [e,e,← mul_prod_erase _ (weightAt y (k+1) b x) (mem_univ i)]
    rw [weightAt, ite_eq_left (show i.val < k+1 from Nat.lt_succ_self _)]
    cases b i <;> simp [i] <;> ring

theorem combine_eval (θ : E) (l : List E) (hn : l.length = n) :
    combine θ l = (ofFn n (fun i => l.getD i.val 0)).eval θ := by
  subst n
  simp only [ofFn_eq_sum_monomial,eval_finsetSum,eval_monomial]
  induction l with
  | nil => simp [combine]
  | cons a l ih =>
    rw [combine, ih, List.length_cons, Fin.sum_univ_succ, mul_sum]
    simp [pow_succ, mul_left_comm, mul_assoc, mul_comm]

#print axioms rowBits
#print axioms expand_contract
end StarkGen.Bytecode
