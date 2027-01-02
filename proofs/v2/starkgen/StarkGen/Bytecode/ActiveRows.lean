import StarkGen.Bytecode.Total

/-! Addresses of Boolean openings. An XOR remains inside its aligned
run. A successor can also land on the run's exclusive upper endpoint. -/
noncomputable section
namespace StarkGen.Bytecode
open Finset
open scoped Classical
variable {d : Description} {F : Type} [Field F] {n : ℕ}

/-- Complement of the slices cleared by solmath-stark-prover/src/prefix.rs::padding. -/
def freeRow (d : Description) (j : ℕ) : Prop :=
  ∀ p ∈ intervals d, j < p.1 ∨ p.2 + (reserveNext d).toNat ≤ j

theorem active_mem {j : ℕ} (h : containsRow (intervals d) j = true) :
    ∃ p ∈ intervals d, p.1 ≤ j ∧ j < p.2 := by
  simpa only [containsRow,List.any_eq_true,Bool.and_eq_true,decide_eq_true_eq] using h

theorem occupied {j : ℕ} (h : containsRow (intervals d) j = true) : ¬ freeRow d j := by
  obtain ⟨p,hp,l,u⟩ := active_mem h
  intro f
  have := f p hp
  omega

private theorem carry (x k : ℕ) :
    (x+1).testBit k = if ∀ j < k, x.testBit j = true then !(x.testBit k) else x.testBit k := by
  induction k generalizing x with
  | zero => by_cases h : x % 2 = 1 <;> simp [h] <;> omega
  | succ k ih =>
    have eq : (∀ j < k+1, x.testBit j = true) ↔
        x.testBit 0 = true ∧ ∀ j < k, (x/2).testBit j = true := by
      constructor
      · intro h
        exact ⟨h 0 (by omega),fun j hj => by rw [← Nat.testBit_add_one]; exact h _ (by omega)⟩
      · rintro ⟨h,h'⟩ (_|j) hj
        · exact h
        · rw [Nat.testBit_add_one]; exact h' j (by omega)
    simp only [eq,Nat.testBit_add_one,Nat.testBit_zero,decide_eq_true_eq]
    by_cases b : x % 2 = 1
    · rw [show (x+1)/2 = x/2+1 by omega, ih]
      simp [b]
    · simp [b,show (x+1)/2 = x/2 by omega]

theorem successor_bits (x : ℕ) :
    succPt n (bitPt n x) = (bitPt n (x+1) : Fin n → F) := by
  funext i
  let k := n-1-i.val
  let prod := ∏ j : Fin n, if i < j then (bitPt n x j : F) else 1
  change bitPt n x i + prod - 2 * bitPt n x i * prod = _
  by_cases h : ∀ j < k, x.testBit j = true
  · have e : prod = 1 := by
      apply prod_eq_one
      intro j _
      split
      · rename_i hj
        simp [bitPt,h _ (by unfold k; omega : n-1-j.val < k)]
      · rfl
    rw [e]
    unfold k at h
    simp only [bitPt,carry,ite_eq_left h]
    cases x.testBit (n-1-i.val) <;> simp <;> ring
  · have e : prod = 0 := by
      have bad := h
      push Not at bad
      obtain ⟨j,hj,b⟩ := bad
      unfold k at hj
      let a : Fin n := ⟨n-1-j,by omega⟩
      have lt : i < a := by change i.val < n-1-j; omega
      have val : n-1-a.val = j := by simp only [a]; omega
      apply prod_eq_zero (mem_univ a)
      simp [lt,bitPt,val,b]
    rw [e]
    unfold k at h
    simp [bitPt,carry,h]

private theorem xor_lt {a m x k : ℕ} (ha : 2^k ∣ a) (hm : m < 2^k) :
    x ^^^ m < a ↔ x < a := by
  obtain ⟨b,rfl⟩ := ha
  have hp : 0 < 2^k := by positivity
  rw [Nat.mul_comm,← Nat.div_lt_iff_lt_mul hp,← Nat.div_lt_iff_lt_mul hp,
    Nat.xor_div_two_pow,Nat.div_eq_of_lt hm,Nat.xor_zero]

theorem xor_bits (x m : ℕ) :
    openPt n (.xor m) (bitPt n x) = (bitPt n (x ^^^ m) : Fin n → F) := by
  funext j
  simp only [openPt,bitPt,Nat.testBit_xor]
  cases m.testBit (n-1-j.val) <;> cases x.testBit (n-1-j.val) <;> simp

theorem unused_opening (hv : validOk d = true) (hm : d.masked = true)
    {x y : ℕ} (hx : containsRow (intervals d) x = true) (hy : freeRow d y)
    (lt : y < 2^d.shape.n) (i : ℕ) (hi : i < d.shape.nOpen) :
    eqAt d.shape.n (openPt _ (d.openingAt i) (bitPt _ x)) y = (0:F) := by
  obtain ⟨p,hp,l,u⟩ := active_mem hx
  have rows := valid_rows hv hm
  simp only [orderedRows,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at rows
  have bound := (rows.1 _ hp).2
  have miss := hy p hp
  have mem : d.openingAt i ∈ d.shape.openings := by
    rw [Description.openingAt,List.getD_eq_getElem _ _ hi]; exact List.getElem_mem _
  have op : alignedOpening d (d.openingAt i) = true := by
    have fmt : formatOk d = true := by simp only [validOk,Bool.and_eq_true] at hv; tauto
    simp only [formatOk,Bool.and_eq_true,hm,Bool.not_true,Bool.false_or,prefixOk] at fmt
    exact List.all_eq_true.mp fmt.2.1.1.2 _ mem
  cases he : d.openingAt i with
  | identity =>
    rw [openPt,eq_indicator lt (u.trans bound),ite_eq_right (by omega)]
  | successor =>
    rw [he] at mem
    have res : reserveNext d = true := by simp [reserveNext,mem]
    rw [res,Bool.toNat_true] at miss
    rw [openPt,successor_bits,eq_indicator lt (by omega),ite_eq_right (by omega)]
  | xor m =>
    rw [he] at op
    simp only [alignedOpening,List.any_eq_true,Bool.and_eq_true,List.mem_range,
      aligned,List.all_eq_true,decide_eq_true_eq] at op
    obtain ⟨k,hk,div,small⟩ := op
    have lo := mt (xor_lt (div p hp).1 small).mp (not_lt.mpr l)
    have up := (xor_lt (div p hp).2 small).mpr u
    rw [xor_bits,eq_indicator lt (up.trans bound),ite_eq_right (by omega)]

#print axioms occupied
#print axioms successor_bits
#print axioms xor_bits
#print axioms unused_opening
end StarkGen.Bytecode
