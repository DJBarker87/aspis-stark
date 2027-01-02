import StarkGen.Bytecode.Layout

/-! Agreement on the rectangle read by ConstraintEvaluator::evaluate.
The flattened array and the function on pairs of indices may differ
outside the rectangle. Validation bounds both single and block loads. -/
namespace StarkGen.FiatShamir.Discharge.Rust
open StarkGen.Bytecode

variable {K : Type} [Field K] {d : Description}

omit [Field K] in
private theorem block_reads (s : State K) (dst m : ℕ) {x y : ℕ → K}
    (same : ∀ i < m, x i = y i) : s.setBlock dst m x = s.setBlock dst m y := by
  unfold State.setBlock
  congr 1
  funext i
  split
  · exact same _ (by omega)
  · rfl

private theorem instruction_reads (e : Env K) (x y : ℕ → ℕ → K)
    (same : ∀ i < d.shape.nOpen, ∀ j < d.shape.nCols, x i j = y i j)
    (s : State K) (ins : Instr) (ok : operandOk d ins = true) :
    step d {e with claims := x} s ins = step d {e with claims := y} s ins := by
  cases ins <;> try rfl
  case ldcol t j i =>
    simp only [operandOk, Bool.and_eq_true, decide_eq_true_eq] at ok
    simp only [step, same i ok.2 j ok.1]
  case ldcols t j m i =>
    simp only [operandOk, Bool.and_eq_true, decide_eq_true_eq] at ok
    simp only [step]
    apply block_reads
    intro k hk
    exact same i ok.2 (j+k) (by omega)

theorem registered_reads (reg : Registered d) (e : Env K) (x y : ℕ → ℕ → K)
    (same : ∀ i < d.shape.nOpen, ∀ j < d.shape.nCols, x i j = y i j) :
    result d {e with claims := x} = result d {e with claims := y} := by
  have walk (code : List Instr) (s : State K) (ok : ∀ i ∈ code, operandOk d i = true) :
      code.foldl (step d {e with claims := x}) s =
      code.foldl (step d {e with claims := y}) s := by
    induction code generalizing s with
    | nil => rfl
    | cons i tail ih =>
      rw [List.foldl_cons, List.foldl_cons, instruction_reads e x y same s i (ok i List.mem_cons_self)]
      exact ih _ (fun j hj => ok j (List.mem_cons_of_mem _ hj))
  have hr : run d {e with claims := x} = run d {e with claims := y} :=
    walk d.code State.init (valid_operand reg.1)
  unfold result
  rw [hr]
  rfl

theorem challenge_count (reg : Registered d) :
    d.protocol.nCh = d.shape.n + 7 ∧ d.protocol.zk = true := by
  have hs := reg.2.1
  simp only [scopeOk, Bool.and_eq_true, beq_iff_eq] at hs
  have hz : d.protocol.zk = true := by tauto
  rw [Protocol.nCh, ite_eq_left hz]
  exact ⟨by omega, hz⟩

/-- Read the first n+7 challenges by position. -/
theorem challenge_vector {n : ℕ} (ch : List K) (len : ch.length = n+7)
    (z : StarkGen.IOP.Challenges K) (θ : K) (ζ : Fin n → K) (μ η : K)
    (copy : ((ch.getD 0 0,ch.getD 1 0),ch.getD 2 0,ch.getD 3 0) = z)
    (theta : ch.getD 4 0 = θ) (eq : ∀ i : Fin n, ch.getD (5+i.val) 0 = ζ i)
    (mu : ch.getD (n+5) 0 = μ) (eta : ch.getD (n+6) 0 = η) :
    (fun i => ch.getD i 0) = chOf n z θ ζ μ η := by
  subst z
  funext i
  simp only [chOf]
  split_ifs with h₀ h₁ h₂ h₃ h₄ he hm ha
  · rw [h₀]
  · rw [h₁]
  · rw [h₂]
  · rw [h₃]
  · exact h₄.symm ▸ theta
  · have h := eq ⟨i-5,he.2⟩
    rw [show 5 + (⟨i-5,he.2⟩ : Fin n).val = i by dsimp; omega] at h
    exact h
  · rw [hm,mu]
  · rw [ha,eta]
  · simp [List.getD, List.getElem?_eq_none (show ch.length ≤ i by omega)]

#print axioms registered_reads
#print axioms challenge_count
#print axioms challenge_vector
end StarkGen.FiatShamir.Discharge.Rust
