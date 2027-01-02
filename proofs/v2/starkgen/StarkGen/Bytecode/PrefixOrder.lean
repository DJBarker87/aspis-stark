import StarkGen.Bytecode.Prefix

/-! The coefficient permutation acts on the base-four digits before
conversion to the three indices of a model row. -/
noncomputable section
namespace StarkGen.Zk.Prefix
open Bytecode Finset
open scoped Classical

private def encode (k : ℕ) (f : ℕ → ℕ) := ∑ i ∈ range k, f i * 4^i

private theorem shift (k : ℕ) (f : ℕ → ℕ) :
    encode (k+1) f = f 0 + encode k (fun i => f (i+1)) * 4 := by
  simp only [encode,sum_range_succ',pow_zero,mul_one,sum_mul,pow_succ,mul_assoc,add_comm]

private theorem bounded (k : ℕ) (f : ℕ → ℕ) (h : ∀ i, f i < 4) :
    encode k f < 4^k := by
  induction k generalizing f with
  | zero => simp [encode]
  | succ k ih =>
    rw [shift,pow_succ]
    have := ih (fun i => f (i+1)) (fun i => h (i+1))
    have := h 0
    omega

private theorem read_digit (k : ℕ) (f : ℕ → ℕ) (h : ∀ i, f i < 4)
    (i : ℕ) (hi : i < k) : encode k f / 4^i % 4 = f i := by
  induction k generalizing f i with
  | zero => omega
  | succ k ih =>
    rw [shift]
    have h0 := h 0
    cases i with
    | zero => rw [pow_zero,Nat.div_one]; omega
    | succ i =>
      rw [pow_succ',← Nat.div_div_eq_div_mul,
        show (f 0 + encode k (fun i => f (i+1)) * 4) / 4 =
          encode k (fun i => f (i+1)) by omega]
      exact ih _ (fun i => h (i+1)) i (by omega)

private theorem decode (k x : ℕ) (hx : x < 4^k) :
    encode k (fun i => x / 4^i % 4) = x := by
  induction k generalizing x with
  | zero => simp only [pow_zero] at hx; simp [encode,show x = 0 by omega]
  | succ k ih =>
    rw [shift]
    simp only [pow_succ',← Nat.div_div_eq_div_mul,pow_zero,Nat.div_one]
    rw [ih (x/4) (by rw [pow_succ] at hx; omega)]
    omega

variable {d : Description}
local notation "cfg" => cfgOf d

theorem coefficient_permutation (reg : Registered d) :
    Function.Bijective (fun j : Fin (2^(cfgOf d).n) =>
      (rowOf (logicalIndex d j.val) : IOP.Row (cfgOf d))) := by
  have shape : shapeOk d.shape = true := by
    have hv := reg.1
    simp only [validOk,Bool.and_eq_true] at hv
    tauto
  simp only [shapeOk,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq,List.all_eq_true] at shape
  obtain ⟨⟨⟨hs,len⟩,nd⟩,lt⟩ := shape
  let k := d.shape.n / 2
  let τ := fun i => d.shape.tau.getD i 0
  have size : 2^(cfg).n = 4^k := by
    change 2^d.shape.n = (2^2)^k
    rw [← pow_mul,show 2*k = d.shape.n by unfold k; omega]
  have atIdx (i : ℕ) (hi : i < k) : τ i = d.shape.tau[i]'(by omega) := by
    exact List.getD_eq_getElem _ _ (by omega)
  have inj : Set.InjOn τ (↑(range k)) := by
    intro i hi j hj e
    rw [atIdx _ (mem_range.mp hi),atIdx _ (mem_range.mp hj)] at e
    exact (List.Nodup.getElem_inj_iff nd).mp e
  have perm : (range k).image τ = range k := by
    apply eq_of_subset_of_card_le
    · intro j hj
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
      rw [atIdx i (mem_range.mp hi)]
      exact mem_range.mpr (lt _ (List.getElem_mem _))
    · rw [card_image_of_injOn inj]
  apply (Fintype.bijective_iff_surjective_and_card _).mpr
  refine ⟨?_,by simp [IOP.Row,IOP.Mid,IOP.Tail,rows_pow (dim reg.1),mul_assoc]⟩
  intro r
  let f := fun i => rowIdx r / 4^i % 4
  have bound (i : ℕ) : f (τ i) < 4 := Nat.mod_lt _ (by decide)
  refine ⟨⟨encode k (f ∘ τ),size.symm ▸ bounded k _ bound⟩,?_⟩
  have he : logicalIndex d (encode k (f ∘ τ)) = rowIdx r := by
    calc
      _ = ∑ i ∈ range k, f (τ i) * 4^(τ i) := by
        apply sum_congr rfl
        intro i hi
        rw [read_digit k (f ∘ τ) bound i (mem_range.mp hi)]
        rfl
      _ = ∑ i ∈ (range k).image τ, f i * 4^i := by rw [sum_image inj]
      _ = _ := by rw [perm]; exact decode k _ (size ▸ row_lt (dim reg.1) r)
  exact (congrArg rowOf he).trans (row_inverse r)

#print axioms coefficient_permutation
end StarkGen.Zk.Prefix
