import StarkGen.Bytecode.PrefixBalance

/-! The affine solve in air.rs::RowMachine::run returns zero at a
zero slope. The outer denominator factors then annul the row equation. -/
noncomputable section
namespace StarkGen.Zk.Prefix
open Bytecode Finset
open scoped Classical
variable {F : Type} [Field F]

def solve (f : F → F) := -f 0 * (f 1 - f 0)⁻¹

theorem slope (tb : Table) (v w : ℕ → F) (act χ : F) :
    let f := logupFinal tb v w act χ
    f 1 - f 0 = 0 ↔ act = 0 ∨
      (∃ i ∈ range tb.nP, χ = v i) ∨ (∃ i ∈ Ico tb.nP (tb.nP+tb.nC), χ = v i) := by
  let p := ∏ i ∈ range tb.nP, (χ - v i)
  let c := ∏ i ∈ Ico tb.nP (tb.nP+tb.nC), (χ - v i)
  intro f
  have eq : f 1 - f 0 = act * p^2 * c^2 := by unfold f logupFinal p c; ring
  rw [eq]
  simp [p,c,prod_eq_zero_iff,sub_eq_zero,or_assoc]

theorem solved (tb : Table) (v w : ℕ → F) (act χ : F) :
    let f := logupFinal tb v w act χ
    f (solve f) = 0 := by
  intro f
  by_cases h : f 1 - f 0 = 0
  · rcases (slope tb v w act χ).mp h with e | ⟨i,hi,e⟩ | ⟨i,hi,e⟩
    · simp [f,logupFinal,e]
    · have z : (∏ j ∈ range tb.nP, (χ - v j)) = 0 := prod_eq_zero hi (sub_eq_zero.mpr e)
      simp [f,logupFinal,z]
    · have z : (∏ j ∈ Ico tb.nP (tb.nP+tb.nC), (χ - v j)) = 0 :=
        prod_eq_zero hi (sub_eq_zero.mpr e)
      simp [f,logupFinal,z]
  have lin (x : F) : f x = f 0 + x * (f 1 - f 0) := by unfold f logupFinal; ring
  rw [lin,solve,mul_assoc,inv_mul_cancel₀ h,mul_one,add_neg_cancel]

variable {d : Description}
local notation "cfg" => cfgOf d

def helper (d : Description) (bit : ℕ → Bool) (t : IOP.BaseTrace (cfgOf d) F)
    (z : F × F) (r : IOP.Row (cfgOf d)) :=
  let sumSide := fun b => ∑ k ∈ sideSet (theTable d) b,
    ∑ u ∈ cell d r k, contribution d bit t z u
  sumSide true - sumSide false

theorem helper_solve (reg : Registered d) (p : PairData d)
    {e : Env F} {t : IOP.BaseTrace cfg F} {r : IOP.Row cfg}
    {z hi lo : ℕ → F} {act : F} (o : Observed d e t r z hi lo act)
    (a : F × F) (safe : ((layoutOf d e.bit t).guard a.1).eval a.2 ≠ 0) :
    let f := logupOut (theTable d) e z hi lo act a.1 a.2
    solve f = helper d e.bit t a r ∧ (1-act) * helper d e.bit t a r = 0 ∧
      f (helper d e.bit t a r) = 0 := by
  intro f
  have hz : f (solve f) = 0 := solved _ _ _ _ _
  have eq : act * solve f = helper d e.bit t a r := row_balance reg.1 p o a safe _ hz
  by_cases one : act = 1
  · rw [one,one_mul] at eq
    rw [← eq,one,sub_self,zero_mul]
    exact ⟨rfl,rfl,hz⟩
  have empty (k : ℕ) : cell d r k = ∅ := by
    apply eq_empty_of_forall_notMem
    intro u hu
    obtain ⟨mem,_,loc⟩ := mem_filter.mp hu
    exact one (o.active u (List.mem_toFinset.mp mem) loc)
  have zero : helper d e.bit t a r = 0 := by simp [helper,empty]
  have sol : solve f = 0 := by
    by_cases h : act = 0
    · simp [solve,f,logupOut,logupFinal,h]
    exact (mul_eq_zero.mp (eq.trans zero)).resolve_left h
  rw [zero.trans sol.symm]
  exact ⟨rfl,by rw [sol,mul_zero],hz⟩

theorem helper_total_zero [Fintype F] (hf : Nat.card F = (2^31-1)^5)
    (reg : Registered d) (hn : d.tables.length ≠ 0)
    (bit : ℕ → Bool) (t : IOP.BaseTrace cfg F) (z : F × F)
    (copy : ∀ i ∈ (layoutOf d bit t).enabled,
      (layoutOf d bit t).src i = (layoutOf d bit t).dst i) :
    (∑ r, if padding d r then 0 else helper d bit t z r) = 0 := by
  have p := pair_data reg.1 reg.2.1 hn
  have unpad (r : IOP.Row cfg) : (if padding d r then 0 else helper d bit t z r) =
      helper d bit t z r := by
    split
    · simp [helper,cell_empty reg.1 p hn r ‹_›]
    · rfl
  have sums (b : Bool) := (side_partition p b (contribution d bit t z)).trans
    (sum_endpoints p bit t z hf b)
  simp only [unpad]
  simp only [helper,sum_sub_distrib,sums]
  apply sub_eq_zero.mpr
  apply sum_congr rfl
  intro i hi
  simp only [ite_true,
    Bool.false_eq_true,ite_false,copy i hi]

#print axioms slope
#print axioms solved
#print axioms helper_solve
#print axioms helper_total_zero
end StarkGen.Zk.Prefix
