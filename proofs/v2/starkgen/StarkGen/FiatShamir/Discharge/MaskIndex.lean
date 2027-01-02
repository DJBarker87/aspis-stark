import StarkGen.FiatShamir.Discharge.ModeData

/-! Mask positions before and after the row permutation. The paired
case uses two consecutive blocks of at most sixteen low slots. -/
open V2.Sound V2.Sound.RO Finset
open StarkGen.Bytecode
open scoped Classical V2.Sound.Concrete
noncomputable section
namespace StarkGen.FiatShamir.Discharge.Rust

private theorem table_lt (m : ℕ) (js : List ℕ) (start : ℕ)
    (ok : Declared.increasing m start js = true) (j : ℕ) (hj : j ∈ js) : j < m := by
  induction js generalizing start with
  | nil => contradiction
  | cons a js ih =>
    simp only [Declared.increasing,Bool.and_eq_true,decide_eq_true_eq] at ok
    rcases List.mem_cons.mp hj with rfl|h
    · exact ok.1.2
    · exact ih _ ok.2 h

private theorem run_lt (m : ℕ) (rs : List Declared.Run) (start : ℕ)
    (ok : Declared.runsOk m start rs = true)
    (b : ℕ) (hb : b ∈ Declared.blocksOf rs) : b+2 ≤ m := by
  induction rs generalizing start with
  | nil => simp [Declared.blocksOf] at hb
  | cons r rs ih =>
    simp only [Declared.runsOk,Bool.and_eq_true,decide_eq_true_eq] at ok
    rw [Declared.blocksOf,List.flatMap_cons,List.mem_append] at hb
    rcases hb with h|h
    · obtain ⟨t,ht,rfl⟩ := List.mem_map.mp h
      rw [List.mem_range] at ht
      have le := Nat.mul_le_mul_left r.stride (show t ≤ r.count-1 by omega)
      rw [mul_comm r.stride (r.count-1)] at le
      omega
    · exact ih _ ok.2 h

private theorem get_or_zero {P : ℕ → Prop} {xs : List ℕ}
    (hz : P 0) (ok : ∀ j ∈ xs, P j) (i : ℕ) : P (xs.getD i 0) := by
  by_cases h : i < xs.length
  · simpa [List.getD,h] using ok _ (List.getElem_mem h)
  · simpa [List.getD,Nat.le_of_not_gt h] using hz

theorem index_lt (m width : ℕ) (hm : 2 ≤ m) (i l : ℕ) (hl : l < width)
    (ps : Declared.Positions)
    (ok : match ps with
      | .pairs rs => width ≤ 32 ∧ width % 2 = 0 ∧ Declared.runsOk m 0 rs = true
      | .table js => Declared.increasing (m*16) 0 js = true) :
    Declared.index ps width i l < m*16 := by
  cases ps with
  | table js =>
    exact get_or_zero (P := fun j => j < m*16) (by omega)
      (table_lt _ js _ ok) _
  | pairs rs =>
    obtain ⟨hw,even,runs⟩ := ok
    have hb : (Declared.blocksOf rs).getD i 0 + 2 ≤ m :=
      get_or_zero (P := fun b => b+2 ≤ m) hm (run_lt _ rs _ runs) i
    have pos : 0 < width/2 := by omega
    have hi : l / (width/2) < 2 := (Nat.div_lt_iff_lt_mul pos).mpr (by omega)
    have lo := Nat.mod_lt l pos
    simp only [Declared.index]
    omega

variable {d : Description} (reg : Registered d)
local notation "c" => cfgOf d

theorem declared_lt {a : Declared.Layout} (ha : Declared.Accepted d a)
    (i : Fin (cfgOf d).n) (l : Fin ((cfgOf d).dR+1)) :
    maskPosition d (some a) i.val l.val < 2^(cfgOf d).n := by
  have n : 8 ≤ (cfgOf d).n := by
    have h := ha.reg.1
    simp only [validOk,shapeOk,Bool.and_eq_true,decide_eq_true_eq] at h
    change 8 ≤ d.shape.n
    omega
  rw [rows_pow (dim ha.reg.1)]
  have m : 2 ≤ 2^((cfgOf d).n-4) :=
    show 2^1 ≤ 2^((cfgOf d).n-4) from Nat.pow_le_pow_right (by decide) (by omega)
  apply index_lt _ _ m _ _ l.isLt a.positions
  have h := ha.suffix
  simp only [Declared.check,Bool.and_eq_true] at h
  have ok := h.2
  cases he : a.positions <;> rw [he] at ok <;>
    simp only [Bool.and_eq_true,decide_eq_true_eq] at ok
  · exact ⟨ok.1.1.1,eq_of_beq ok.1.1.2,ok.1.2⟩
  · exact ok.2

theorem builtin_lt (reg : Registered d) (on : d.masked = true)
    (i : Fin (cfgOf d).n) (l : Fin ((cfgOf d).dR+1)) :
    maskPosition d none i.val l.val < 2^(cfgOf d).n := by
  have h := reg.1
  simp only [validOk,formatOk,Bool.and_eq_true] at h
  have p : prefixOk d = true := by simp [on] at h; tauto
  simp only [prefixOk,Bool.and_eq_true,decide_eq_true_eq] at p
  have hi : i.val < d.shape.n := i.isLt
  have hl : l.val < d.protocol.sumcheckDegree+1 := l.isLt
  have le := Nat.mul_le_mul_right (d.protocol.sumcheckDegree+1) hi
  rw [Nat.succ_mul] at le
  change 2^d.shape.n - d.shape.n*(d.protocol.sumcheckDegree+1) +
    i.val*(d.protocol.sumcheckDegree+1) + l.val < 2^d.shape.n
  omega

theorem position_eq {j : ℕ} (lt : j < 2^(cfgOf d).n) (r : StarkGen.IOP.Row c) :
    rowOf (logicalIndex d j) = logicalRows reg r ↔ j = rowIdx r := by
  have e : logicalRows reg (rowOf j) = rowOf (logicalIndex d j) := by
    rw [logicalRows_apply,index_inverse (dim reg.1) lt]
  rw [← e, (logicalRows reg).injective.eq_iff]
  exact ⟨fun h => (index_inverse (dim reg.1) lt).symm.trans (congrArg rowIdx h),
    fun h => by rw [h,row_inverse]⟩

theorem mask_at (suffix : Option Declared.Layout)
    (valid : match suffix with | none => d.masked = true | some a => Declared.Accepted d a)
    (x : Fin (cfgOf d).n → F) (r : StarkGen.IOP.Row c) :
    (weightsFor d reg suffix).weight x (logicalRows reg r) =
      ∑ i, ∑ l : Fin ((cfgOf d).dR+1),
        if maskPosition d suffix i.val l.val = rowIdx r then x i ^ l.val else 0 := by
  cases suffix with
  | none =>
    have on : d.masked = true := valid
    simp only [weightsFor,verifierZk,on,ite_true,prefixZk]
    refine sum_congr rfl fun i _ => sum_congr rfl fun l _ => ?_
    simp only [mask_position,position_eq reg (builtin_lt reg on i l)]
  | some a =>
    simp only [weightsFor,declaredZk]
    refine sum_congr rfl fun i _ => sum_congr rfl fun l _ => ?_
    simp only [declared_position,position_eq reg (declared_lt (a := a) valid i l)]

#print axioms index_lt
#print axioms builtin_lt
#print axioms declared_lt
#print axioms position_eq
#print axioms mask_at
end StarkGen.FiatShamir.Discharge.Rust
