import StarkGen.Bytecode.Cells

open Finset Polynomial
open scoped Classical
noncomputable section
namespace StarkGen.Bytecode
variable {d : Description} {a : Site} {E : Type} [Field E]

theorem table_zero (hv : validOk d = true) (hs : scopeOk d = true) (hu : a.Unique d) :
    a.tb = 0 ∧ d.tables.length ≠ 0 := by
  have h := valid_operand hv a.ins (by rw [hu.code]; simp)
  simp only [Site.ins,operandOk,Bool.and_eq_true,decide_eq_true_eq] at h
  have hle : d.tables.length ≤ 1 := by
    simp only [scopeOk,Bool.and_eq_true,decide_eq_true_eq] at hs
    tauto
  omega

theorem pre_tracked (hv : validOk d = true) (hu : a.Unique d) (e : Env E) :
    Tracked d e (tags d a.pre) (execList d a.pre e) :=
  tracked hv e _ (fun i hi => by rw [hu.code]; exact List.mem_append_left _ hi)

def regsAt (d : Description) (a : Site) (e : Env E) := (execList d a.pre e).regs

theorem first_row (hv : validOk d = true) (r : IOP.Row (cfgOf d))
    (tr : IOP.Trace (cfgOf d) E) {o c : ℕ} (ho : o < d.shape.nOpen)
    (hi : d.openingAt o = .identity) (hc : c < (cfgOf d).cols) :
    claimsOf d tr (bitPt _ (rowIdx r)) o c = tr ⟨c,hc⟩ r := by
  simp only [claimsOf,claimAt,ho,hc,ite_true,dite_true,openW,hi,openPt]
  have he (u : IOP.Row (cfgOf d)) : rowIdx u = rowIdx r ↔ u = r :=
    ⟨fun h => (row_inverse u).symm.trans ((congrArg rowOf h).trans (row_inverse r)),by rintro rfl; rfl⟩
  simp [eq_indicator (row_lt (dim hv) _) (row_lt (dim hv) r),he]

structure RowInputs (d : Description) (r : IOP.Row (cfgOf d)) (tr : IOP.Trace (cfgOf d) E)
    (t : IOP.BaseTrace (cfgOf d) E) (e : Env E) : Prop where
  alpha : ∀ i : Fin d.shape.n, e.alpha i.val = bitPt d.shape.n (rowIdx r) i
  claims : e.claims = claimsOf d tr (bitPt _ (rowIdx r))
  base : ∀ (c : Fin (cfgOf d).base) (h : c.val < (cfgOf d).cols), t c r = tr ⟨_,h⟩ r

theorem observed (hv : validOk d = true) (hs : scopeOk d = true) (ha : Ready d a)
    {e : Env E} {r : IOP.Row (cfgOf d)} {tr : IOP.Trace (cfgOf d) E} {t : IOP.BaseTrace (cfgOf d) E}
    (hr : RowInputs d r tr t e) :
    let q := regsAt d a e
    Observed d e t r (fun k => q (a.z+k)) (fun k => q (a.hi+k)) (fun k => q (a.lo+k)) (q a.act) := by
  intro q
  obtain ⟨ht,hn⟩ := table_zero hv hs ha.unique
  have he : d.table a.tb = theTable d := by rw [ht]; rfl
  have p := pair_data hv hs hn
  have hg := ha.good
  simp only [Site.good,logupGood,he,Bool.and_eq_true] at hg
  obtain ⟨⟨⟨hb,hact⟩,hz⟩,_⟩ := hg
  have hq := pre_tracked hv ha.unique e
  obtain ⟨hh,hl⟩ := tracked_blocks hq hb
  have hnl : (theTable d).nl ≤ d.shape.n := by
    have h := p.valid
    simp only [tableOk,splitOk,Bool.and_eq_true,decide_eq_true_eq] at h
    tauto
  have hw (i : ℕ) (hi : i < (theTable d).nLanes) :
      q (a.z+i) = if h : laneCol d i < (cfgOf d).base then t ⟨_,h⟩ r else 0 := by
    have h := List.all_eq_true.mp hz (a.z+i) (mem_blockList.mpr ⟨by omega,by omega⟩)
    have tag := hq (a.z+i)
    cases htag : (tags d a.pre).tag (a.z+i) <;> rw [htag] at h tag <;> try contradiction
    case col c o =>
      simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at h
      have hcol : laneCol d i = c := by
        simp only [laneCol,a.record ha.unique,Site.recOf,colOf,htag]
      have hc : c < (cfgOf d).cols := by
        change c < d.shape.nCols
        have h1 := h.1; unfold Shape.nCols; omega
      change _ = e.claims o c ∧ _ at tag
      have hbase : c < (cfgOf d).base := h.1
      simp only [hcol,hbase,dite_true]
      exact tag.1.trans (by rw [hr.claims,first_row hv r tr tag.2 h.2 hc,hr.base _ hc])
  constructor
  · intro u hu
    have h := table_entries p.valid u hu
    simp only [entryOk,Bool.and_eq_true,decide_eq_true_eq] at h
    have h1 := hh _ h.1.1.1.1.1.2
    have h2 := hl _ h.1.1.1.1.2
    have heq : location d u = r ↔ number (theTable d) u = rowIdx r := by
      constructor
      · intro h
        have h' := congrArg rowIdx h
        rw [location,index_inverse (dim hv) (number_lt p hu)] at h'
        exact h'
      · intro h; rw [location,h,row_inverse]
    simp only [heq]
    exact (congrArg₂ (· * ·) h1 h2).trans ((bit_split _ _ _ _ hnl h.1.1.1.1.2 e).trans
      (eq_row_bit e (number_lt p hu) (row_lt (dim hv) r) hr.alpha))
  · intro u hu hrow x
    have h := table_entries p.valid u hu
    simp only [entryOk,Bool.and_eq_true,decide_eq_true_eq] at h
    have bound := span_le (table_windows p.valid) _ h.1.2
    simp only [fingerprint,eval_add,eval_C,eval_finsetSum,eval_mul,eval_pow,eval_X,windowValue]
    congr 1
    refine sum_congr rfl fun k hk => ?_
    have hk' := mem_range.mp hk
    rw [hw _ (by omega)]
    unfold location number at hrow
    rw [hrow]
  · intro u hu hrow
    have h := hq a.act
    cases htag : (tags d a.pre).tag a.act <;> rw [htag] at hact h <;> try contradiction
    case clean =>
      have h1 : a.act = 1 := beq_iff_eq.mp hact
      rw [h1]
      exact fixed_one d e _ _ (prefix_valid hv ha.unique.code) State.init
    case selsum s =>
      simp only [Bool.and_eq_true,beq_iff_eq,List.all_eq_true,List.contains_iff_mem] at hact
      change _ = _ ∧ s < d.rowSets.length at h
      have hs' := valid_rowSets hv (d.rowSets.getD s default)
        (by rw [List.getD_eq_getElem _ _ h.2]; exact List.getElem_mem h.2)
      have hm := hact.2 (number (theTable d) u) (List.mem_map.mpr ⟨u,hu,rfl⟩)
      have he' := congrArg rowIdx hrow
      rw [location,index_inverse (dim hv) (number_lt p hu)] at he'
      rw [he'] at hm
      exact h.1.trans (active_bit e _ hs' hm hr.alpha)

#print axioms observed
end StarkGen.Bytecode
