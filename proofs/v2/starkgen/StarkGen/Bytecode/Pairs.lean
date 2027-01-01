import StarkGen.Bytecode.Fractions
import StarkGen.Bytecode.Sound

open Finset Polynomial
open scoped Classical
noncomputable section
namespace StarkGen.Bytecode

variable {d : Description} {tb : Table} {E : Type} [Field E]

def Side (tb : Table) (b : Bool) (e : Entry) : Prop := decide (e.side < tb.nP) = b
def entries (tb : Table) (b : Bool) := tb.entries.toFinset.filter (Side tb b)

theorem key_order (h : tableOk d tb = true) (i j : ℕ) (hi : i < j) (hj : j < tb.entries.length) :
    keyLt (entryKey (tb.entries.getD i default)) (entryKey (tb.entries.getD j default)) = true := by
  have ht : ∀ k < tb.entries.length - 1,
      keyLt (entryKey (tb.entries.getD k default)) (entryKey (tb.entries.getD (k+1) default)) = true := by
    simp only [tableOk,Bool.and_eq_true,List.all_eq_true,List.mem_range] at h
    exact h.1.2
  induction j with
  | zero => omega
  | succ j ih =>
    have h1 := ht j (by omega)
    by_cases he : i = j
    · subst i; exact h1
    have h2 := ih (by omega) (by omega)
    simp only [keyLt,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at h1 h2 ⊢
    omega

theorem key_injective (h : tableOk d tb = true) {i j : ℕ}
    (hi : i < tb.entries.length) (hj : j < tb.entries.length)
    (he : entryKey tb.entries[i] = entryKey tb.entries[j]) : i = j := by
  have aux {i j} (hi : i < tb.entries.length) (hj : j < tb.entries.length)
      (he : entryKey tb.entries[i] = entryKey tb.entries[j]) (hlt : i < j) : False := by
    have hh := key_order h i j hlt hj
    rw [List.getD_eq_getElem _ _ hi,List.getD_eq_getElem _ _ hj,he] at hh
    simp [keyLt] at hh
  exact le_antisymm (le_of_not_gt (aux hj hi he.symm)) (le_of_not_gt (aux hi hj he))

theorem entries_nd (h : tableOk d tb = true) : tb.entries.Nodup := by
  rw [List.nodup_iff_injective_get]
  exact fun i j he => Fin.ext (key_injective h i.isLt j.isLt (congrArg entryKey he))

theorem unique_pair (h : pairsOk tb = true) {e : Entry} (he : e ∈ tb.entries) (b : Bool) :
    ∃! f, f ∈ entries tb b ∧ f.tagDelta = e.tagDelta := by
  let l := tb.entries.filter fun f => decide (f.tagDelta = e.tagDelta)
  have hh := List.all_eq_true.mp h _ he
  simp only [Bool.and_eq_true,beq_iff_eq] at hh
  have hlen : (l.filter (fun f => decide (Side tb b f))).length = 1 := by
    cases b
    · simpa [l,Side] using hh.1.2
    · simpa [l,Side] using hh.1.1
  obtain ⟨u,hu⟩ := List.length_eq_one_iff.mp hlen
  have iff (f : Entry) : f ∈ entries tb b ∧ f.tagDelta = e.tagDelta ↔ f = u := by
    conv => rhs; rw [← List.mem_singleton,← hu]
    simp [entries,l,and_left_comm,and_comm]
  exact ⟨u,(iff u).mpr rfl, fun f => (iff f).mp⟩

structure PairData (d : Description) : Prop where
  valid : tableOk d (theTable d) = true
  pairs : pairsOk (theTable d) = true
  count : (cfgOf d).links = (producers d).length

theorem pair_data (hv : validOk d = true) (hs : scopeOk d = true) (ht : d.tables.length ≠ 0) :
    PairData d := by
  have hm : d.tables.length ≤ 1 ∧ d.tables.all pairsOk = true := by
    simp only [scopeOk,Bool.and_eq_true,decide_eq_true_eq] at hs
    tauto
  have he : d.tables = [theTable d] := by
    obtain ⟨t,he⟩ := List.length_eq_one_iff.mp (show d.tables.length = 1 by omega)
    unfold theTable; rw [he]; rfl
  have hh : theTable d ∈ d.tables := by rw [he]; simp
  refine ⟨valid_tables hv _ hh,List.all_eq_true.mp hm.2 _ hh,?_⟩
  have hc : d.protocol.links = linksCount d := by
    simp only [validOk,Bool.and_eq_true,beq_iff_eq] at hv
    exact hv.1.2
  change d.protocol.links = _
  rw [hc,linksCount,he]
  simp [producers]

def endEntry (d : Description) (b : Bool) (i : Fin (cfgOf d).links) :=
  if b then pairEntry d i else partner d (pairEntry d i)

variable (p : PairData d)
include p

theorem producer_mem (i : Fin (cfgOf d).links) : pairEntry d i ∈ entries (theTable d) true := by
  have hi : i.val < (producers d).length := lt_of_lt_of_eq i.isLt p.count
  have he : pairEntry d i ∈ producers d := by
    unfold pairEntry; rw [List.getD_eq_getElem _ _ hi]; exact List.getElem_mem hi
  simpa [producers,entries,Side] using he

theorem endpoint_mem (b : Bool) (i : Fin (cfgOf d).links) :
    endEntry d b i ∈ entries (theTable d) b := by
  have hp := producer_mem p i
  cases b
  · obtain ⟨f,⟨hf,he⟩,_⟩ := unique_pair p.pairs (List.mem_toFinset.mp (mem_filter.mp hp).1) false
    simp only [endEntry,Bool.false_eq_true,ite_false,partner]
    cases hx : (theTable d).entries.find? (fun f => decide (f.tagDelta = (pairEntry d i).tagDelta ∧
        ¬ f.side < (theTable d).nP)) with
    | none =>
      have hh := List.find?_eq_none.mp hx f (List.mem_toFinset.mp (mem_filter.mp hf).1)
      simp [entries,Side] at hf
      simp [he,hf.2] at hh
    | some u =>
      have hh := List.find?_some hx
      have hu := List.mem_of_find?_eq_some hx
      simp [entries,Side,hu] at hh ⊢
      tauto
  · exact hp

theorem producer_inj {i j : Fin (cfgOf d).links} (he : pairEntry d i = pairEntry d j) : i = j := by
  have hn : (producers d).Nodup := List.Nodup.filter _ (entries_nd p.valid)
  have hi : i.val < (producers d).length := lt_of_lt_of_eq i.isLt p.count
  have hj : j.val < (producers d).length := lt_of_lt_of_eq j.isLt p.count
  rw [pairEntry,pairEntry,List.getD_eq_getElem _ _ hi,List.getD_eq_getElem _ _ hj] at he
  exact Fin.ext (congrArg (@Fin.val (producers d).length) ((List.nodup_iff_injective_get.mp hn) (a₁ := ⟨_,hi⟩) (a₂ := ⟨_,hj⟩) he))

theorem tag_inj {i j : Fin (cfgOf d).links}
    (he : (pairEntry d i).tagDelta = (pairEntry d j).tagDelta) : i = j := by
  have hm := producer_mem p i
  have hx := unique_pair p.pairs (List.mem_toFinset.mp (mem_filter.mp hm).1) true
  exact producer_inj p (hx.unique ⟨hm,rfl⟩ ⟨producer_mem p j,he.symm⟩)

omit p in
theorem endpoint_tag (b : Bool) (i : Fin (cfgOf d).links) :
    (endEntry d b i).tagDelta = (pairEntry d i).tagDelta := by
  cases b
  · exact partner_tag _ _
  · rfl

theorem endpoint_onto {b : Bool} {e : Entry} (he : e ∈ entries (theTable d) b) :
    ∃ i, endEntry d b i = e := by
  have hm := List.mem_toFinset.mp (mem_filter.mp he).1
  obtain ⟨u,⟨hu,hut⟩,_⟩ := unique_pair p.pairs hm true
  have hprod : u ∈ producers d := by simpa [producers,entries,Side] using hu
  obtain ⟨k,hk,heq⟩ := List.mem_iff_getElem.mp hprod
  let i : Fin (cfgOf d).links := ⟨k,by rw [p.count];exact hk⟩
  have hi : pairEntry d i = u := by
    change (producers d).getD k default = _
    rw [List.getD_eq_getElem _ _ hk,heq]
  exact ⟨i,(unique_pair p.pairs hm b).unique ⟨endpoint_mem p b i,by rw [endpoint_tag,hi,hut]⟩ ⟨he,rfl⟩⟩

theorem endpoint_cond (b : Bool) (i : Fin (cfgOf d).links) :
    (endEntry d b i).cond = (pairEntry d i).cond ∧
    (endEntry d b i).condPub = (pairEntry d i).condPub := by
  have h := List.all_eq_true.mp p.pairs _ (List.mem_toFinset.mp (mem_filter.mp (producer_mem p i)).1)
  simp only [Bool.and_eq_true,List.all_eq_true,List.mem_filter,decide_eq_true_eq,beq_iff_eq] at h
  exact h.2 _ ⟨List.mem_toFinset.mp (mem_filter.mp (endpoint_mem p b i)).1,endpoint_tag _ _⟩

theorem producer_info (i : Fin (cfgOf d).links) :
    entryOk d (theTable d) (pairEntry d i) = true :=
  table_entries p.valid _ (List.mem_toFinset.mp (mem_filter.mp (producer_mem p i)).1)

theorem enabled_iff [Fintype E] (hE : Nat.card E = (2 ^ 31 - 1) ^ 5)
    (bit : ℕ → Bool) (t : IOP.BaseTrace (cfgOf d) E) (i : Fin (cfgOf d).links) :
    i ∈ (layoutOf d bit t).enabled ↔ pairOn d bit i := by
  have ne (u v : Fin (cfgOf d).links) (h : u ≠ v) :
      (fingerprint d t (pairEntry d u)).coeff 0 ≠
      (fingerprint d t (partner d (pairEntry d v))).coeff 0 := by
    simp only [fingerprint,coeff_add,coeff_C_zero,window_coeff_zero,partner_tag,add_zero,
      ne_eq,add_right_inj]
    have bound (j : Fin (cfgOf d).links) : (pairEntry d j).tagDelta < 2 ^ 31 - 1 := by
      have he := producer_info p j
      simp only [entryOk,Bool.and_eq_true,decide_eq_true_eq] at he
      have hh := he.1.1.2
      unfold P at hh
      omega
    have distinct {x y : ℕ} (hx : x < 2^31-1) (hy : y < x) : (x : E) ≠ (y : E) := by
      intro he
      have he' := natCast_ne_zero hE (x-y) (by omega) (by omega)
      rw [Nat.cast_sub hy.le,he,sub_self] at he'
      contradiction
    have hh : (pairEntry d u).tagDelta ≠ (pairEntry d v).tagDelta := fun eq => h (tag_inj p eq)
    rcases lt_or_gt_of_ne hh with lt | gt
    · exact Ne.symm (distinct (bound v) lt)
    · exact distinct (bound u) gt
  simp only [layoutOf,mem_filter,mem_univ,true_and]
  exact ⟨And.left,fun h => ⟨h,fun j hj _ => ⟨ne i j (Ne.symm hj),ne j i hj⟩⟩⟩

#print axioms enabled_iff
#print axioms endpoint_onto
end StarkGen.Bytecode
