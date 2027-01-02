import StarkGen.Bytecode.HelperColumns
import StarkGen.Bytecode.PrefixSource

/-! The two provenance walks agree on identity loads of columns.
A separate comparison of the two indices suffices for placement. -/
noncomputable section
namespace StarkGen.Zk.Prefix
open Bytecode
open V2.Sound (M F)
open scoped Classical V2.Sound.Concrete
variable {d : Description}
local notation "cfg" => cfgOf d

private def Tracks (d : Description) (p : ScopeWalk) (s : ScopeWalk') :=
  ∀ r c, p.prov r = .col c → c < (cfgOf d).cols - 3 ∧
    ∃ o, d.openingAt o = .identity ∧ s.tag r = .col c o

private theorem next_tracks (reg : Registered d) (hm : d.masked = true)
    (p : ScopeWalk) (s : ScopeWalk') (h : Tracks d p s) (i : Instr) (hi : i ∈ d.code) :
    Tracks d (scopeStep d p i) (scope'Step d s i) := by
  intro r c hc
  have bounds := prefix_limits reg hm
  simp only [prefixOk,Bool.and_eq_true] at bounds
  have bound := List.all_eq_true.mp bounds.1.2 i hi
  cases hit : (writes i).findIdx? (· == r) with
  | none =>
    have miss : r ∉ writes i := fun hr => by
      simpa using List.findIdx?_eq_none_iff.mp hit r hr
    have eq : (scopeStep d p i).prov r = p.prov r := by
      cases i <;> simp only [writes,scopeStep,setProv] at hit ⊢ <;> try simp only [hit]
      split <;> rfl
    rw [eq] at hc
    rw [tag_frame d s i r miss]
    exact h r c hc
  | some k =>
    cases i <;> simp only [writes] at hit <;>
      simp only [scopeStep,setProv,writes,hit] at hc <;> try contradiction
    case ldcol t b o =>
      have hr : r = t := by
        obtain ⟨hg,he,_⟩ := List.findIdx?_eq_some_iff_getElem.mp hit
        simp at hg
        subst k
        simpa using (beq_iff_eq.mp he).symm
      simp only [isIdentity,beq_iff_eq] at hc
      split at hc <;> try contradiction
      rename_i ho
      cases hc
      exact ⟨of_decide_eq_true bound,o,ho,by simp [scope'Step,setTagC,hr]⟩
    case ldcols t b m o =>
      obtain ⟨hk,hr⟩ := index_block hit
      simp only [isIdentity,beq_iff_eq] at hc
      split at hc <;> try contradiction
      rename_i ho
      cases hc
      have hb : b + m ≤ (cfg).cols - 3 := of_decide_eq_true bound
      exact ⟨by omega,o,ho,by simp [scope'Step,setTagB,hr,hk]⟩

private theorem tracks (reg : Registered d) (hm : d.masked = true) (l : List Instr)
    (hl : ∀ i ∈ l, i ∈ d.code) :
    Tracks d (l.foldl (scopeStep d) ScopeWalk.init) (tags d l) := by
  induction l using List.reverseRecOn with
  | nil => intro r c e; cases e
  | append_singleton l i ih =>
    simp only [tags,List.foldl_append,List.foldl_cons,List.foldl_nil]
    exact next_tracks reg hm _ _ (ih (fun k hk => hl k (by simp [hk]))) i (hl i (by simp))

theorem source_column (reg : Registered d) (hm : d.masked = true) (a : Site) (ha : Ready d a)
    (j : Fin 2) :
    (cfg).base ≤ sourceCol d a j ∧ sourceCol d a j < (cfg).cols - 3 ∧
    ∃ o, d.openingAt o = .identity ∧
      (tags d a.pre).tag (a.reps.getD j.val default).h = .col (sourceCol d a j) o := by
  have ok : (scopeWalk d).ok = true := by
    have g := reg.2.1
    simp only [scopeOk,Bool.and_eq_true] at g
    tauto
  have prior (l : List Instr) (p : ScopeWalk) :
      (l.foldl (scopeStep d) p).ok = true → p.ok = true := by
    induction l generalizing p with
    | nil => exact id
    | cons i l ih =>
      intro h
      have z := ih _ h
      cases i <;> simp only [scopeStep,Bool.and_eq_true] at z <;> try tauto
      split at z <;> exact z
  rw [scopeWalk,ha.unique.code,List.foldl_append,List.foldl_cons] at ok
  have stepok := prior _ _ ok
  simp only [Site.ins,scopeStep,Bool.and_eq_true,beq_iff_eq] at stepok
  have h := List.all_eq_true.mp stepok.2 j.val (List.mem_range.mpr (stepok.1.1.2.symm ▸ j.isLt))
  simp only [Bool.and_eq_true] at h
  have good := h.2
  split at good <;> try contradiction
  rename_i c eq
  have t := tracks reg hm a.pre (fun i hi => by rw [ha.unique.code]; simp [hi])
  obtain ⟨lt,o,ho,tag⟩ := t _ _ eq
  simp only [Bool.and_eq_true,decide_eq_true_eq] at good
  simp only [sourceCol,colOf,tag]
  exact ⟨good.1,lt,o,ho,rfl⟩

theorem hasPlan (reg : Registered d) (sc : Scope d) (hm : d.masked = true) : Nonempty (Plan d) := by
  by_cases ht : d.tables.length = 0
  · exact ⟨.empty ht⟩
  obtain ⟨a,h⟩ := ready_site reg.1 reg.2.1 sc.1 sc.2.1 ht
  have src := source_column reg hm a h
  let slot : Fin 2 → Helpers cfg := fun j =>
    ⟨sourceCol d a j - (cfg).base,by have bound := src j; omega⟩
  have eq (j : Fin 2) : (cfg).base + (slot j).val = sourceCol d a j :=
    Nat.add_sub_of_le (src j).1
  have inj : Function.Injective slot := by
    intro i j e
    have same := (eq i).symm.trans ((congrArg (fun k : Helpers cfg => (cfg).base + k.val) e).trans (eq j))
    have ne := scope_distinct sc a h.unique
    fin_cases i <;> fin_cases j <;> first | rfl | exact False.elim (ne same) | exact False.elim (ne same.symm)
  refine ⟨.table ⟨a,h,⟨slot,inj⟩,?_⟩⟩
  intro j
  obtain ⟨o,ho,tag⟩ := (src j).2.2
  exact ⟨o,ho,by simpa only [Function.Embedding.coeFn_mk,eq] using tag⟩

def checkedPlan (reg : Registered d) (sc : Scope d) (hm : d.masked = true) := Classical.choice (hasPlan reg sc hm)

theorem checked_masking {I K : Type} [Field K]
    (reg : Registered d) (sc : Scope d) (hm : d.masked = true)
    (input : ℕ → F) (bit : ℕ → Bool) (ξ : F) (D : IOP.Geometry cfg I M F K)
    (a : Draw cfg M F) (z : Coins cfg F) (ok : columnGuard reg a)
    (pub : Public cfg M F) (w w' : IOP.Witness cfg M)
    (hw : IOP.Valid cfg (relOf d input bit ξ D (verifierZk d)) w)
    (hw' : IOP.Valid cfg (relOf d input bit ξ D (verifierZk d)) w')
    (safe : d.tables.length ≠ 0 →
      noPoles d bit (IOP.liftTrace cfg D w) z.copy ∧
      noPoles d bit (IOP.liftTrace cfg D w') z.copy) :
    let pass := (guard_iff reg a).mp ((columns_iff reg a).mp ok)
    let b := proverOf d input bit ξ (tape reg a) z (builder bit z D (checkedPlan reg sc hm))
    distribution (tape reg a) pass pub b w = distribution (tape reg a) pass pub b w' := by
  have both (p : Plan d) : safeAt bit z D p w ∧ safeAt bit z D p w' := by
    cases p with
    | empty => exact ⟨trivial,trivial⟩
    | table u =>
      obtain ⟨_,hn⟩ := table_zero reg.1 reg.2.1 u.ready.unique
      exact safe hn
  have pair := both (checkedPlan reg sc hm)
  exact passing_masking reg sc hm input bit ξ D a z ok pub _ w w' hw hw' pair.1 pair.2

#print axioms source_column
#print axioms hasPlan
#print axioms checked_masking
end StarkGen.Zk.Prefix
