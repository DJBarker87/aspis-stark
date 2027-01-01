import StarkGen.Bytecode.Layout

open Polynomial Finset
noncomputable section
namespace StarkGen.Bytecode
variable {E : Type} [Field E] {d : Description}

/-- A total bound even for a default entry. Out-of-range windows have zero length. -/
theorem span_bound {tb : Table} (h : windowsOk tb = true) (w : ℕ) :
    (tb.span w).2 ≤ tb.nLanes := by
  by_cases hw : w < tb.windows.length
  · exact le_trans (Nat.le_add_left _ _) (span_le h w hw)
  · have hn := List.getElem?_eq_none (Nat.le_of_not_lt hw) (l := tb.windows)
    unfold Table.span
    cases tb.windows.length <;> simp only [span, hn, Nat.zero_le]

theorem fingerprint_degree {c : Config} (t : IOP.BaseTrace c E) (e : Entry)
    (h : windowsOk (theTable d) = true) :
    (fingerprint d t e).natDegree ≤ (theTable d).nLanes := by
  apply (natDegree_add_le _ _).trans
  refine max_le (by rw [natDegree_C]; exact Nat.zero_le _) ?_
  apply natDegree_sum_le_of_forall_le
  intro i hi
  apply natDegree_mul_le.trans
  rw [natDegree_C, add_zero, natDegree_X_pow]
  exact le_trans (mem_range.mp hi : i + 1 ≤ _) (span_bound h e.window)

/-- Rule 13 measures the largest lane count across tables. -/
theorem linkDegree_of (hv : validOk d = true) (bit : ℕ → Bool)
    (t : IOP.BaseTrace (cfgOf d) E) (i : Fin (cfgOf d).links) :
    ((layoutOf d bit t).src i).natDegree ≤ (cfgOf d).dLink ∧
    ((layoutOf d bit t).dst i).natDegree ≤ (cfgOf d).dLink := by
  have hd : d.protocol.linkDegree = linkDegreeCount d ∧ d.protocol.links = linksCount d := by
    simp only [validOk, Bool.and_eq_true, beq_iff_eq] at hv
    exact ⟨hv.2, hv.1.2⟩
  have ht : theTable d ∈ d.tables := by
    unfold theTable
    cases h : d.tables with
    | nil =>
      have hi : i.val < d.protocol.links := i.isLt
      rw [hd.2] at hi
      simp [linksCount, h] at hi
    | cons => simp
  have hm : ∀ (l : List ℕ) (b : ℕ) (a : ℕ), a ∈ l → a ≤ l.foldl max b := by
    have aux : ∀ (l : List ℕ) (b : ℕ), b ≤ l.foldl max b := by
      intro l
      induction l with
      | nil => exact fun _ => le_rfl
      | cons x l ih => exact fun b => le_trans (le_max_left b x) (ih _)
    intro l
    induction l with
    | nil => simp
    | cons x l ih =>
      intro b a ha
      rcases List.mem_cons.mp ha with rfl | h
      · exact le_trans (le_max_right b _) (aux l _)
      · exact ih _ _ h
  have hl : (theTable d).nLanes ≤ (cfgOf d).dLink := by
    change _ ≤ d.protocol.linkDegree
    rw [hd.1]
    exact hm _ _ _ (List.mem_map.mpr ⟨_, ht, rfl⟩)
  have hw := table_windows (valid_tables hv _ ht)
  exact ⟨(fingerprint_degree t (pairEntry d i) hw).trans hl,
    (fingerprint_degree t (partner d (pairEntry d i)) hw).trans hl⟩

#print axioms linkDegree_of
end StarkGen.Bytecode
