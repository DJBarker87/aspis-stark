import StarkGen.V2IOPBridge

/-!
# V2's `guarantee` recovered from the parametric `guarantee` at `v2`

`guarantee_v2` has exactly the type of `V2.Sound.IOP.guarantee` (checked by
`example ... := rfl` below). Its proof instantiates the parametric
`StarkGen.IOP.guarantee` at the configuration `v2`, with the geometry, AIR,
strategy, prover, scan and relation carried over by `V2IOPBridge`, the three
proximity premises obtained from V2's `BCH25_Theorem_4_6 K` premise through
`prox_of_row`, and `ErrorBound v2 = R` (`v2_errorBound`). The probability is
carried across the tape equivalence `tapeEquiv`: every V2 tape on which the V2
acceptance is unexplained maps to a parametric tape on which the parametric
acceptance is unexplained (`unexplained_to`).

Statement class: composed model theorem (`guarantee_v2`); translation lemmas
otherwise.
-/

open Polynomial Finset
open scoped Classical
open V2.Sound

set_option linter.unusedSectionVars false
set_option maxHeartbeats 400000
noncomputable section
namespace StarkGen.IOP.AtV2

variable {B E K : Type} [Field B] [Field E] [Field K]

/-- Counting transport: an injective map of sample spaces of equal size that
sends `P` into `Q` does not lower the probability. -/
theorem prob_le_of_equiv {Ω Ω' : Type} [Fintype Ω] [Fintype Ω'] (e : Ω ≃ Ω')
    {P : Ω → Prop} {Q : Ω' → Prop} (h : ∀ r, P r → Q (e r)) :
    prob (event P) ≤ prob (event Q) := by
  unfold prob
  rw [Fintype.card_congr e]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  exact_mod_cast Finset.card_le_card_of_injOn e
    (fun r hr => by
      simp only [event, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq,
        Finset.mem_filter] at hr ⊢
      exact h r hr)
    e.injective.injOn

section Trans
variable [Fintype E] [Fintype K] (D : V2.Sound.IOP.Geometry B E K) (m : Finset E)
  [Nonempty (Outside m)] (A : V2.Sound.IOP.Air E K) (T : V2.Sound.IOP.Messages B E K)
  (w : V2.Sound.IOP.Coins D m)

theorem half_dO : v2.dO / 2 = 512 := rfl

theorem point0 : points v2 (geo D) m (tapeTo D m w) ⟨0, by decide⟩ = (V2.Sound.IOP.points D m w).1 := rfl
theorem point1 : points v2 (geo D) m (tapeTo D m w) ⟨1, by decide⟩ = (V2.Sound.IOP.points D m w).2.1 := rfl
theorem point2 : points v2 (geo D) m (tapeTo D m w) ⟨2, by decide⟩ = (V2.Sound.IOP.points D m w).2.2 := rfl
theorem slot0 : slot v2 ⟨0, by decide⟩ = (4 : Fin 7) := rfl
theorem slot1 : slot v2 ⟨1, by decide⟩ = (5 : Fin 7) := rfl
theorem slot2 : slot v2 ⟨2, by decide⟩ = (6 : Fin 7) := rfl

theorem pins_from {v : Tuple v2 E}
    (h : Pins v2 (geo D) m (msgsOf T) (tapeTo D m w) v) : V2.Sound.IOP.Pins D m T w v := by
  intro j
  have h0 := h j ⟨0, by decide⟩
  have h1 := h j ⟨1, by decide⟩
  have h2 := h j ⟨2, by decide⟩
  rw [point0, slot0, half_dO] at h0
  rw [point1, slot1, half_dO] at h1
  rw [point2, slot2, half_dO] at h2
  exact ⟨h0, h1, h2⟩

theorem pins_to {v : Tuple v2 E}
    (h : V2.Sound.IOP.Pins D m T w v) : Pins v2 (geo D) m (msgsOf T) (tapeTo D m w) v := by
  intro j i
  obtain ⟨h0, h1, h2⟩ := h j
  match i with
  | ⟨0, _⟩ => rw [point0, slot0, half_dO]; exact h0
  | ⟨1, _⟩ => rw [point1, slot1, half_dO]; exact h1
  | ⟨2, _⟩ => rw [point2, slot2, half_dO]; exact h2
  | ⟨n+3, h⟩ => exact absurd h (show ¬ (n + 3 < 3) by omega)

theorem backwards_from (S : Finset V2.Sound.Line₁) (c : V2.Sound.IOP.Row → K)
    (h : Backwards v2 (geo D) m (msgsOf T) (tapeTo D m w) S c) :
    V2.Sound.IOP.Backwards D m T w S c := by
  obtain ⟨hs, ha, hm, hf⟩ := h
  refine ⟨hs, fun i hi => ?_, hm, hf⟩
  have e := ha i hi
  rw [Bword_to D m T w] at e
  exact e

theorem solution_from {v : Tuple v2 E}
    (s : Solution v2 (geo D) (airOf A) m (msgsOf T) (tapeTo D m w) v) :
    V2.Sound.IOP.Solution D A m T w v where
  member := s.member
  code := s.code
  samples := by
    have h := s.samples
    rw [support_to] at h
    exact h
  folds := by
    have h := s.folds
    rw [support_to, primal_to] at h
    exact backwards_from D m T w _ _ h
  base := by
    obtain ⟨a, ha⟩ := s.base
    exact ⟨a, fun j i => by rw [← trace_to]; exact ha j i⟩
  pins := pins_from D m T w s.pins
  unique u hu hp := s.unique u hu (pins_to D m T w hp)
  answers := s.answers
  rows := s.rows
  links := by rw [← trace_to]; exact s.links

variable (scan : V2.Sound.IOP.Scan) (perm : V2.Sound.IOP.Row ≃ V2.Sound.IOP.Row)
  (air : V2.Sound.IOP.Relation B E)

theorem saved_to :
    saved v2 (geo D) m (msgsOf T) (tapeTo D m w) (scanOf scan) = V2.Sound.IOP.saved D m T w scan := by
  unfold saved V2.Sound.IOP.saved takeGood V2.Sound.IOP.takeGood
  rw [support_to]
  generalize V2.Sound.IOP.support D m T w = S
  congr!

theorem decode_to (S : Finset V2.Sound.Line₁) :
    decode v2 (geo D) (msgsOf T) S = V2.Sound.IOP.decode D T S := by
  unfold decode V2.Sound.IOP.decode solve V2.Sound.IOP.solve
  funext j r
  congr!

theorem extract_to :
    extract v2 (geo D) m (msgsOf T) (tapeTo D m w) (scanOf scan) perm (relOf air) =
      V2.Sound.IOP.extract D m T w scan perm air := by
  unfold extract V2.Sound.IOP.extract
  rw [saved_to]
  generalize V2.Sound.IOP.saved D m T w scan = S
  dsimp only
  rw [decode_to]
  first | rfl | congr!

theorem unexplained_to (bad : V2.Sound.IOP.Unexplained D A m T w scan perm air) :
    Unexplained v2 (geo D) (airOf A) m (msgsOf T) (tapeTo D m w) (scanOf scan) perm (relOf air) := by
  refine ⟨accept_to D m A T w bad.1, ?_⟩
  rintro ⟨v, a, hv, ha, hval, hrow⟩
  rw [extract_to] at ha
  exact bad.2 ⟨v, a, solution_from D m A T w hv, ha, hval, fun j i => by
    rw [← trace_to]; exact hrow j i⟩

theorem falseAcceptance_to (bad : V2.Sound.IOP.FalseAcceptance D A m T w) :
    FalseAcceptance v2 (geo D) (airOf A) m (msgsOf T) (tapeTo D m w) := by
  refine ⟨accept_to D m A T w bad.1, ?_⟩
  rintro ⟨v, hl, hc, hp, hr, hk⟩
  exact bad.2 ⟨v, hl, hc, pins_from D m T w hp, hr, by rw [← trace_to]; exact hk⟩

/-- The V2 identities, read at a parametric tape through the inverse tape map. -/
theorem laws_to (p : Strategy (V2.Sound.IOP.Game D m)) (P : V2.Sound.IOP.Prover D m)
    {bits layout}
    (laws : ∀ r, V2.Sound.IOP.Identities D A m (V2.Sound.IOP.run D m P r) r p bits layout) :
    ∀ r, Identities v2 (geo D) (airOf A) m (run v2 (geo D) m (proverTo D m P) r) r
      (stratTo D m p) bits (fun t => linksOf (layout t)) slotsV2 := fun r => by
  have h := identities_to D m A (V2.Sound.IOP.run D m P (tapeFrom D m r)) (tapeFrom D m r) p
    (laws (tapeFrom D m r))
  rw [← run_to, to_from] at h
  exact h

end Trans

/-- Composed model theorem: V2's `guarantee`, with its exact statement,
obtained from the parametric `StarkGen.IOP.guarantee` at `v2`. -/
theorem guarantee_v2 (D : V2.Sound.IOP.Geometry B E K) (A : V2.Sound.IOP.Air E K) (m : Finset E)
    [Nonempty (Outside m)] [Fintype E] [Fintype K]
    (p : Strategy (V2.Sound.IOP.Game D m)) (scan : V2.Sound.IOP.Scan)
    (perm : V2.Sound.IOP.Row ≃ V2.Sound.IOP.Row) (air : V2.Sound.IOP.Relation B E)
    (P : V2.Sound.IOP.Prover D m) {bits layout}
    (C : V2.Sound.IOP.Codes D) (rows : V2.Sound.IOP.RowLayout D A perm air)
    (laws : ∀ r, V2.Sound.IOP.Identities D A m (V2.Sound.IOP.run D m P r) r p bits layout)
    (bch25_theorem_4_6 : BCH25_Theorem_4_6 K)
    (hf : Nat.card E = (2^31-1)^5) (hg : Nat.card K = (2^31-1)^10)
    (hm : m.card = 2^31-1) :
    prob (event fun r : V2.Sound.IOP.Coins D m =>
      V2.Sound.IOP.Unexplained D A m (V2.Sound.IOP.run D m P r) r scan perm air) ≤ R ∧
    R < unit133 := by
  have lawsGen := laws_to D m A p P laws
  have gen := guarantee v2 (geo D) (airOf A) m (stratTo D m p) (scanOf scan) perm (relOf air)
    (proverTo D m P) v2_wf (codes_to D C) (rowLayout_to D A rows) lawsGen
    (prox_of_row bch25_theorem_4_6 hg Row.circle) (prox_of_row bch25_theorem_4_6 hg Row.first)
    (prox_of_row bch25_theorem_4_6 hg Row.second) (Fintype.card_fin _)
    (field_atom hf) (extension_atom hg hf) (outside_atom m hm hf)
  rw [v2_errorBound] at gen
  refine ⟨le_trans (prob_le_of_equiv (tapeEquiv D m) fun r hr => ?_) gen,
    v2_errorBound ▸ v2_errorBound_lt⟩
  show Unexplained v2 (geo D) (airOf A) m (run v2 (geo D) m (proverTo D m P) (tapeTo D m r))
    (tapeTo D m r) (scanOf scan) perm (relOf air)
  rw [run_to]
  exact unexplained_to D m A _ r scan perm air hr

example : type_of% @V2.Sound.IOP.guarantee = type_of% @guarantee_v2 := rfl

/-- Composed model theorem: V2's `false_bound`, with its exact statement,
obtained from the parametric `StarkGen.IOP.false_bound` at `v2`. -/
theorem false_bound_v2 (D : V2.Sound.IOP.Geometry B E K) (A : V2.Sound.IOP.Air E K)
    (m : Finset E) [Nonempty (Outside m)] [Fintype E] [Fintype K]
    (p : Strategy (V2.Sound.IOP.Game D m)) (bits : V2.Sound.IOP.Bits ≃ V2.Sound.IOP.Row)
    (layout : (Fin 27 → V2.Sound.IOP.Row → E) → V2.Sound.IOP.Links E)
    (P : V2.Sound.IOP.Prover D m) (C : V2.Sound.IOP.Codes D)
    (laws : ∀ r, V2.Sound.IOP.Identities D A m (V2.Sound.IOP.run D m P r) r p bits layout)
    (bch25_theorem_4_6 : BCH25_Theorem_4_6 K)
    (hf : Nat.card E = (2^31-1)^5) (hg : Nat.card K = (2^31-1)^10)
    (hm : m.card = 2^31-1) :
    prob (event fun r : V2.Sound.IOP.Coins D m =>
      V2.Sound.IOP.FalseAcceptance D A m (V2.Sound.IOP.run D m P r) r) ≤ R ∧
    R < unit133 := by
  have gen := false_bound v2 (geo D) (airOf A) m (stratTo D m p) bits
    (fun t => linksOf (layout t)) slotsV2 (proverTo D m P) v2_wf (codes_to D C)
    (laws_to D m A p P laws)
    (prox_of_row bch25_theorem_4_6 hg Row.circle) (prox_of_row bch25_theorem_4_6 hg Row.first)
    (prox_of_row bch25_theorem_4_6 hg Row.second) (Fintype.card_fin _)
    (field_atom hf) (extension_atom hg hf) (outside_atom m hm hf)
  rw [v2_errorBound] at gen
  refine ⟨le_trans (prob_le_of_equiv (tapeEquiv D m) fun r hr => ?_) gen,
    v2_errorBound ▸ v2_errorBound_lt⟩
  show FalseAcceptance v2 (geo D) (airOf A) m (run v2 (geo D) m (proverTo D m P) (tapeTo D m r))
    (tapeTo D m r)
  rw [run_to]
  exact falseAcceptance_to D m A _ r hr

example : type_of% @V2.Sound.IOP.false_bound = type_of% @false_bound_v2 := rfl

#print axioms prob_le_of_equiv
#print axioms solution_from
#print axioms extract_to
#print axioms unexplained_to
#print axioms guarantee_v2
#print axioms false_bound_v2

end StarkGen.IOP.AtV2
