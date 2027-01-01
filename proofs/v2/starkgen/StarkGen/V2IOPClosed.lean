import StarkGen.V2IOP
import StarkGen.IOPClosed

/-!
# V2's `guarantee` and `false_bound` without the BCH+25 premise

`guarantee_v2_closed` and `false_bound_v2_closed` are the statements of
`V2.Sound.IOP.guarantee` and `V2.Sound.IOP.false_bound` with the premise
`BCH25_Theorem_4_6 K` removed. The proximity facts come from
`guarantee_closed` / `false_bound_closed` (the ArkLib proof of BCH+25
Theorem 4.6 behind `prox_circle`, `prox_first`, `prox_second`).

Statement class: composed model theorems.
-/

open Polynomial Finset
open scoped Classical
open V2.Sound

set_option linter.unusedSectionVars false
noncomputable section
namespace StarkGen.IOP.AtV2

variable {B E K : Type} [Field B] [Field E] [Field K]

/-- Composed model theorem: `V2.Sound.IOP.guarantee` without `BCH25_Theorem_4_6 K`. -/
theorem guarantee_v2_closed (D : V2.Sound.IOP.Geometry B E K) (A : V2.Sound.IOP.Air E K)
    (m : Finset E) [Nonempty (Outside m)] [Fintype E] [Fintype K]
    (p : Strategy (V2.Sound.IOP.Game D m)) (scan : V2.Sound.IOP.Scan)
    (perm : V2.Sound.IOP.Row ≃ V2.Sound.IOP.Row) (air : V2.Sound.IOP.Relation B E)
    (P : V2.Sound.IOP.Prover D m) {bits layout}
    (C : V2.Sound.IOP.Codes D) (rows : V2.Sound.IOP.RowLayout D A perm air)
    (laws : ∀ r, V2.Sound.IOP.Identities D A m (V2.Sound.IOP.run D m P r) r p bits layout)
    (hf : Nat.card E = (2^31-1)^5) (hg : Nat.card K = (2^31-1)^10)
    (hm : m.card = 2^31-1) :
    prob (event fun r : V2.Sound.IOP.Coins D m =>
      V2.Sound.IOP.Unexplained D A m (V2.Sound.IOP.run D m P r) r scan perm air) ≤ R ∧
    R < unit133 := by
  have gen := guarantee_closed v2 (geo D) (airOf A) m (stratTo D m p) (scanOf scan) perm
    (relOf air) (proverTo D m P) v2_wf (codes_to D C) (rowLayout_to D A rows)
    (laws_to D m A p P laws) (Fintype.card_fin _)
    (field_atom hf) (extension_atom hg hf) (outside_atom m hm hf)
  rw [v2_errorBound] at gen
  refine ⟨le_trans (prob_le_of_equiv (tapeEquiv D m) fun r hr => ?_) gen,
    v2_errorBound ▸ v2_errorBound_lt⟩
  show Unexplained v2 (geo D) (airOf A) m (run v2 (geo D) m (proverTo D m P) (tapeTo D m r))
    (tapeTo D m r) (scanOf scan) perm (relOf air)
  rw [run_to]
  exact unexplained_to D m A _ r scan perm air hr

/-- Composed model theorem: `V2.Sound.IOP.false_bound` without `BCH25_Theorem_4_6 K`. -/
theorem false_bound_v2_closed (D : V2.Sound.IOP.Geometry B E K) (A : V2.Sound.IOP.Air E K)
    (m : Finset E) [Nonempty (Outside m)] [Fintype E] [Fintype K]
    (p : Strategy (V2.Sound.IOP.Game D m)) (bits : V2.Sound.IOP.Bits ≃ V2.Sound.IOP.Row)
    (layout : (Fin 27 → V2.Sound.IOP.Row → E) → V2.Sound.IOP.Links E)
    (P : V2.Sound.IOP.Prover D m) (C : V2.Sound.IOP.Codes D)
    (laws : ∀ r, V2.Sound.IOP.Identities D A m (V2.Sound.IOP.run D m P r) r p bits layout)
    (hf : Nat.card E = (2^31-1)^5) (hg : Nat.card K = (2^31-1)^10)
    (hm : m.card = 2^31-1) :
    prob (event fun r : V2.Sound.IOP.Coins D m =>
      V2.Sound.IOP.FalseAcceptance D A m (V2.Sound.IOP.run D m P r) r) ≤ R ∧
    R < unit133 := by
  have gen := false_bound_closed v2 (geo D) (airOf A) m (stratTo D m p)
    (proverTo D m P) v2_wf (codes_to D C)
    (laws_to D m A p P laws) (Fintype.card_fin _)
    (field_atom hf) (extension_atom hg hf) (outside_atom m hm hf)
  rw [v2_errorBound] at gen
  refine ⟨le_trans (prob_le_of_equiv (tapeEquiv D m) fun r hr => ?_) gen,
    v2_errorBound ▸ v2_errorBound_lt⟩
  show FalseAcceptance v2 (geo D) (airOf A) m (run v2 (geo D) m (proverTo D m P) (tapeTo D m r))
    (tapeTo D m r)
  rw [run_to]
  exact falseAcceptance_to D m A _ r hr

/-- The closed statements are V2's statements with exactly one premise,
`BCH25_Theorem_4_6 K`, removed. -/
example : (type_of% @guarantee_v2_closed) = ∀ {B E K : Type} [Field B] [Field E] [Field K]
    (D : V2.Sound.IOP.Geometry B E K) (A : V2.Sound.IOP.Air E K) (m : Finset E)
    [Nonempty (Outside m)] [Fintype E] [Fintype K] (p : Strategy (V2.Sound.IOP.Game D m))
    (scan : V2.Sound.IOP.Scan) (perm : V2.Sound.IOP.Row ≃ V2.Sound.IOP.Row)
    (air : V2.Sound.IOP.Relation B E) (P : V2.Sound.IOP.Prover D m) {bits layout},
    V2.Sound.IOP.Codes D → V2.Sound.IOP.RowLayout D A perm air →
    (∀ r, V2.Sound.IOP.Identities D A m (V2.Sound.IOP.run D m P r) r p bits layout) →
    Nat.card E = (2^31-1)^5 → Nat.card K = (2^31-1)^10 → m.card = 2^31-1 →
    prob (event fun r : V2.Sound.IOP.Coins D m =>
      V2.Sound.IOP.Unexplained D A m (V2.Sound.IOP.run D m P r) r scan perm air) ≤ R ∧
    R < unit133 := rfl

#print axioms guarantee_v2_closed
#print axioms false_bound_v2_closed

end StarkGen.IOP.AtV2
