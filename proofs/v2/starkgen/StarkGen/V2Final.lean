import StarkGen.Final

/-!
# Layer 5 at the V2 configuration

The copy-test theorems of `Sound/Trials.lean` and the chain step of
`Sound/QueryBinding.lean` restated with their exact V2 statements and proved
from `StarkGen/Final.lean`; the final-round, residual and final-batch charges
of the V2 configuration are the V2 row costs of `Sound/Transcript.lean`.
-/

open Polynomial Finset
open scoped Classical
open V2.Sound

noncomputable section
namespace StarkGen.V2

section Trials
variable {K : Type} [Field K] [Fintype K]

theorem conceal_bound (t : V2.Sound.CopyTrial K) (h : 1 / (Fintype.card K : ℚ) ≤ atom) :
    prob (event (V2.Sound.conceal t)) ≤ 3724 * atom :=
  (StarkGen.conceal_bound (d₁ := 3192) (d₂ := 532) t atom_nonneg h).trans_eq (by norm_num)

theorem copies_bound (t : V2.Sound.Copies K) (h : 1 / (Fintype.card K : ℚ) ≤ atom) :
    prob (event (V2.Sound.both t)) ≤ 469 * (3724 * atom)^2 :=
  (StarkGen.copies_bound (L := 469) (d₁ := 3192) (d₂ := 532) t atom_nonneg h).trans_eq
    (by norm_num)

end Trials

example : type_of% @V2.Sound.conceal_bound = type_of% @conceal_bound := rfl
example : type_of% @V2.Sound.copies_bound = type_of% @copies_bound := rfl

section Binding
variable {K : Type} [Field K]

theorem chain_start {n : ℕ} {s t : Fin (n+1) → K[X]} {r : Fin (n+1) → K} {a b z : K}
    (hs : IOP.Chain s r a z) (ht : IOP.Chain t r b z)
    (step : ∀ i, (s i).eval (r i) = (t i).eval (r i) → s i = t i) : a = b :=
  StarkGen.chain_start hs ht step

end Binding

example : type_of% @IOP.chain_start = type_of% @chain_start := rfl

/-! The last four rows of `local_bound` at the V2 configuration. -/

section Rows
variable {E K : Type} [Fintype E] [Field K]

theorem copy_row [Field E] (hf : Nat.card E = (2^31-1)^5) (t : V2.Sound.Copies E) :
    prob (event (V2.Sound.both t)) ≤ cost .copy :=
  (StarkGen.copy_charge v2 t atom_nonneg (field_atom hf)).trans_eq (v2_rowCost .copy)

theorem residual_row (hf : Nat.card E = (2^31-1)^5) (z : E → K) (inj : Function.Injective z)
    (t : Polys K 2 20) : prob (event fun w => cancel t (z w)) ≤ cost .residual :=
  (residual_charge v2 t z inj atom_nonneg (field_atom hf)).trans_eq (v2_rowCost .residual)

theorem finalBatch_row (hf : Nat.card E = (2^31-1)^5) (z : E → K) (inj : Function.Injective z)
    (t : Polys K 1 1) : prob (event fun w => cancel t (z w)) ≤ cost .finalBatch :=
  (finalBatch_charge v2 t z inj atom_nonneg (field_atom hf)).trans_eq (v2_rowCost .finalBatch)

theorem finalRounds_row [Nonempty E] (hf : Nat.card E = (2^31-1)^5) (z : E → K) (inj : Function.Injective z)
    (t : Sequence E K 6 1 2) : prob (event (erased z t)) ≤ cost .finalRounds :=
  (finalRounds_charge v2 z inj atom_nonneg (field_atom hf) t).trans_eq (v2_rowCost .finalRounds)

end Rows

#print axioms conceal_bound
#print axioms copies_bound
#print axioms chain_start
#print axioms copy_row
#print axioms residual_row
#print axioms finalBatch_row
#print axioms finalRounds_row

end StarkGen.V2
