import StarkGen.IOPExtraction
import StarkGen.Registration

/-!
# The guarantee with the proximity premise discharged

Composed model theorems. The three `Prox` premises of `IOP.guarantee` and
`IOP.false_bound` are supplied by `prox_circle`, `prox_first`,
`prox_second` (ArkLib's proof of BCH+25 Theorem 4.6 through
`StarkGen/ProxProof.lean`) from the Johnson conditions of `Config.WF`.
`guarantee_ok128` combines the guarantee with the registration check
`Config.ok128` at the M31 atoms.
-/

open Polynomial Finset
open scoped Classical
open V2.Sound

set_option linter.unusedSectionVars false
noncomputable section
namespace StarkGen.IOP

variable {B E K : Type} [Field B] [Field E] [Field K]
variable (cfg : Config)
variable {I₂ : Type} [Fintype I₂] (D : Geometry cfg I₂ B E K) (A : Air cfg I₂ E K)
  (m : Finset E) [Nonempty (Outside m)] [Nonempty (Sample cfg I₂)]
  [Fintype E] [Fintype K]
variable (p : Strategy (Game cfg D m)) (scan : Scan I₂) (perm : Row cfg ≃ Row cfg)
  (R : Relation cfg B E)

/-- Composed model theorem: `guarantee` without the proximity premise. -/
theorem guarantee_closed (P : Prover cfg D m) (wf : cfg.WF) {bits layout slots}
    (C : Codes cfg D) (rows : RowLayout cfg D A perm R)
    (laws : ∀ r, Identities cfg D A m (run cfg D m P r) r p bits layout slots)
    (len : Fintype.card I₂ = cfg.N₂)
    (ha : 1 / (Fintype.card E : ℚ) ≤ cfg.a) (hb : 1 / (Fintype.card K : ℚ) ≤ cfg.b)
    (hc : 1 / (Fintype.card (Outside m) : ℚ) ≤ cfg.c) :
    prob (event fun r : Coins cfg D m =>
      Unexplained cfg D A m (run cfg D m P r) r scan perm R) ≤ ErrorBound cfg :=
  guarantee cfg D A m p scan perm R P wf C rows laws (prox_circle K wf) (prox_first K wf)
    (prox_second K wf) len ha hb hc

/-- Composed model theorem: `false_bound` without the proximity premise. -/
theorem false_bound_closed (P : Prover cfg D m) (wf : cfg.WF) {bits layout slots}
    (C : Codes cfg D) (laws : ∀ r, Identities cfg D A m (run cfg D m P r) r p bits layout slots)
    (len : Fintype.card I₂ = cfg.N₂)
    (ha : 1 / (Fintype.card E : ℚ) ≤ cfg.a) (hb : 1 / (Fintype.card K : ℚ) ≤ cfg.b)
    (hc : 1 / (Fintype.card (Outside m) : ℚ) ≤ cfg.c) :
    prob (event fun r : Coins cfg D m => FalseAcceptance cfg D A m (run cfg D m P r) r) ≤
      ErrorBound cfg :=
  false_bound cfg D A m p bits layout slots P wf C laws (prox_circle K wf) (prox_first K wf)
    (prox_second K wf) len ha hb hc

end StarkGen.IOP

namespace StarkGen.IOP

variable {B E K : Type} [Field B] [Field E] [Field K] [Fintype E] [Fintype K]

/-- Composed registration theorem for M31: if `ok128` accepts the configuration
with the M31 atoms, an unexplained acceptance has probability at most
`2^-128` for the degree-5 and degree-10 extensions and an excluded set of `p`
elements. -/
theorem guarantee_ok128 (cfg : Config) {I₂ : Type} [Fintype I₂]
    (D : Geometry cfg.withM31 I₂ B E K) (A : Air cfg.withM31 I₂ E K)
    (m : Finset E) [Nonempty (Outside m)] [Nonempty (Sample cfg.withM31 I₂)]
    (p : Strategy (Game cfg.withM31 D m)) (scan : Scan I₂)
    (perm : Row cfg.withM31 ≃ Row cfg.withM31) (R : Relation cfg.withM31 B E)
    (P : Prover cfg.withM31 D m) (ok : cfg.withM31.ok128 = true) {bits layout slots}
    (C : Codes cfg.withM31 D) (rows : RowLayout cfg.withM31 D A perm R)
    (laws : ∀ r, Identities cfg.withM31 D A m (run cfg.withM31 D m P r) r p bits layout slots)
    (len : Fintype.card I₂ = cfg.N₂)
    (hf : Nat.card E = (2^31-1)^5) (hg : Nat.card K = (2^31-1)^10) (hm : m.card = 2^31-1) :
    prob (event fun r : Coins cfg.withM31 D m =>
      Unexplained cfg.withM31 D A m (run cfg.withM31 D m P r) r scan perm R) ≤ 1 / 2^128 := by
  obtain ⟨wf, bound⟩ := Config.ok128_sound ok
  exact (guarantee_closed cfg.withM31 D A m p scan perm R P wf C rows laws len (field_atom hf)
    (extension_atom hg hf) (outside_atom m hm hf)).trans bound

#print axioms guarantee_closed
#print axioms false_bound_closed
#print axioms guarantee_ok128

end StarkGen.IOP
