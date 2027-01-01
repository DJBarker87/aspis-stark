import StarkGen.Bytecode.Layout
import Sound.Field

/-!
# `registered_sound`

For a description `d` that passes registration (`Registered d`) and rule S8,
the composed theorem `StarkGen.IOP.guarantee_ok128` applies to `airOf d` with
the relation `relOf d`, the identity row permutation and the copy layout
`layoutOf d bit`. The premises it needs are discharged as follows:

* `ok : (configOf d).withM31.ok128 = true` is the third conjunct of
  `Registered d`;
* `RowLayout` is `rowLayout` (`Layout.lean`, from `validate` and S8);
* of `Identities`: `final.evaluation` is `evaluation_of` (the query weights of
  `airOf` are circle-basis weights of the geometry), `copy.char` is `char_of`
  (rule S7 with `|E| = p^5`), `copy.links` holds by the definition of
  `airOf.link` (`links_of`).

The other fields of `Identities` are collected in `Remaining`, a premise of
`registered_sound`: the strategy fields (`oracles`, `final.residuals`,
`final.pair`, `final.partialSums`, `opening`, `semantic`, `copy.tests`), the
geometry field `endpoint`, and `copy.equations`. `BYTECODE.md` section 4 lists,
for each, what it needs and where V2 proves it. `Codes` is a premise about the
geometry, independent of the description.
-/

open Polynomial Finset
open scoped Classical
open V2.Sound
open V2.Sound.IOP (dot boundary fold dual channels Basis Block Lane foldIn Recorded keep unpack
  collect linear_pair ChecksRow allZero)

set_option linter.unusedSectionVars false
noncomputable section

namespace StarkGen.IOP

variable {B E K : Type} [Field B] [Field E] [Field K]
variable (cfg : Config)
variable {I₂ : Type} [Fintype I₂] (D : Geometry cfg I₂ B E K) (A : Air cfg I₂ E K)
  (m : Finset E) [Nonempty (Outside m)] [Nonempty (Sample cfg I₂)]
  [Fintype E] [Fintype K] (T : Messages cfg I₂ B E K) (w : Coins cfg D m)
variable (p : Strategy (Game cfg D m))
variable (bits : Bits cfg ≃ Row cfg) (layout : BaseTrace cfg E → Links cfg E)
  (slots : LogUpSlots cfg)

/-- The fields of `Identities` other than `final.evaluation`, `copy.char` and
`copy.links`, with the statements of `FinalTests`, `CopyTests` and
`Identities` unchanged. -/
structure Remaining : Prop where
  oracles : Oracles cfg D m T w p
  residuals : Recorded (msg cfg D m w p .residual : Polys K 2 (cfg.q - 1))
      (residual cfg D m w (left cfg D m T w)) ∧
    Recorded (msg cfg D m w p .residual : Polys K 2 (cfg.q - 1))
      (residual cfg D m w (right cfg D m T w))
  pair : Recorded (msg cfg D m w p .finalBatch : Polys K 1 1) (lastError cfg D A m T w)
  partialSums : ∃ t : Fin cfg.f → K[X],
    ChainN t (lastPoint cfg D m w) (dot T.final (lastWeight cfg D A m w))
      (A.finalEval T.final (lastPoint cfg D m w) *
        A.finalEval (lastWeight cfg D A m w) (lastPoint cfg D m w)) ∧
    ∀ i, Recorded ((msg cfg D m w p .finalRounds : Sequence E K cfg.f 1 2) i
      (prefixAt i (w .finalRounds : Fin cfg.f → E))) ((T.certificate i).val - t i)
  opening : OpeningTests cfg D A m T w p
  endpoint : ∀ v, listed cfg D T v → InCode cfg D v → EndpointLaw cfg D A m w v
  semantic : ∀ v, listed cfg D T v → InCode cfg D v → SemanticTests cfg D A m T w p bits v
  tests : ∀ u, projectedList cfg D T u →
    let L := layout (fun j => D.read (u j))
    (∃ i, L.broken i) → ∃ i, L.broken i ∧ ∃ j,
      let pair := (msg cfg D m w p .copy : Copies E cfg.L (cfg.links * cfg.dLink) (4 * cfg.links)) j
      L.Trial i pair.1 ∧ L.Trial i pair.2
  equations : ∀ v, listed cfg D T v → InCode cfg D v →
    let z : Challenges E := w .copy
    let L := layout (trace cfg D v)
    LogUp cfg D A m w L z.1 slots.lane₁ slots.a₁ slots.b₁ v ∧
      LogUp cfg D A m w L z.2 slots.lane₂ slots.a₂ slots.b₂ v

theorem identities_of (R : Remaining cfg D A m T w p bits layout slots)
    (evaluation : ∀ v i, (D.last.poly v).eval (D.nodes.z i) = dot v (A.queryWeight i))
    (char : ∀ n : ℕ, 0 < n → n ≤ cfg.links → (n : E) ≠ 0)
    (links : ∀ t i, A.link t i = if i ∈ (layout t).enabled then
      (layout t).src i - (layout t).dst i else 0) :
    Identities cfg D A m T w p bits layout slots :=
  ⟨R.oracles, ⟨evaluation, R.residuals, R.pair, R.partialSums⟩, R.opening, R.endpoint, R.semantic,
    ⟨char, links, R.tests, R.equations⟩⟩

end StarkGen.IOP

namespace StarkGen.Bytecode

open StarkGen

variable {B E K I₂ : Type} [Field B] [Field E] [Field K]

/-- V2's `basisDot` (`lean436/P7/Air.lean`) for any basis. -/
theorem basis_dot {I : Type} [Fintype I] [DecidableEq I] (b : Basis I K) (x : K) (v : I → K) :
    dot v (basisWeight b x) = (b.poly v).eval x := by
  have h : ∑ i, v i • (Pi.single i 1 : I → K) = v := by
    funext j
    simp [Finset.sum_apply, Pi.single_apply]
  conv => rhs; rw [← h]
  rw [map_sum, eval_finsetSum]
  simp only [dot, basisWeight, map_smul, eval_smul, smul_eq_mul]

theorem evaluation_of (d : Description) (pub : ℕ → E) (bit : ℕ → Bool) (ξ : E)
    (D : IOP.Geometry (cfgOf d) I₂ B E K) (zk : ZkWeights (cfgOf d) E K) :
    ∀ v i, (D.last.poly v).eval (D.nodes.z i) = dot v ((airOf d pub bit ξ D zk).queryWeight i) := by
  intro v i
  exact (basis_dot D.last _ v).symm

/-- A field with `p^5` elements has characteristic `p`. -/
theorem natCast_ne_zero [Fintype E] (hE : Nat.card E = (2 ^ 31 - 1) ^ 5) (n : ℕ) (h0 : 0 < n)
    (hn : n < 2 ^ 31 - 1) : (n : E) ≠ 0 := by
  obtain ⟨k, hprime, hcard⟩ := FiniteField.card E (ringChar E)
  have hp : (2 ^ 31 - 1).Prime := V2.Sound.prime_p
  rw [Nat.card_eq_fintype_card] at hE
  have hdvd : ringChar E ∣ (2 ^ 31 - 1) ^ 5 := by
    rw [← hE, hcard]
    exact dvd_pow_self _ k.ne_zero
  have hchar : ringChar E = 2 ^ 31 - 1 :=
    (Nat.prime_dvd_prime_iff_eq hprime hp).mp (hprime.dvd_of_dvd_pow hdvd)
  intro hz
  have := (ringChar.spec E n).mp hz
  rw [hchar] at this
  exact absurd (Nat.le_of_dvd h0 this) (by omega)

theorem char_of [Fintype E] (d : Description) (hs : scopeOk d = true)
    (hE : Nat.card E = (2 ^ 31 - 1) ^ 5) :
    ∀ n : ℕ, 0 < n → n ≤ (cfgOf d).links → (n : E) ≠ 0 := by
  intro n h0 hn
  have h7 : d.protocol.links < P := by
    simp only [scopeOk, Bool.and_eq_true, decide_eq_true_eq] at hs
    exact hs.2
  have : (cfgOf d).links = d.protocol.links := rfl
  exact natCast_ne_zero hE n h0 (by unfold P at h7; omega)

theorem links_of (d : Description) (pub : ℕ → E) (bit : ℕ → Bool) (ξ : E)
    (D : IOP.Geometry (cfgOf d) I₂ B E K) (zk : ZkWeights (cfgOf d) E K) :
    ∀ t i, (airOf d pub bit ξ D zk).link t i = if i ∈ (layoutOf d bit t).enabled then
      (layoutOf d bit t).src i - (layoutOf d bit t).dst i else 0 :=
  fun _ _ => rfl

/-- Soundness of a registered description in the parametric model: for every
description that passes registration and rule S8, every geometry satisfying
`Codes`, every prover and every strategy for which the remaining fields of
`Identities` hold at every tape, an unexplained acceptance has probability at
most `2^-128` over the verifier's coins, for the relation `relOf d`. -/
theorem registered_sound (d : Description) (hreg : Registered d) (h8 : s8 d = true)
    [Fintype E] [Fintype K] (pub : ℕ → E) (bit : ℕ → Bool) (ξ : E) [Fintype I₂]
    (D : IOP.Geometry (cfgOf d) I₂ B E K) (zk : ZkWeights (cfgOf d) E K)
    (m : Finset E) [Nonempty (Outside m)] [Nonempty (StarkGen.Sample (cfgOf d) I₂)]
    (p : Strategy (IOP.Game (cfgOf d) D m)) (scan : IOP.Scan I₂)
    (P : IOP.Prover (cfgOf d) D m) {bits : IOP.Bits (cfgOf d) ≃ IOP.Row (cfgOf d)}
    {slots : IOP.LogUpSlots (cfgOf d)}
    (C : IOP.Codes (cfgOf d) D)
    (rest : ∀ r, IOP.Remaining (cfgOf d) D (airOf d pub bit ξ D zk) m (IOP.run (cfgOf d) D m P r) r p
      bits (layoutOf d bit) slots)
    (len : Fintype.card I₂ = (configOf d).N₂)
    (hf : Nat.card E = (2 ^ 31 - 1) ^ 5) (hg : Nat.card K = (2 ^ 31 - 1) ^ 10)
    (hm : m.card = 2 ^ 31 - 1) :
    prob (event fun r : IOP.Coins (cfgOf d) D m =>
      IOP.Unexplained (cfgOf d) D (airOf d pub bit ξ D zk) m (IOP.run (cfgOf d) D m P r) r scan
        (Equiv.refl _) (relOf d pub bit ξ D zk)) ≤ 1 / 2 ^ 128 :=
  IOP.guarantee_ok128 (configOf d) D (airOf d pub bit ξ D zk) m p scan (Equiv.refl _)
    (relOf d pub bit ξ D zk) P hreg.2.2 C (rowLayout d hreg.1 h8 pub bit ξ D zk)
    (fun r => IOP.identities_of _ _ _ _ _ _ _ _ _ _ (rest r) (evaluation_of d pub bit ξ D zk)
      (char_of d hreg.2.1 hf) (links_of d pub bit ξ D zk))
    len hf hg hm

#print axioms registered_sound

end StarkGen.Bytecode
