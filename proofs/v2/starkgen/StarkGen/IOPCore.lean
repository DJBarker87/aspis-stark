import StarkGen.IOPSemantic

/-!
# Layer 6b, part 7: the core extraction step and its probability, for any configuration

The counterpart of `Sound/Core.lean`. `core` turns an accepting tape outside
`modelFailure` into a solution: a listed column tuple in the code, with
correct claims, the pins, valid rows and zero copy differences. `model_bound`
bounds `modelFailure` by `ErrorBound cfg` through `covered` and the
parametric row charges of `Transcript.lean` (`local_bound`, `integrate`,
`one_submission`), with the proximity premise for the three codes taken as
hypotheses (`p₀ p₁ p₂`; discharged from ArkLib in `StarkGen/IOPClosed.lean`).

Statement classes: `core`, `sound`, `false_implies_failure` are model
theorems about one tape; `model_bound` and `false_bound` are composed model
theorems (probability over the tape).
-/

open Polynomial Finset
open scoped Classical
open V2.Sound
open V2.Sound.IOP (dot boundary fold dual channels Basis Block Lane foldIn Recorded keep unpack)

set_option linter.unusedSectionVars false
noncomputable section
namespace StarkGen.IOP

variable {B E K I J : Type} [Field B] [Field E] [Field K]
variable (cfg : Config)

variable {I₂ : Type} [Fintype I₂] (D : Geometry cfg I₂ B E K) (A : Air cfg I₂ E K)
  (m : Finset E) [Nonempty (Outside m)] [Nonempty (Sample cfg I₂)]
  [Fintype E] [Fintype K] (T : Messages cfg I₂ B E K) (w : Coins cfg D m)
variable (p : Strategy (Game cfg D m))

variable (bits : Bits cfg ≃ Row cfg) (layout : BaseTrace cfg E → Links cfg E)
  (slots : LogUpSlots cfg)

/-- The `k` endpoint functionals of the true answers. -/
def EndpointLaw (v : Tuple cfg E) :=
  ∀ j (i : Fin cfg.k), (v j).eval (points cfg D m w i) =
    (1 + points cfg D m w i ^ 2) ^ (cfg.dO / 2) * trueAnswers cfg D A m w v (slot cfg i) j

/-- Polynomial identities and registration in the strategy of `Transcript.lean`.
The strategy is fixed across tapes in the probability theorem. -/
structure Identities : Prop where
  oracles : Oracles cfg D m T w p
  final : FinalTests cfg D A m T w p
  opening : OpeningTests cfg D A m T w p
  endpoint : ∀ v, listed cfg D T v → InCode cfg D v → EndpointLaw cfg D A m w v
  semantic : ∀ v, listed cfg D T v → InCode cfg D v → SemanticTests cfg D A m T w p bits v
  copy : CopyTests cfg D A m T w p layout slots

structure Solution (v : Tuple cfg E) : Prop where
  member : listed cfg D T v
  code : InCode cfg D v
  samples : agreesOn cfg D T (support cfg D m T w) v
  folds : Backwards cfg D m T w (support cfg D m T w) (primal cfg D m w v)
  base : ∃ a : Fin cfg.base → Row cfg → B, ∀ j i, trace cfg D v j i = D.b (a j i)
  pins : Pins cfg D m T w v
  unique : ∀ u, listed cfg D T u → Pins cfg D m T w u → u = v
  answers : ∀ i j, discrepancy cfg D A m T w v i j = 0
  rows : ValidRows cfg D A m w v
  links : ∀ i, A.link (trace cfg D v) i = 0

attribute [-instance] Fintype.decidablePiFintype in
/-- Model theorem: an accepting tape outside `modelFailure` has a solution. -/
theorem core (wf : cfg.WF) (C : Codes cfg D) (laws : Identities cfg D A m T w p bits layout slots)
    (acc : Accept cfg D A m T w) (outside : w ∉ modelFailure cfg D m p) :
    ∃ v, Solution cfg D A m T w v := by
  have safe := safe_of_outside cfg D m w p outside
  have hit := sampled cfg D A m T w p laws.oracles laws.final safe acc
  have enough : Enough cfg D m w p := by
    by_contra hn
    apply outside
    unfold modelFailure
    rw [mem_union]
    right
    rw [occurs]
    exact ⟨hit, hn⟩
  obtain ⟨c, b⟩ := recover cfg D m T w p wf C laws.oracles enough
  obtain ⟨v, hv, ag, eq⟩ := liftColumns cfg D m T w p wf C laws.oracles enough b
  have size : cfg.d₁ < Fintype.card (Line₁ I₂) :=
    lt_of_lt_of_le wf.d₁_lt (b.size.trans (card_le_univ _))
  obtain ⟨hc, rfl⟩ := circle_member cfg D A m T w p C laws.opening safe size hv eq
  have correct := bindClaims cfg D A m T w p C laws.opening laws.final safe acc hv hc b
  have pin : Pins cfg D m T w v := by
    have ep := laws.endpoint v hv hc
    unfold EndpointLaw at ep
    rw [actual_answers cfg D A m T w correct] at ep
    exact ep
  have rows := constraints cfg D A m T w p safe acc (laws.semantic v hv hc) correct
  exact ⟨v, hv, hc, ag, b, base_descent cfg D T wf C hv, pin,
    fun u hu pu => uniquePin cfg D A m T w p laws.opening safe hu hv pu pin, correct, rows,
    copy_links cfg D A m T w p wf laws.copy safe hv hc rows⟩

attribute [local irreducible] modelFailure rowEvent
attribute [-instance] Fintype.decidablePiFintype in
/-- Model theorem: a tape avoiding all fifteen row events meets the
hypotheses of `core`. -/
theorem sound (wf : cfg.WF) (C : Codes cfg D) (laws : Identities cfg D A m T w p bits layout slots)
    (acc : Accept cfg D A m T w) (good : ∀ i, w ∉ rowEvent (Game cfg D m) p i) :
    ∃ v, Solution cfg D A m T w v := by
  apply core cfg D A m T w p bits layout slots wf C laws acc
  intro bad
  have hg := (covered cfg D m p wf) (x := w) bad
  unfold groups at hg
  rw [mem_biUnion] at hg
  obtain ⟨i, _, hi⟩ := hg
  exact good i hi

/-- This failure predicate mentions only the received symbols, code,
endpoints and constraints. It is independent of the accounting strategy. -/
def FalseAcceptance :=
  Accept cfg D A m T w ∧ ¬ ∃ v, listed cfg D T v ∧ InCode cfg D v ∧ Pins cfg D m T w v ∧
    ValidRows cfg D A m w v ∧ ∀ i, A.link (trace cfg D v) i = 0

theorem false_implies_failure (wf : cfg.WF) (C : Codes cfg D)
    (laws : Identities cfg D A m T w p bits layout slots)
    (bad : FalseAcceptance cfg D A m T w) : w ∈ modelFailure cfg D m p := by
  by_contra h
  obtain ⟨v, s⟩ := core cfg D A m T w p bits layout slots wf C laws bad.1 h
  exact bad.2 ⟨v, s.member, s.code, s.pins, s.rows, s.links⟩

/-- Composed model theorem: the extended failure event has probability at
most `ErrorBound cfg`, for any strategy. -/
theorem model_bound (wf : cfg.WF)
    (p₀ : Prox K cfg.N₀ cfg.dO cfg.T₀ 1 cfg.K₀) (p₁ : Prox K cfg.N₁ cfg.d₁ cfg.T₁ 3 cfg.K₁)
    (p₂ : Prox K cfg.N₂ cfg.d₂ cfg.T₂ 3 cfg.K₂) (len : Fintype.card I₂ = cfg.N₂)
    (ha : 1 / (Fintype.card E : ℚ) ≤ cfg.a) (hb : 1 / (Fintype.card K : ℚ) ≤ cfg.b)
    (hc : 1 / (Fintype.card (Outside m) : ℚ) ≤ cfg.c) :
    prob (modelFailure cfg D m p) ≤ ErrorBound cfg :=
  (prob_mono (covered cfg D m p wf)).trans
    (one_submission _ cfg.rowCost (fun i => integrate (Game cfg D m) cfg.rowCost p i
      (local_bound cfg m D.e D.nodes wf p₀ p₁ p₂ len ha hb hc D.e.injective i)))

theorem bind_event {Ω : Type} [Fintype Ω] (P : Ω → Prop) (L : Finset Ω)
    (h : ∀ r, P r → r ∈ L) : prob (event P) ≤ prob L :=
  prob_mono (fun r hr => h r (occurs.mp hr))

/-- Composed model theorem: false acceptance by any prover has probability
at most `ErrorBound cfg`. -/
theorem false_bound (P : Prover cfg D m) (wf : cfg.WF) (C : Codes cfg D)
    (laws : ∀ r, Identities cfg D A m (run cfg D m P r) r p bits layout slots)
    (p₀ : Prox K cfg.N₀ cfg.dO cfg.T₀ 1 cfg.K₀) (p₁ : Prox K cfg.N₁ cfg.d₁ cfg.T₁ 3 cfg.K₁)
    (p₂ : Prox K cfg.N₂ cfg.d₂ cfg.T₂ 3 cfg.K₂) (len : Fintype.card I₂ = cfg.N₂)
    (ha : 1 / (Fintype.card E : ℚ) ≤ cfg.a) (hb : 1 / (Fintype.card K : ℚ) ≤ cfg.b)
    (hc : 1 / (Fintype.card (Outside m) : ℚ) ≤ cfg.c) :
    prob (event fun r : Coins cfg D m => FalseAcceptance cfg D A m (run cfg D m P r) r) ≤
      ErrorBound cfg :=
  (bind_event (fun r => FalseAcceptance cfg D A m (run cfg D m P r) r) (modelFailure cfg D m p)
    (fun r => false_implies_failure cfg D A m (run cfg D m P r) r p bits layout slots wf C
      (laws r))).trans (model_bound cfg D m p wf p₀ p₁ p₂ len ha hb hc)

#print axioms core
#print axioms sound
#print axioms false_implies_failure
#print axioms model_bound
#print axioms false_bound

end StarkGen.IOP
