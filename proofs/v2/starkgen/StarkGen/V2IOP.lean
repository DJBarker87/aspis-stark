import StarkGen.V2IOPBridge

/-!
# V2 extraction with the fixed enumeration

The V2 decision embeds at the identity permutation. The translated V2
strategy ignores the permutation, so each row event at that embedding
also occurs at every other permutation. We count the row events on the
product tape and use the parametric charges.
-/

open Polynomial Finset
open scoped Classical
open V2.Sound

set_option linter.unusedSectionVars false
set_option maxRecDepth 4096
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

private theorem prod_ignore {X : Type} [Fintype X] (P : X → Prop) (Y : Type)
    [Fintype Y] [Nonempty Y] :
    prob (event fun z : X × Y => P z.1) = prob (event P) := by
  have h := independent P (fun _ : Y => True)
  have e : prob (event fun _ : Y => True) = 1 := by
    simp [event, prob, Fintype.card_ne_zero]
  rw [e,mul_one] at h
  simpa only [and_true] using h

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

attribute [local irreducible] modelFailure rowEvent

section Charges
variable {cfg : Config} {I : Type} [Fintype I] {D' : Geometry cfg I B E K}
  {A' : Air cfg I E K} {m' : Finset E} [Nonempty (Outside m')] [Nonempty (Sample cfg I)]
  {T' : Messages cfg I B E K} {w' : Coins cfg D' m'} {p' : Strategy (Game cfg D' m')}


attribute [-instance] Fintype.decidablePiFintype in
theorem unexplained_row {scan perm air} (rows : RowLayout cfg D' A' perm air)
    (bad : Unexplained cfg D' A' m' T' w' scan perm air) (wf : cfg.WF) (C : Codes cfg D')
    {bits layout slots} (laws' : Identities cfg D' A' m' T' w' p' bits layout slots) :
    ∃ i ∈ tests, w' ∈ rowEvent (Game cfg D' m') p' i := by
  have h := inclusion cfg D' A' m' T' w' p' scan perm air wf C rows laws' bad
  have hit := covered cfg D' m' p' wf (x := w') h
  exact mem_biUnion.mp hit

attribute [-instance] Fintype.decidablePiFintype in
theorem false_row (bad : FalseAcceptance cfg D' A' m' T' w') (wf : cfg.WF) (C : Codes cfg D')
    {bits layout slots} (laws' : Identities cfg D' A' m' T' w' p' bits layout slots) :
    ∃ i ∈ tests, w' ∈ rowEvent (Game cfg D' m') p' i := by
  have h := false_implies_failure cfg D' A' m' T' w' p' bits layout slots wf C laws' bad
  have hit := covered cfg D' m' p' wf (x := w') h
  exact mem_biUnion.mp hit
end Charges

theorem row_extend (p : Strategy (V2.Sound.IOP.Game D m)) (i : Test) (σ : QueryPerm)
    (h : tapeTo D m w ∈ rowEvent (Game v2 (geo D) m) (stratTo D m p) i) :
    tapeEquiv D m (w,σ) ∈ rowEvent (Game v2 (geo D) m) (stratTo D m p) i := by
  have hist : histFrom D m (before _ i (tapeEquiv D m (w,σ))) = before _ i w := by
    funext j
    exact congrFun (congrArg Prod.fst ((tapeEquiv D m).symm_apply_apply (w,σ))) j.val
  simp only [rowEvent, occurs, play, stratTo, hist, hist_before] at h ⊢
  cases i <;> exact h

attribute [-instance] Fintype.decidablePiFintype in
theorem count_fixed (p : Strategy (V2.Sound.IOP.Game D m))
    (P : V2.Sound.IOP.Coins D m → Prop)
    (bad : ∀ r, P r → ∃ i ∈ tests, tapeTo D m r ∈ rowEvent (Game v2 (geo D) m) (stratTo D m p) i)
    (p₀ : Prox K v2.N₀ v2.dO v2.T₀ 1 v2.K₀)
    (p₁ : Prox K v2.N₁ v2.d₁ v2.T₁ 3 v2.K₁)
    (p₂ : Prox K v2.N₂ v2.d₂ v2.T₂ 3 v2.K₂)
    (hf : Nat.card E = (2^31-1)^5) (hg : Nat.card K = (2^31-1)^10)
    (hm : m.card = 2^31-1) : prob (event P) ≤ R := by
  let s := Game v2 (geo D) m
  let t := stratTo D m p
  have cap : prob (groups (rowEvent s t)) ≤ ErrorBound v2 :=
    one_submission _ v2.rowCost (fun i => integrate s v2.rowCost t i
      (local_bound v2 m D.e (geo D).nodes v2_wf p₀ p₁ p₂ (Fintype.card_fin _)
        (field_atom hf) (extension_atom hg hf) (outside_atom m hm hf) D.e.injective i))
  have eq : prob (event fun z : V2.Sound.IOP.Coins D m × QueryPerm => P z.1) = prob (event P) := by
    exact prod_ignore P QueryPerm
  rw [← eq, ← v2_errorBound]
  refine le_trans ?_ cap
  rw [← show event (fun r => r ∈ groups (rowEvent s t)) = groups (rowEvent s t) by ext; simp]
  apply prob_le_of_equiv (tapeEquiv D m)
  rintro ⟨r,σ⟩ hr
  unfold groups
  rw [mem_biUnion]
  obtain ⟨i,hi,h⟩ := bad r hr
  exact ⟨i,hi,row_extend D m r p i σ h⟩

end Trans

attribute [-instance] Fintype.decidablePiFintype in
/-- Composed model theorem: V2's `guarantee`, with its exact statement,
obtained from the parametric inclusion and row bounds at `v2`. -/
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
  refine ⟨count_fixed D m p _ ?_ (prox_of_row bch25_theorem_4_6 hg Row.circle)
    (prox_of_row bch25_theorem_4_6 hg Row.first) (prox_of_row bch25_theorem_4_6 hg Row.second)
    hf hg hm, v2_errorBound ▸ v2_errorBound_lt⟩
  intro r hr
  have h := identities_to D m A _ r p (laws r)
  have bad := unexplained_to D m A _ r scan perm air hr
  exact unexplained_row (rowLayout_to D A rows) bad v2_wf (codes_to D C) h

example : type_of% @V2.Sound.IOP.guarantee = type_of% @guarantee_v2 := rfl

attribute [-instance] Fintype.decidablePiFintype in
/-- Composed model theorem: V2's `false_bound`, with its exact statement,
obtained from the parametric false-acceptance inclusion and row bounds at `v2`. -/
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
  refine ⟨count_fixed D m p _ ?_ (prox_of_row bch25_theorem_4_6 hg Row.circle)
    (prox_of_row bch25_theorem_4_6 hg Row.first) (prox_of_row bch25_theorem_4_6 hg Row.second)
    hf hg hm, v2_errorBound ▸ v2_errorBound_lt⟩
  intro r hr
  have h := identities_to D m A _ r p (laws r)
  have bad := falseAcceptance_to D m A _ r hr
  exact false_row bad v2_wf (codes_to D C) h

example : type_of% @V2.Sound.IOP.false_bound = type_of% @false_bound_v2 := rfl

#print axioms row_extend
#print axioms count_fixed
#print axioms prob_le_of_equiv
#print axioms solution_from
#print axioms extract_to
#print axioms unexplained_to
#print axioms guarantee_v2
#print axioms false_bound_v2

end StarkGen.IOP.AtV2
