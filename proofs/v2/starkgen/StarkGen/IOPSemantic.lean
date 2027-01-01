import StarkGen.IOPBinding

/-!
# Layer 6b, part 6: the row constraints and the copy test, for any configuration

The counterparts of `Sound/Semantic.lean` and `Sound/Copy.lean`.

Semantic: `lanes` row constraints combined by θ (V2: 33), `n` equality
rounds (V2: 10), `helpers` sum terms combined by μ (V2: 4), and `n` masked
rounds of degree `dR` (V2: 27). The masked-round step uses `masked_eq`,
proved from `chain_eq` and the negation of the masked-round loss `wrong` of
`Transcript.lean`; V2's `masked_total` used `falseSum`. The contraction
lemma is the parametric `StarkGen.uncontract` of layer 1.

Copy: `links` copy links (V2: `Link = Fin 133`). V2 fixes the two LogUp lanes
(31, 32) and the helper sums `(0, 1)`, `(2, 3)` in `CopyTests.equations`;
here they are named by a parameter `slots : LogUpSlots cfg`. The
characteristic condition is `n ≤ links` (V2: `n ≤ 133`).

Statement class: model theorems (deterministic, about one tape).
-/

open Polynomial Finset
open scoped Classical
open V2.Sound
open V2.Sound.IOP (dot boundary fold dual channels Basis Block Lane foldIn Recorded keep unpack
  collect linear_pair ChecksRow allZero)

set_option linter.unusedSectionVars false
noncomputable section
namespace StarkGen.IOP

variable {B E K I J : Type} [Field B] [Field E] [Field K]
variable (cfg : Config)

abbrev Bits := Fin cfg.n → Bool

/-- Outside the masked-round loss `wrong`, a sent chain and a true chain
with the same terminal value start from the same claim. -/
theorem masked_eq {n L d : ℕ} {s : Rounds E n L d} {r : Fin n → E} {j : Fin L} {x y z : E}
    (safe : ¬ wrong s r)
    (sent : ChainN (fun i => (s.sent i (prefixAt i r)).val) r x z)
    (truth : ChainN (fun i => (s.truth i j (prefixAt i r)).val) r y z) : y = x :=
  (chain_eq sent truth (fun ⟨i, ne, eq⟩ => safe ⟨i, j, ne, eq⟩)).symm

variable {I₂ : Type} [Fintype I₂] (D : Geometry cfg I₂ B E K) (A : Air cfg I₂ E K)
  (m : Finset E) [Nonempty (Outside m)] [Nonempty (Sample cfg I₂)]
  [Fintype E] [Fintype K] (T : Messages cfg I₂ B E K) (w : Coins cfg D m)
variable (p : Strategy (Game cfg D m))

def rowPoly (v : Tuple cfg E) (i : Row cfg) := ofFn cfg.lanes (A.rows (w .copy) (data cfg D v) i)
def table (bits : Bits cfg ≃ Row cfg) (v : Tuple cfg E) (x : Bits cfg) :=
  (rowPoly cfg D A m w v (bits x)).eval (show E from w .theta)
def interp (bits : Bits cfg ≃ Row cfg) (v : Tuple cfg E) :=
  contract (w .equality) (table cfg D A m w bits v) cfg.n (fun _ => false)
def helperPoly (bits : Bits cfg ≃ Row cfg) (v : Tuple cfg E) :=
  ofFn (cfg.helpers + 1) (Fin.cons (interp cfg D A m w bits v) (A.sums (data cfg D v)))
def totalError (bits : Bits cfg ≃ Row cfg) (v : Tuple cfg E) :=
  C (A.maskTotal (data cfg D v) - T.total) +
    C ((helperPoly cfg D A m w bits v).eval (show E from w .mu)) * X
def trueTotal (bits : Bits cfg ≃ Row cfg) (v : Tuple cfg E) :=
  A.maskTotal (data cfg D v) +
    (helperPoly cfg D A m w bits v).eval (show E from w .mu) * (show E from w .eta)

def trueAnswers (v : Tuple cfg E) (i : Fin cfg.claims) (j : Col cfg) : E :=
  Function.invFun D.e (dot (fun r => D.e (data cfg D v j r)) (forms cfg D A m w i))

/-- These identities specify the semantic partial sums, independently of
the values sent by the prover. -/
structure SemanticTests (bits : Bits cfg ≃ Row cfg) (v : Tuple cfg E) : Prop where
  row : ChecksRow (msg cfg D m w p .theta : Polys E cfg.L (cfg.lanes - 1)) (rowPoly cfg D A m w v)
  eq : ∀ i, ChecksRow ((msg cfg D m w p .equality : Sequence E E cfg.n cfg.L 1) i
    (prefixAt i (w .equality : Fin cfg.n → E)))
    (erasePoly (w .equality) (table cfg D A m w bits v) i)
  sums : Recorded (msg cfg D m w p .mu : Polys E cfg.L cfg.helpers) (helperPoly cfg D A m w bits v)
  total : Recorded (msg cfg D m w p .eta : Polys E cfg.L 1) (totalError cfg D A m T w bits v)
  sent : ∀ i, (msg cfg D m w p .masked : Rounds E cfg.n cfg.L cfg.dR).sent i
    (prefixAt i (w .masked : Fin cfg.n → E)) = T.semantic i
  partialSums : ∃ j, ChainN (fun i => ((msg cfg D m w p .masked : Rounds E cfg.n cfg.L cfg.dR).truth
    i j (prefixAt i (w .masked : Fin cfg.n → E))).val) (w .masked) (trueTotal cfg D A m w bits v)
      (terminal cfg D A m w (trueAnswers cfg D A m w v))

def ValidRows (v : Tuple cfg E) :=
  (∀ i, rowPoly cfg D A m w v i = 0) ∧ ∀ j, A.sums (data cfg D v) j = 0

theorem actual_answers {v} (correct : ∀ i j, discrepancy cfg D A m T w v i j = 0) :
    trueAnswers cfg D A m w v = T.answers := by
  ext i j
  unfold trueAnswers
  rw [← sub_eq_zero.mp (correct i j), Function.leftInverse_invFun D.e.injective]

theorem constraints (safe : Safe cfg D m w p) (acc : Accept cfg D A m T w)
    {bits v} (tests : SemanticTests cfg D A m T w p bits v)
    (correct : ∀ i j, discrepancy cfg D A m T w v i j = 0) : ValidRows cfg D A m w v := by
  obtain ⟨j, hj⟩ := tests.partialSums
  rw [actual_answers cfg D A m T w correct] at hj
  have h := masked_eq (safe .masked) (by
    simp only [tests.sent]
    exact acc.semantic) hj
  have hz := keep (safe .eta) tests.total (by
    let η : E := w .eta
    change (totalError cfg D A m T w bits v).eval η = 0
    simp only [totalError, eval_add, eval_C, eval_mul, eval_X]
    unfold trueTotal at h
    rw [sub_add_eq_add_sub, h, sub_self])
  have he := unpack (keep (safe .mu) tests.sums (linear_pair _ _ hz).2)
  have zero := uncontract (safe .equality) tests.eq
    (by simpa only [Fin.cons_zero, interp] using he 0)
  refine ⟨allZero (safe .theta) tests.row ?_, fun i => ?_⟩
  · intro i
    obtain ⟨x, rfl⟩ := bits.surjective i
    exact zero x
  · simpa only [Fin.cons_succ] using he i.succ

/-! ## The copy test -/

/-- Producer and consumer fingerprints of the `links` copy links. -/
structure Links (E : Type) [Field E] where
  enabled : Finset (Fin cfg.links)
  src : Fin cfg.links → E[X]
  dst : Fin cfg.links → E[X]
  shared : ∀ i ∈ enabled, (src i).coeff 0 = (dst i).coeff 0
  tags : ∀ i ∈ enabled, ∀ j ∈ enabled, i ≠ j → (src i).coeff 0 ≠ (dst j).coeff 0

namespace Links
variable {cfg} (L : Links cfg E)

def broken (i : Fin cfg.links) := i ∈ L.enabled ∧ L.src i ≠ L.dst i
def compare (i : Fin cfg.links) := ∏ j ∈ L.enabled, (L.src i - L.dst j)
def factor (a : E) (i : Fin cfg.links) :=
  (X - C ((L.src i).eval a)) * (X - C ((L.dst i).eval a))
def denominator (a : E) := ∏ j ∈ L.enabled, L.factor a j
def guard (a : E) := X * ∏ j, L.factor a j
def values (a : E) (v : Fin cfg.links → E[X]) := L.enabled.image (fun j => (v j).eval a)
def roots (s : Finset E) := ∏ x ∈ s, (X - C x)
def mult (a : E) (v : Fin cfg.links → E[X]) (x : E) :=
  (L.enabled.filter fun j => (v j).eval a = x).card
def residues (a : E) (v : Fin cfg.links → E[X]) :=
  ∑ x ∈ L.values a v, C (L.mult a v x : E) * roots ((L.values a v).erase x)
def numerator (a : E) := L.residues a L.src * roots (L.values a L.dst) -
  L.residues a L.dst * roots (L.values a L.src)
def reduced (a : E) := roots (L.values a L.src) * roots (L.values a L.dst)

theorem compare_ne {i} (h : L.broken i) : L.compare i ≠ 0 := by
  refine prod_ne_zero_iff.mpr ?_
  intro j hj
  apply sub_ne_zero.mpr
  by_cases he : i = j
  · exact he ▸ h.2
  exact fun eq => L.tags i h.1 j hj he (congrArg (fun f : E[X] => f.coeff 0) eq)

theorem root_test (x : E) (s : Finset E) : (roots s).eval x = 0 ↔ x ∈ s := by
  simp [roots, eval_prod, prod_eq_zero_iff, sub_eq_zero]

/-- Collect equal poles before clearing denominators. The multiplicity of
a producer is between one and `links`, even if producers coincide. -/
theorem pole (char : ∀ n : ℕ, 0 < n → n ≤ cfg.links → (n : E) ≠ 0)
    {i a} (h : L.broken i) (ha : (L.compare i).eval a ≠ 0) : L.numerator a ≠ 0 := by
  let x := (L.src i).eval a
  have hx : x ∈ L.values a L.src := mem_image_of_mem _ h.1
  have hy : x ∉ L.values a L.dst := by
    intro hy
    obtain ⟨j, hj, he⟩ := mem_image.mp hy
    apply ha
    rw [compare, eval_prod]
    exact prod_eq_zero hj (by rw [eval_sub]; exact sub_eq_zero.mpr he.symm)
  suffices (L.numerator a).eval x ≠ 0 from fun z => this (by rw [z, eval_zero])
  rw [numerator, eval_sub, eval_mul, eval_mul, (root_test _ _).mpr hx, mul_zero, sub_zero]
  apply mul_ne_zero _ (mt (root_test _ _).mp hy)
  rw [residues, eval_finsetSum, sum_eq_single_of_mem x hx]
  · rw [eval_mul, eval_C]
    apply mul_ne_zero _ (mt (root_test _ _).mp (notMem_erase _ _))
    apply char
    · exact card_pos.mpr ⟨i, mem_filter.mpr ⟨h.1, rfl⟩⟩
    · exact (card_le_univ _).trans_eq (Fintype.card_fin _)
  · intro y _ ne
    rw [eval_mul, (root_test _ _).mpr (mem_erase.mpr ⟨ne.symm, hx⟩), mul_zero]

theorem guard_ne (a : E) : L.guard a ≠ 0 := by
  apply mul_ne_zero X_ne_zero
  exact prod_ne_zero_iff.mpr fun j _ => mul_ne_zero (X_sub_C_ne_zero _) (X_sub_C_ne_zero _)

def Trial (i : Fin cfg.links) (t : CopyTrial E (cfg.links * cfg.dLink) (4 * cfg.links)) :=
  Recorded t.1 (L.compare i) ∧
  ∀ a, Recorded (t.2 a) (L.guard a * L.numerator a)

theorem hidden (char : ∀ n : ℕ, 0 < n → n ≤ cfg.links → (n : E) ≠ 0)
    {i t} (h : L.broken i) (r : L.Trial i t) (z : E × E)
    (vanish : (L.guard z.1).eval z.2 ≠ 0 → (L.numerator z.1).eval z.2 = 0) :
    conceal t z := by
  by_contra! bad
  have no := not_or.mp bad
  have ha := fun hz => L.compare_ne h (keep no.1 r.1 hz)
  apply mul_ne_zero (L.guard_ne z.1) (L.pole char h ha)
  apply keep no.2 (r.2 z.1)
  rw [eval_mul]
  by_cases hz : (L.guard z.1).eval z.2 = 0
  · rw [hz, zero_mul]
  rw [vanish hz, mul_zero]

end Links

/-- The two LogUp lanes and the two pairs of helper sums whose differences
they clear (V2: lanes 31 and 32, sums `(0, 1)` and `(2, 3)`). -/
structure LogUpSlots where
  lane₁ : Fin cfg.lanes
  lane₂ : Fin cfg.lanes
  a₁ : Fin cfg.helpers
  b₁ : Fin cfg.helpers
  a₂ : Fin cfg.helpers
  b₂ : Fin cfg.helpers

def projectedList (v : Fin cfg.base → E[X]) :=
  (∀ j, (v j).natDegree ≤ cfg.dO) ∧ ∃ S : Finset (Circle I₂), cfg.T₀ ≤ S.card ∧
    ∀ i ∈ S, ∀ j, (v j).eval (D.b (D.t i)) = D.b (T.base i j)

omit [Fintype E] [Fintype K] in
theorem project (wf : cfg.WF) {v} (h : listed cfg D T v) : projectedList cfg D T (baseOf cfg v) := by
  obtain ⟨S, sz, ag⟩ := h.2
  refine ⟨fun j => ?_, S, sz, fun i hi j => ?_⟩
  · rw [baseOf_eq cfg v j (lt_trans j.isLt wf.base_lt)]
    exact h.1 _
  · rw [baseOf_eq cfg v j (lt_trans j.isLt wf.base_lt)]
    exact (ag i hi _).trans (word_base cfg D T i j _)

/-- The two helper lanes encode the cleared signed reciprocal sums.
The active sum is the total minus the inactive sum. -/
def LogUp (L : Links cfg E) (z : E × E) (lane : Fin cfg.lanes) (a b : Fin cfg.helpers)
    (v : Tuple cfg E) :=
  (∀ i, A.rows (w .copy) (data cfg D v) i lane = 0) → (L.guard z.1).eval z.2 ≠ 0 →
  (L.numerator z.1).eval z.2 =
    (L.reduced z.1).eval z.2 * (A.sums (data cfg D v) a - A.sums (data cfg D v) b)

structure CopyTests (layout : BaseTrace cfg E → Links cfg E) (slots : LogUpSlots cfg) : Prop where
  char : ∀ n : ℕ, 0 < n → n ≤ cfg.links → (n : E) ≠ 0
  links : ∀ t i, A.link t i = if i ∈ (layout t).enabled then
    (layout t).src i - (layout t).dst i else 0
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

theorem copy_links (wf : cfg.WF) {layout slots} (tests : CopyTests cfg D A m T w p layout slots)
    (safe : Safe cfg D m w p) {v} (hv : listed cfg D T v) (code : InCode cfg D v)
    (valid : ValidRows cfg D A m w v) : ∀ i, A.link (trace cfg D v) i = 0 := by
  intro i
  rw [tests.links]
  split
  · rename_i en
    apply sub_eq_zero.mpr
    by_contra ne
    let L := layout (trace cfg D v)
    obtain ⟨k, hk, j, r, s⟩ := tests.tests _ (project cfg D T wf hv) ⟨i, en, ne⟩
    obtain ⟨l₁, l₂⟩ := tests.equations _ hv code
    have h (i j) := unpack (valid.1 i) j
    apply safe .copy
    refine ⟨j, L.hidden tests.char hk r _ ?_, L.hidden tests.char hk s _ ?_⟩
    · intro hg
      rw [l₁ (fun i => h i _) hg, valid.2, valid.2, sub_self, mul_zero]
    · intro hg
      rw [l₂ (fun i => h i _) hg, valid.2, valid.2, sub_self, mul_zero]
  · rfl

#print axioms masked_eq
#print axioms constraints
#print axioms Links.pole
#print axioms copy_links

end StarkGen.IOP
