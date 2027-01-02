import StarkGen.Transcript
import Mathlib.Algebra.Polynomial.OfFn

/-!
# Layer 6b, part 1: the parametric AIR interface and the verifier's decision

The counterpart of `Sound/Decision.lean` for an arbitrary configuration. The
trace has `2^n` rows arranged as `(Tail × Fin 4) × Fin 4` with
`Tail = Fin (2^(n-4))`, matching the two four-to-one folds; it has `cols`
columns of which the first `base` are base-field columns, the next
`cols - base - 1` helper columns and the last one the mask column. `Air cfg`
is what a registered constraint program contributes to the model; the
correspondence with the AIR description format is in `AIR-LEAN-INTERFACE.md`.

`ChainN` states a chain of `n` round polynomials for any `n` (V2's `Chain`
is indexed by `Fin (n+1)`). Its agreement lemma `chain_eq` needs only that
no round is `wrong`, which is the masked-round loss of `Transcript.lean`;
V2's `falseSum` is not used.
-/

open Polynomial Finset
open scoped Classical
open V2.Sound
/- The size-free helpers of `Sound/Decision.lean` and `Sound/Reconstruction.lean`
(inner product, boundary sum, four-to-one fold and its dual, fibre channels,
the fibre-transform structure `Basis`, and the fold degree map `foldIn`) are
used unchanged, so the V2 lemmas about them apply to the parametric model. -/
open V2.Sound.IOP (dot boundary fold dual channels Basis Block Lane foldIn)

noncomputable section
namespace StarkGen.IOP

variable (cfg : Config)

abbrev Tail := Fin (2 ^ (cfg.n - 4))
abbrev Mid := Tail cfg × Fin 4
abbrev Row := Mid cfg × Fin 4
abbrev Col := Fin cfg.cols
abbrev Trace (E : Type) := Col cfg → Row cfg → E
abbrev Tuple (E : Type) [Field E] := Col cfg → E[X]
abbrev Answers (E : Type) := Fin cfg.claims → Col cfg → E
abbrev BaseTrace (E : Type) := Fin cfg.base → Row cfg → E
abbrev Short (K : Type) [Field K] (d : ℕ) := {f : K[X] // f.natDegree ≤ d}
abbrev Circle (I₂ : Type) := (I₂ × Fin 4) × Fin 4
abbrev Line₁ (I₂ : Type) := I₂ × Fin 4
/-- The copy coins: two LogUp challenge pairs `(λ, χ)`. -/
abbrev Challenges (E : Type) := (E × E) × E × E

variable {E K I : Type} [Field E] [Field K]

/-- A chain of `n` round polynomials from `start` to `finish`; for `n = 0`
the two values coincide. Each sent polynomial includes the reconstructed
coefficient. -/
structure ChainN {n : ℕ} (s : Fin n → K[X]) (r : Fin n → K) (start finish : K) : Prop where
  empty : n = 0 → start = finish
  first : ∀ h : 0 < n, boundary (s ⟨0, h⟩) = start
  step : ∀ i (h : i + 1 < n), boundary (s ⟨i + 1, h⟩) = (s ⟨i, by omega⟩).eval (r ⟨i, by omega⟩)
  last : ∀ h : 0 < n, (s ⟨n - 1, by omega⟩).eval (r ⟨n - 1, by omega⟩) = finish

/-- Two chains with the same points and end value have the same start value
unless some round has different boundary sums and agrees at its point. -/
theorem chain_eq {n : ℕ} {s t : Fin n → K[X]} {r : Fin n → K} {a b z : K}
    (hs : ChainN s r a z) (ht : ChainN t r b z)
    (safe : ¬ ∃ i, boundary (s i) ≠ boundary (t i) ∧ (s i).eval (r i) = (t i).eval (r i)) :
    a = b := by
  rcases Nat.eq_zero_or_pos n with h0 | hpos
  · exact (hs.empty h0).trans (ht.empty h0).symm
  push_neg at safe
  -- from the last round backwards, boundary sums agree
  have back : ∀ k (hk : k < n), boundary (s ⟨n - 1 - k, by omega⟩) = boundary (t ⟨n - 1 - k, by omega⟩) := by
    intro k
    induction k with
    | zero =>
      intro hk
      apply Classical.byContradiction
      intro ne
      exact safe _ ne |> fun h => h (by simpa using (hs.last hpos).trans (ht.last hpos).symm)
    | succ k ih =>
      intro hk
      have prev := ih (by omega)
      have e1 := hs.step (n - 1 - (k + 1)) (by omega)
      have e2 := ht.step (n - 1 - (k + 1)) (by omega)
      have idx : n - 1 - (k + 1) + 1 = n - 1 - k := by omega
      simp only [idx] at e1 e2
      apply Classical.byContradiction
      intro ne
      exact safe _ ne (e1.symm.trans (prev.trans e2))
  have h := back (n - 1) (by omega)
  simp only [show n - 1 - (n - 1) = 0 by omega] at h
  exact (hs.first hpos).symm.trans (h.trans (ht.first hpos))

/-- The evaluation geometry: the base-field embedding, the circle points,
the three codes and their fibre transforms, and the reading of a column
polynomial as trace values. -/
structure Geometry (I₂ B E K : Type) [Field B] [Field E] [Field K] where
  b : B →+* E
  e : E →+* K
  t : Circle I₂ → B
  nodes : Nodes K I₂
  circle : Basis (Row cfg) K
  line : Basis (Mid cfg) K
  last : Basis (Tail cfg) K
  inv₀ : Line₁ I₂ → (Fin 4 → K) ≃ (Fin 4 → K)
  inv₁ : I₂ → (Fin 4 → K) ≃ (Fin 4 → K)
  read : E[X] → Row cfg → E
  baseRead : B[X] → Row cfg → B
  parity : K[X] →ₗ[K] K

/-- What a registered constraint program contributes, for one public input.
`terminal` is the evaluator's value at the random point (the `n` masked
round challenges) from the copy coins, θ, the equality point, μ, η and the
claims at the `openings` opening points. `rows` are the `lanes` row
constraints combined by θ, `sums` the `helpers` sum terms, `link` the
`links` copy differences of the base trace (polynomials in λ). `weight`,
`inactive`, `finalEval` and `queryWeight` are the opening weights of the
claim slots (the `openings` opening points and the `k` out-of-domain
points) and of the final check. -/
structure Air (I₂ E K : Type) [Field E] [Field K] where
  terminal : Challenges E → E → (Fin cfg.n → E) → E → E → (Fin cfg.n → E) →
    (Fin cfg.openings → Col cfg → E) → E
  weight : (Fin cfg.n → E) → (Fin cfg.k → E) → Fin cfg.claims → Row cfg → K
  inactive : Row cfg → K
  finalEval : (Tail cfg → K) → (Fin cfg.f → K) → K
  queryWeight : I₂ → Tail cfg → K
  rows : Challenges E → Trace cfg E → Row cfg → Fin cfg.lanes → E
  sums : Trace cfg E → Fin cfg.helpers → E
  maskTotal : Trace cfg E → E
  link : BaseTrace cfg E → Fin cfg.links → E[X]

/-- Full IOP messages in absorption order. -/
structure Messages (I₂ B E K : Type) [Field E] [Field K] where
  base : Circle I₂ → Fin cfg.base → B
  mask : Circle I₂ → E
  helpers : Circle I₂ → Fin (cfg.cols - cfg.base - 1) → E
  total : E
  semantic : Fin cfg.n → Short E cfg.dR
  answers : Answers cfg E
  inactive : K
  first : Short K cfg.dF
  V : Line₁ I₂ → K
  second : Short K cfg.dF
  final : Tail cfg → K
  certificate : Fin cfg.f → Short K 2

/-! ## The affine batch of the columns -/

/-- The batching coefficient of column `j`: one for column `0`, the `(j-1)`-th
drawn coefficient otherwise (V2's `batch`, `Sound/Decision.lean`, written as
one sum over the columns). -/
def cw (g : Coeff K (cfg.cols - 1)) (j : Col cfg) : K :=
  if h : j.val = 0 then 1 else g ⟨j.val - 1, by omega⟩

def batch {V : Type} [AddCommMonoid V] [Module K V] (g : Coeff K (cfg.cols - 1))
    (v : Col cfg → V) : V :=
  ∑ j, cw cfg g j • v j

/-- Column `j + 1`. -/
def succ' (j : Fin (cfg.cols - 1)) : Col cfg := ⟨j.val + 1, by omega⟩

theorem sum_split {M : Type} [AddCommMonoid M] {c : ℕ} (h : 0 < c) (f : Fin c → M) :
    ∑ j, f j = f ⟨0, h⟩ + ∑ j : Fin (c - 1), f ⟨j.val + 1, by omega⟩ := by
  obtain ⟨c, rfl⟩ : ∃ c', c = c' + 1 := ⟨c - 1, by omega⟩
  rw [Fin.sum_univ_succ]
  rfl

theorem batch_split {V : Type} [AddCommMonoid V] [Module K V] (h : 0 < cfg.cols)
    (g : Coeff K (cfg.cols - 1)) (v : Col cfg → V) :
    batch cfg g v = v ⟨0, h⟩ + ∑ j, g j • v (succ' cfg j) := by
  unfold batch
  rw [sum_split h (fun j => cw cfg g j • v j)]
  congr 1
  simp [cw]

/-- The first `base` entries of a column-indexed family (zero past the last
column, which does not occur under `Config.WF.shape`). -/
def baseOf {X : Type} [Zero X] (t : Col cfg → X) (j : Fin cfg.base) : X :=
  if h : j.val < cfg.cols then t ⟨j.val, h⟩ else 0

theorem baseOf_eq {X : Type} [Zero X] (t : Col cfg → X) (j : Fin cfg.base)
    (h : j.val < cfg.cols) : baseOf cfg t j = t ⟨j.val, h⟩ := by
  unfold baseOf; simp [h]

section Decision
variable {B I₂ : Type} [Field B] [Fintype E] [Fintype K] [Fintype I₂]
variable (D : Geometry cfg I₂ B E K) (A : Air cfg I₂ E K) (m : Finset E) [Nonempty (Outside m)]
  [Nonempty (Sample cfg I₂)]

abbrev Game := stage cfg m D.e D.nodes
abbrev Coins := Tape (Game cfg D m)

variable (T : Messages cfg I₂ B E K) (w : Coins cfg D m)

/-- Column `j` of the received word: base, then helper, then mask columns. -/
def word (i : Circle I₂) (j : Col cfg) : E :=
  if h : j.val < cfg.base then D.b (T.base i ⟨j.val, h⟩)
  else if k : j.val < cfg.cols - 1 then T.helpers i ⟨j.val - cfg.base, by omega⟩ else T.mask i

/-- The `k` out-of-domain points. -/
def points (i : Fin cfg.k) : E := ((w .ood : Fin cfg.k → Outside m) i).val

/-- The fold challenges and the affine batching coefficients. -/
def α : K := w .fold₀
def β : K := w .fold₁
def γ : Coeff K (cfg.cols - 1) := w .affineBatch

/-- The affine batch of the received word. -/
def Bword (i : Circle I₂) : K :=
  batch cfg (γ cfg D m w) (fun j => D.e (word cfg D T i j))

def U := channels D.inv₀ (Bword cfg D m T w)
def Vchan := channels D.inv₁ T.V

def left (i : Line₁ I₂) := mix (U cfg D m T w) (show K from w .fold₀) i - T.V i
def rightValue (i : Line₁ I₂) := mix (Vchan cfg D T) (show K from w .fold₁) i.1
def right (i : Line₁ I₂) :=
  rightValue cfg D m T w i - (D.last.poly T.final).eval (D.nodes.z i.1)
def support := univ.filter fun i => left cfg D m T w i = 0 ∧ right cfg D m T w i = 0

/-- A fixed enumeration of the sampled set. -/
def enumSet {J : Type} [Fintype J] (q : ↥((univ : Finset J).powersetCard cfg.q)) :
    Fin cfg.q ≃ ↥q.val :=
  (Fintype.equivFinOfCardEq ((Fintype.card_coe q.val).trans
    (mem_powersetCard.mp q.property).2)).symm

def order (q : OrderedSample cfg I₂) : Fin cfg.q ≃ ↥q.1.val :=
  q.2.trans (enumSet cfg (J := Line₁ I₂) q.1)

def index (i : Fin cfg.q) := (order cfg (w .queries : OrderedSample cfg I₂) i).val
def residual (v : Line₁ I₂ → K) := ofFn cfg.q (fun i => v (index cfg D m w i))
def rho := D.e (w .residual)
def query (i : Tail cfg) :=
  (residual cfg D m w (fun u => A.queryWeight u.1 i)).eval (rho cfg D m w)

/-- One claim vector per slot and the inactive claim. -/
def combined (v : Fin cfg.claims → K) (c : K) := ofFn (cfg.claims + 1) (Fin.cons c v)
def weights (i : Row cfg) :=
  (combined cfg (fun j => A.weight (w .masked) (points cfg D m w) j i) (A.inactive i)).eval
    (D.e (w .kappa))
def claimPoly :=
  combined cfg (fun j => batch cfg (γ cfg D m w) (fun c => D.e (T.answers j c))) T.inactive
def claim := (claimPoly cfg D m T w).eval (D.e (w .kappa))
def firstOut := T.first.val.eval (show K from w .fold₀)
def secondOut := T.second.val.eval (show K from w .fold₁)
def folded := dual (show K from w .fold₁) (dual (show K from w .fold₀) (weights cfg D A m w))
def queryClaim := (residual cfg D m w (rightValue cfg D m T w)).eval (rho cfg D m w)
def lastWeight := folded cfg D A m w + D.e (w .finalBatch) • query cfg D A m w
def lastClaim := secondOut cfg D m T w + D.e (w .finalBatch) * queryClaim cfg D m T w
def lastPoint (i : Fin cfg.f) := D.e ((w .finalRounds : Fin cfg.f → E) i)

theorem openings_le : cfg.openings ≤ cfg.claims := Nat.le_add_right _ _

/-- The answer slot of the `i`-th out-of-domain point. -/
def slot (i : Fin cfg.k) : Fin cfg.claims := ⟨cfg.openings + i.val, by
  have := i.isLt; unfold Config.claims; omega⟩

/-- The evaluator reads the claims at the `openings` opening points, the first
`openings` answer slots. -/
def terminal (v : Answers cfg E) :=
  A.terminal (w .copy) (w .theta) (w .equality) (w .mu) (w .eta) (w .masked)
    (fun i => v (Fin.castLE (openings_le cfg) i))

/-- The verifier only reads the sampled fibres. The second residual enters
the last sumcheck through its weighted query claim. -/
structure Accept : Prop where
  semantic : ChainN (fun i => (T.semantic i).val) (w .masked) T.total
    (terminal cfg D A m w T.answers)
  distinct : ∀ i j : Fin cfg.k, i ≠ j → points cfg D m w i ≠ points cfg D m w j
  first : foldIn T.first.val = claim cfg D m T w
  second : foldIn T.second.val = firstOut cfg D m T w
  check : (residual cfg D m w (left cfg D m T w)).eval (rho cfg D m w) = 0
  final : ChainN (fun i => (T.certificate i).val) (lastPoint cfg D m w) (lastClaim cfg D m T w)
    (A.finalEval T.final (lastPoint cfg D m w) *
      A.finalEval (lastWeight cfg D A m w) (lastPoint cfg D m w))

/-- Prover access to the tape ends just before each indicated draw. -/
structure Prover where
  base : Circle I₂ → Fin cfg.base → B
  mask : Circle I₂ → E
  helpers : History (Game cfg D m) .theta → Circle I₂ → Fin (cfg.cols - cfg.base - 1) → E
  total : History (Game cfg D m) .eta → E
  semantic : History (Game cfg D m) .masked → Fin cfg.n → (Fin cfg.n → E) → Short E cfg.dR
  claims : History (Game cfg D m) .ood → Fin cfg.openings → Col cfg → E
  endpoints : History (Game cfg D m) .affineBatch → Fin cfg.k → Col cfg → E
  inactive : History (Game cfg D m) .kappa → K
  first : History (Game cfg D m) .fold₀ → Short K cfg.dF
  V : History (Game cfg D m) .fold₁ → Line₁ I₂ → K
  second : History (Game cfg D m) .fold₁ → Short K cfg.dF
  final : History (Game cfg D m) .queries → Tail cfg → K
  certificate : History (Game cfg D m) .finalRounds → Fin cfg.f → (Fin cfg.f → E) → Short K 2

def run (P : Prover cfg D m) (r : Coins cfg D m) : Messages cfg I₂ B E K where
  base := P.base
  mask := P.mask
  helpers := P.helpers (before _ .theta r)
  total := P.total (before _ .eta r)
  semantic i := P.semantic (before _ .masked r) i (prefixAt i (r .masked))
  answers j := if h : j.val < cfg.openings then P.claims (before _ .ood r) ⟨j.val, h⟩
    else P.endpoints (before _ .affineBatch r) ⟨j.val - cfg.openings, by
      have := j.isLt; unfold Config.claims at this; omega⟩
  inactive := P.inactive (before _ .kappa r)
  first := P.first (before _ .fold₀ r)
  V := P.V (before _ .fold₁ r)
  second := P.second (before _ .fold₁ r)
  final := P.final (before _ .queries r)
  certificate i := P.certificate (before _ .finalRounds r) i (prefixAt i (r .finalRounds))

theorem reads_sample (i : Line₁ I₂) :
    i ∈ (w .queries : OrderedSample cfg I₂).1.val ↔ ∃ j, index cfg D m w j = i := by
  constructor
  · intro h
    obtain ⟨j, hj⟩ := (order cfg (w .queries : OrderedSample cfg I₂)).surjective ⟨i, h⟩
    exact ⟨j, congrArg Subtype.val hj⟩
  · rintro ⟨j, rfl⟩
    exact (order cfg (w .queries : OrderedSample cfg I₂) j).property

end Decision

#print axioms chain_eq
#print axioms batch_split
#print axioms reads_sample

end StarkGen.IOP
