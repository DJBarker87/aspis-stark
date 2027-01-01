import StarkGen.IOPClosed
import P7.Quadratic

/-!
# The accounting strategy for any configuration: definitions and size-free lemmas

V2 builds the accounting strategy at its own sizes in `lean436/P7/Tables.lean`
(`fixedStrategy`), `lean436/P8/Adaptive.lean` (`adaptiveStrategy`),
`lean436/P8/Strategy.lean` (`truthAt`) and `lean436/Sound/Prefixes.lean`
(`register`). This file defines the same strategy for any configuration,
directly in adaptive form: the message of stage `i` is computed from the
history before `i` by running the prover on that history (`fill`), listing
the candidates of the received word, and recording for each candidate the
polynomial that the corresponding test of `Identities` needs.

The definitions carry no proofs. Each witness is chosen with `Exists.choose`
on an existence statement (`cands`, `pcands`, `oodList`, `semF`, `truthPoly`)
and each degree bound by `short`, which returns its argument when the bound
holds and zero otherwise; `StarkGen/StrategyProof.lean` shows that the required
choices and bounds for listed candidates hold under `Config.WF`, `Codes`, the domain and field
sizes and the AIR laws.

`AirLaws` collects the statements about the AIR `A` that the strategy needs
and that no choice of strategy can supply: the query and out-of-domain
weights and the final evaluator (set from the geometry), the semantic
function of the masked sumcheck, the copy layout, the degree of its
fingerprints and the LogUp identity.

Size-free lemmas ported from V2 with the sizes as parameters: `cover`
(`P6/CopyList.lean`), `matches_iff` (`Sound/Prefixes.lean`), `erasePrefix`
(`P7/Tables.lean`), the partial sums `sumBoundary`, `sliceSum`, `partialChain`
(`P8/Partial.lean`, there for ten variables), `testDirection`, `along`
(`P7/Direction.lean`, `Sound/Prefixes.lean`, there for 29 coefficients), the
copy-trial degrees (`P6/CopyDegree.lean`, there `3192` and `532`), and
`clearedEndpoint` (`P7/Air.lean`, there with exponent 512).

Statement class: definitions and model lemmas (deterministic).
-/

open Polynomial Finset
open scoped Classical
open V2.Sound
open V2.Sound.IOP (dot boundary fold dual channels Basis Block Lane foldIn Recorded keep unpack
  collect linear_pair productPoly ChecksRow match_at)

set_option linter.unusedSectionVars false
noncomputable section
namespace StarkGen.IOP

variable {B E K I J : Type} [Field B] [Field E] [Field K]

/-! ## Bounded polynomials without proofs -/

/-- `f` when its degree is at most `d`, zero otherwise. -/
def short (f : K[X]) (d : ℕ) : Short K d :=
  if h : f.natDegree ≤ d then ⟨f, h⟩ else ⟨0, by simp⟩

theorem short_val {f : K[X]} {d : ℕ} (h : f.natDegree ≤ d) : (short f d).val = f := by
  unfold short; rw [dif_pos h]

/-- A nonzero member of the family, when there is one. -/
def single (f : I → K[X]) (d : ℕ) : Short K d :=
  if h : ∃ j, f j ≠ 0 then short (f h.choose) d else ⟨0, by simp⟩

theorem checks_single {n d : ℕ} (f : I → K[X]) (hd : ∀ i, (f i).natDegree ≤ d)
    (t : Polys K n d) (j : Fin n) (e : t j = single f d) : ChecksRow t f := by
  intro ne
  refine ⟨ne.choose, ne.choose_spec, j, ?_⟩
  rw [e, single, dif_pos ne, short_val (hd _)]

theorem linear_deg (a b : K) : (C a + C b * X).natDegree ≤ 1 := V2.Sound.IOP.Cube.linear a b

theorem ofFn_deg {n : ℕ} (v : Fin n → K) : (ofFn n v).natDegree ≤ n - 1 := by
  rcases Nat.eq_zero_or_pos n with h | h
  · subst h; simp [ofFn]
  · exact Nat.le_sub_one_of_lt (ofFn_natDegree_lt h v)

/-! ## Finite lists as indexed families -/

/-- V2's `cover` (`P6/CopyList.lean`). -/
theorem cover {Y : Type} [Nonempty Y] {P : Y → Prop} {n : ℕ}
    (h : ∃ s : Finset Y, (∀ y, y ∈ s ↔ P y) ∧ s.card ≤ n) :
    ∃ f : Fin n → Y, ∀ y, P y → ∃ j, f j = y := by
  obtain ⟨s, eq, cap⟩ := h
  let e := s.equivFin
  refine ⟨fun j => if lt : j.val < s.card then (e.symm ⟨j, lt⟩).val else Classical.arbitrary _, ?_⟩
  intro y hy
  let z : ↥s := ⟨y, (eq y).mpr hy⟩
  refine ⟨Fin.castLE cap (e z), ?_⟩
  dsimp only [Fin.val_castLE]
  rw [dif_pos (e z).isLt, Equiv.symm_apply_apply]

/-- V2's `matches_iff` (`Sound/Prefixes.lean`). -/
theorem matches_iff' [Fintype I] {x : I → E} {v : I → J → E} {u : J → E[X]} {d t : ℕ} :
    u ∈ matching x v d t ↔ (∀ j, (u j).natDegree ≤ d) ∧ ∃ S : Finset I, t ≤ S.card ∧
      ∀ i ∈ S, ∀ j, (u j).eval (x i) = v i j := by
  constructor
  · intro h
    exact ⟨h.1, _, h.2, fun i hi => match_at hi⟩
  · rintro ⟨deg, S, sz, hit⟩
    exact ⟨deg, sz.trans (card_le_card (fun i hi => mem_filter.mpr ⟨mem_univ _, hit i hi⟩))⟩

variable (cfg : Config)

theorem card_circle {I₂ : Type} [Fintype I₂] (wf : cfg.WF) (len : Fintype.card I₂ = cfg.N₂) :
    Fintype.card (Circle I₂) = cfg.N₀ := by
  rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, len, wf.fold₀.1, wf.fold₁.1]
  ring

section Lists
variable {I₂ : Type} [Fintype I₂] (D : Geometry cfg I₂ B E K)

/-- `listed` for a received word given as a function. -/
def listedW (W : Circle I₂ → Col cfg → E) (p : Tuple cfg E) :=
  (∀ j, (p j).natDegree ≤ cfg.dO) ∧ ∃ S : Finset (Circle I₂), cfg.T₀ ≤ S.card ∧
    ∀ i ∈ S, ∀ j, (p j).eval (D.b (D.t i)) = W i j

/-- `L` tuples covering the candidate list of a received word. -/
def cands (W : Circle I₂ → Col cfg → E) : Fin cfg.L → Tuple cfg E :=
  if h : ∃ f : Fin cfg.L → Tuple cfg E, ∀ v, listedW cfg D W v → ∃ j, f j = v then h.choose
  else fun _ _ => 0

theorem cands_spec (wf : cfg.WF) (C : Codes cfg D) (len : Fintype.card I₂ = cfg.N₂)
    (W : Circle I₂ → Col cfg → E) : ∀ v, listedW cfg D W v → ∃ j, cands cfg D W j = v := by
  have ex : ∃ f : Fin cfg.L → Tuple cfg E, ∀ v, listedW cfg D W v → ∃ j, f j = v := by
    obtain ⟨t, eq⟩ := circle_candidates wf (card_circle cfg wf len) (D.b ∘ D.t)
      (D.b.injective.comp (distinctNodes cfg D C)) W
    apply cover
    refine ⟨t.list, fun v => ?_, t.cap⟩
    change v ∈ (↑t.list : Set _) ↔ _
    rw [eq, matches_iff']
    rfl
  unfold cands
  rw [dif_pos ex]
  exact ex.choose_spec

/-- The candidate list of the received word, as a `Candidates` message. -/
def oodList (W : Circle I₂ → Col cfg → E) : Candidates E cfg.cols cfg.L cfg.dO :=
  if h : ∃ t : Candidates E cfg.cols cfg.L cfg.dO,
      (↑t.list : Set (Tuple cfg E)) = matching (D.b ∘ D.t) W cfg.dO cfg.T₀ then h.choose
  else ⟨∅, by simp, by simp⟩

theorem oodList_spec (wf : cfg.WF) (C : Codes cfg D) (len : Fintype.card I₂ = cfg.N₂)
    (W : Circle I₂ → Col cfg → E) (v : Tuple cfg E) (h : listedW cfg D W v) :
    v ∈ (oodList cfg D W).list := by
  have ex := circle_candidates wf (card_circle cfg wf len) (D.b ∘ D.t)
      (D.b.injective.comp (distinctNodes cfg D C)) W
  unfold oodList
  rw [dif_pos ex]
  change v ∈ (↑ex.choose.list : Set _)
  rw [ex.choose_spec, matches_iff']
  exact h

/-- The projected list of the base word. -/
def projW (W : Circle I₂ → Fin cfg.base → E) (u : Fin cfg.base → E[X]) :=
  (∀ j, (u j).natDegree ≤ cfg.dO) ∧ ∃ S : Finset (Circle I₂), cfg.T₀ ≤ S.card ∧
    ∀ i ∈ S, ∀ j, (u j).eval (D.b (D.t i)) = W i j

def pcands (W : Circle I₂ → Fin cfg.base → E) : Fin cfg.L → Fin cfg.base → E[X] :=
  if h : ∃ f : Fin cfg.L → Fin cfg.base → E[X], ∀ u, projW cfg D W u → ∃ j, f j = u then h.choose
  else fun _ _ => 0

theorem pcands_spec (wf : cfg.WF) (C : Codes cfg D) (len : Fintype.card I₂ = cfg.N₂)
    (W : Circle I₂ → Fin cfg.base → E) : ∀ u, projW cfg D W u → ∃ j, pcands cfg D W j = u := by
  have ex : ∃ f : Fin cfg.L → Fin cfg.base → E[X], ∀ u, projW cfg D W u → ∃ j, f j = u := by
    obtain ⟨hd, strict, cap⟩ := wf.list₀
    have card := card_circle cfg wf len
    obtain ⟨t, eq⟩ := candidates (cols := cfg.base) (L := cfg.L) (D.b ∘ D.t)
      (D.b.injective.comp (distinctNodes cfg D C)) W hd (card ▸ strict) (card ▸ cap)
    apply cover
    refine ⟨t.list, fun v => ?_, t.cap⟩
    change v ∈ (↑t.list : Set _) ↔ _
    rw [eq, matches_iff']
    rfl
  unfold pcands
  rw [dif_pos ex]
  exact ex.choose_spec

end Lists

/-! ## Copy trials -/

namespace Links
variable {cfg} (L : Links cfg E)

theorem roots_deg (s : Finset E) : (roots s).natDegree ≤ s.card := by
  unfold roots
  apply (natDegree_prod_le _ _).trans
  simp

theorem values_card (a : E) (v : Fin cfg.links → E[X]) : (L.values a v).card ≤ cfg.links :=
  card_image_le.trans ((card_le_univ _).trans_eq (Fintype.card_fin _))

theorem residues_deg (a : E) (v : Fin cfg.links → E[X]) :
    (L.residues a v).natDegree ≤ cfg.links - 1 := by
  apply natDegree_sum_le_of_forall_le
  intro y hy
  apply natDegree_mul_le.trans
  rw [natDegree_C, zero_add]
  apply (roots_deg _).trans
  rw [card_erase_of_mem hy]
  have := L.values_card a v
  omega

theorem guard_deg (a : E) : (L.guard a).natDegree ≤ 1 + 2 * cfg.links := by
  apply natDegree_mul_le.trans
  rw [natDegree_X]
  refine Nat.add_le_add_left ?_ 1
  apply (natDegree_prod_le _ _).trans
  apply (sum_le_sum (g := fun _ => 2) ?_).trans
  · simp [mul_comm]
  intro i _
  apply natDegree_mul_le.trans
  simp

/-- The numerator trial has degree at most `4 · links` (V2: 532). -/
theorem numerator_deg (a : E) : (L.guard a * L.numerator a).natDegree ≤ 4 * cfg.links := by
  rcases Nat.eq_zero_or_pos cfg.links with h0 | hpos
  · have empty (v : Fin cfg.links → E[X]) : L.values a v = ∅ := by
      apply Finset.card_eq_zero.mp
      have := L.values_card a v
      omega
    have z : L.numerator a = 0 := by
      simp [numerator, residues, empty]
    rw [z, mul_zero, natDegree_zero]
    exact Nat.zero_le _
  · have h (u v : Fin cfg.links → E[X]) :
        (L.residues a u * roots (L.values a v)).natDegree ≤ cfg.links - 1 + cfg.links :=
      natDegree_mul_le.trans (Nat.add_le_add (L.residues_deg a u)
        ((roots_deg _).trans (L.values_card a v)))
    refine natDegree_mul_le.trans ((Nat.add_le_add (L.guard_deg a)
      ((natDegree_sub_le _ _).trans (max_le (h _ _) (h _ _)))).trans ?_)
    omega

/-- The denominator trial has degree at most `links · dLink` when every
fingerprint has degree at most `dLink` (V2: 3192 = 133 · 24). -/
theorem compare_deg (hd : ∀ j, (L.src j).natDegree ≤ cfg.dLink ∧ (L.dst j).natDegree ≤ cfg.dLink)
    (i : Fin cfg.links) : (L.compare i).natDegree ≤ cfg.links * cfg.dLink := by
  unfold compare
  apply (natDegree_prod_le _ _).trans
  apply (sum_le_sum (g := fun _ => cfg.dLink) ?_).trans
  · have h := card_le_univ L.enabled
    rw [Fintype.card_fin] at h
    rw [sum_const, smul_eq_mul]
    exact Nat.mul_le_mul_right _ h
  intro j _
  exact natDegree_sub_le _ _ |>.trans (max_le (hd i).1 (hd j).2)

/-- V2's `test` (`P6/CopyDegree.lean`) with the bounds as `short`. -/
def trialOf (i : Fin cfg.links) : CopyTrial E (cfg.links * cfg.dLink) (4 * cfg.links) :=
  (fun _ => short (L.compare i) _, fun a _ => short (L.guard a * L.numerator a) _)

/-- V2's `chooseTest`: the trial of the first broken link, if any. -/
def chooseTrial : CopyTrial E (cfg.links * cfg.dLink) (4 * cfg.links) :=
  if h : ∃ i, L.broken i then L.trialOf h.choose else (fun _ => ⟨0, by simp⟩, fun _ _ => ⟨0, by simp⟩)

theorem chosen (hd : ∀ j, (L.src j).natDegree ≤ cfg.dLink ∧ (L.dst j).natDegree ≤ cfg.dLink)
    (h : ∃ i, L.broken i) : L.Trial h.choose L.chooseTrial := by
  unfold chooseTrial
  rw [dif_pos h]
  exact ⟨⟨0, short_val (L.compare_deg hd _)⟩, fun a => ⟨0, short_val (L.numerator_deg a)⟩⟩

end Links

/-! ## Partial sums of the masked sumcheck (V2 `P8/Partial.lean`, any `n`) -/

section Partial
variable {n : ℕ}

def bitPoint (b : Fin n → Bool) : Fin n → E := fun j => if b j then 1 else 0

def splice (k : ℕ) (r : Fin n → E) (b : Fin n → Bool) : Fin n → E :=
  fun j => if j.val < k then r j else bitPoint b j

def remainingSum (F : (Fin n → E) → E) (k : ℕ) (r : Fin n → E) :=
  (∑ b, F (splice k r b)) / 2 ^ k

def flipAt (i : Fin n) (b : Fin n → Bool) := Function.update b i (!(b i))

theorem flipped (i : Fin n) : Function.Involutive (flipAt i) := by
  intro b
  simp [flipAt]

theorem splitBit (i : Fin n) (g : (Fin n → Bool) → E) :
    (∑ b, g (Function.update b i false)) + (∑ b, g (Function.update b i true)) =
    2 * ∑ b, g b := by
  rw [two_mul]
  conv => rhs; rhs; rw [← Equiv.sum_comp ((flipped i).toPerm (flipAt i)) g]
  rw [← sum_add_distrib, ← sum_add_distrib]
  apply sum_congr rfl
  intro b _
  change _ = g b + g (Function.update b i (!(b i)))
  have eq := Function.update_eq_self i b
  cases he : b i <;> rw [he] at eq <;> simp [eq, add_comm]

theorem spliceUpdate (i : Fin n) (r : Fin n → E) (b : Fin n → Bool) (t : Bool) :
    splice (i.val+1) (Function.update r i (if t then 1 else 0)) b =
    splice i.val r (Function.update b i t) := by
  funext j
  by_cases h : j = i
  · subst j; simp [splice, bitPoint]
  · simp only [splice, bitPoint, Function.update_of_ne h,
      show (j.val < i.val+1) ↔ (j.val < i.val) by have := Fin.val_ne_of_ne h; omega]

theorem sumBoundary (two : (2 : E) ≠ 0) (i : Fin n) (F : (Fin n → E) → E) (r : Fin n → E) :
    remainingSum F (i.val+1) (Function.update r i 0) +
      remainingSum F (i.val+1) (Function.update r i 1) = remainingSum F i.val r := by
  have h := splitBit i (fun b => F (splice i.val r b))
  simp only [← spliceUpdate, Bool.false_eq_true, if_false, if_true] at h
  rw [remainingSum, remainingSum, remainingSum, ← add_div, h, pow_succ, mul_comm (2:E)]
  exact mul_div_mul_right _ _ two

/-- Degree at most `d` in each variable separately (V2 `Individual`, degree 27). -/
def Individual (d : ℕ) (F : (Fin n → E) → E) :=
  ∀ (r : Fin n → E) (i : Fin n), ∃ p : E[X], p.natDegree ≤ d ∧
    ∀ x, p.eval x = F (Function.update r i x)

theorem splice_update (i : Fin n) (r : Fin n → E) (b : Fin n → Bool) (t : E) :
    Function.update (splice i.val r b) i t = splice (i.val+1) (Function.update r i t) b := by
  funext j
  by_cases h : j = i
  · subst j; simp [splice]
  · simp only [splice, Function.update_of_ne h,
      show (j.val < i.val+1) ↔ (j.val < i.val) by have := Fin.val_ne_of_ne h; omega]

theorem sliceSum {d : ℕ} {F : (Fin n → E) → E} (hf : Individual d F) (i : Fin n) (r : Fin n → E) :
    ∃ p : Short E d, ∀ t, p.val.eval t = remainingSum F (i.val+1) (Function.update r i t) := by
  choose p dp hp using fun b => hf (splice i.val r b) i
  refine ⟨⟨(∑ b, p b) * C ((2^(i.val+1))⁻¹), ?_⟩, ?_⟩
  · apply natDegree_mul_le.trans
    rw [natDegree_C, add_zero]
    exact natDegree_sum_le_of_forall_le _ _ (fun b _ => dp b)
  · intro t
    simp only [eval_mul, eval_finsetSum, eval_C, hp, remainingSum, div_eq_mul_inv, splice_update]

/-- The true round polynomial of round `i`, from the history of round
challenges `r`. -/
def truthPoly (d : ℕ) (F : (Fin n → E) → E) (i : Fin n) (r : Fin n → E) : Short E d :=
  if h : ∃ p : Short E d, ∀ t, p.val.eval t = remainingSum F (i.val+1) (Function.update r i t)
  then h.choose else ⟨0, by simp⟩

theorem splice_prefix (i : Fin n) (r : Fin n → E) (b : Fin n → Bool) (t : E) :
    splice (i.val+1) (Function.update (prefixAt i r) i t) b =
      splice (i.val+1) (Function.update r i t) b := by
  funext j
  by_cases h : j = i
  · subst j; simp [splice]
  · simp only [splice, Function.update_of_ne h]
    split
    · rename_i lt
      rw [prefixAt, earlier, dif_pos (show j < i by
        have := Fin.val_ne_of_ne h; exact Fin.lt_def.mpr (by omega))]
      rfl
    · rfl

theorem truthEval {d : ℕ} {F : (Fin n → E) → E} (hf : Individual d F) (i : Fin n)
    (r : Fin n → E) (t : E) :
    (truthPoly d F i (prefixAt i r)).val.eval t =
      remainingSum F (i.val+1) (Function.update r i t) := by
  have ex := sliceSum hf i (prefixAt i r)
  unfold truthPoly
  rw [dif_pos ex, ex.choose_spec]
  unfold remainingSum
  simp only [splice_prefix]

/-- V2's `partialChain` for `n` variables, as a `ChainN`. -/
theorem partialChain (two : (2 : E) ≠ 0) {d : ℕ} {F : (Fin n → E) → E} (hf : Individual d F)
    (r : Fin n → E) :
    ChainN (fun i => (truthPoly d F i (prefixAt i r)).val) r (∑ b, F (bitPoint b)) (F r) := by
  have full (b : Fin n → Bool) : splice n r b = r := funext fun j => if_pos j.isLt
  refine ⟨fun h0 => ?_, fun h => ?_, fun i h => ?_, fun h => ?_⟩
  · subst h0
    have e (b : Fin 0 → Bool) : bitPoint b = r := funext fun j => j.elim0
    simp only [e, sum_const, card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
      pow_zero, one_smul]
  · rw [boundary, truthEval hf, truthEval hf]
    have hs := sumBoundary two ⟨0, h⟩ F r
    simp only at hs
    rw [hs]
    have e (b : Fin n → Bool) : splice 0 r b = bitPoint b :=
      funext fun j => if_neg (Nat.not_lt_zero _)
    simp [remainingSum, e]
  · rw [boundary, truthEval hf, truthEval hf, truthEval hf]
    have hs := sumBoundary two ⟨i + 1, h⟩ F r
    simp only at hs
    rw [hs, Function.update_eq_self]
  · rw [truthEval hf, Function.update_eq_self]
    have e : (⟨n - 1, by omega⟩ : Fin n).val + 1 = n := by simp only; omega
    rw [e]
    simp only [remainingSum, full, sum_const, card_univ, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
    exact mul_div_cancel_left₀ _ (pow_ne_zero _ two)

end Partial

/-! ## The equality rounds read a prefix (V2 `erasePrefix`, any `n`) -/

theorem contractPrefix {n : ℕ} (f : (Fin n → Bool) → K) (r s : Fin n → K) (k : ℕ)
    (h : ∀ j : Fin n, j.val < k → r j = s j) : contract r f k = contract s f k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    funext x
    simp only [contract, ih (fun j hj => h j (by omega))]
    split
    · rename_i lt
      rw [h ⟨k, lt⟩ (Nat.lt_succ_self _)]
    · rfl

theorem erasePrefix {n : ℕ} (f : (Fin n → Bool) → K) (r : Fin n → K) (i : Fin n) :
    erasePoly (prefixAt i r) f i = erasePoly r f i := by
  have h : contract (prefixAt i r) f i.val = contract r f i.val := by
    apply contractPrefix
    intro j hj
    rw [prefixAt, earlier, dif_pos (show j < i from hj)]
    rfl
  funext x; simp only [erasePoly, h]

/-! ## The final quadratic rounds for any number of rounds -/

def stepsN : (f : ℕ) → V2.Sound.IOP.Cube.Vector K f → V2.Sound.IOP.Cube.Vector K f → (Fin f → K) → Fin f → Short K 2
  | 0, _, _, _ => fun i => i.elim0
  | g+1, u, v, r => V2.Sound.IOP.Cube.steps g u v r

theorem chainN_of_chain' {n : ℕ} {s : Fin (n+1) → K[X]} {r : Fin (n+1) → K} {a z : K}
    (h : V2.Sound.IOP.Chain s r a z) : ChainN s r a z where
  empty := fun e => absurd e (Nat.succ_ne_zero n)
  first := fun _ => h.first
  step := fun i hi => h.step ⟨i, by omega⟩
  last := fun _ => h.last

theorem stepsN_chain (f : ℕ) (u v : V2.Sound.IOP.Cube.Vector K f) (r : Fin f → K) :
    ChainN (fun i => (stepsN f u v r i).val) r (dot u v)
      (V2.Sound.IOP.Cube.evaluate f u r * V2.Sound.IOP.Cube.evaluate f v r) := by
  cases f with
  | zero =>
    refine ⟨fun _ => ?_, fun h => absurd h (Nat.lt_irrefl 0), fun i h => absurd h (by omega),
      fun h => absurd h (Nat.lt_irrefl 0)⟩
    letI : Unique (Fin (2^0)) := inferInstanceAs (Unique (Fin 1))
    rw [dot, Fintype.sum_unique]
    rfl
  | succ g => exact chainN_of_chain' (V2.Sound.IOP.Cube.chain g u v r)

theorem stepsN_causal (f : ℕ) (u v : V2.Sound.IOP.Cube.Vector K f) (r s : Fin f → K) (i : Fin f)
    (h : ∀ j < i, r j = s j) : stepsN f u v r i = stepsN f u v s i := by
  cases f with
  | zero => exact i.elim0
  | succ g => exact V2.Sound.IOP.Cube.causal g u v r s i h

theorem dot_cast {a b : ℕ} (h : a = b) (u v : Fin b → K) :
    dot (fun j : Fin a => u (Fin.cast h j)) (fun j => v (Fin.cast h j)) = dot u v := by
  unfold dot
  exact Fintype.sum_equiv (finCongr h) _ _ (fun _ => rfl)

/-! ## Directions of the affine batch (V2 `direction`, `along`, `slice`) -/

section Direction
variable {I : Type}

/-- The coefficient vector with coordinate `j` set to zero and the others
read from `g`. -/
def zeroAt (j : Fin (cfg.cols - 1)) (g : Other K j) : Coeff K (cfg.cols - 1) :=
  fun l => if h : l ≠ j then g ⟨l, h⟩ else 0

theorem zeroAt_rest (j : Fin (cfg.cols - 1)) (g : Coeff K (cfg.cols - 1)) :
    zeroAt cfg j (rest j g) = Function.update g j 0 := by
  funext l
  by_cases h : l = j
  · subst h; simp [zeroAt]
  · rw [zeroAt, dif_pos h, Function.update_of_ne h]
    rfl

theorem batch_update (j : Fin (cfg.cols - 1)) (g : Coeff K (cfg.cols - 1)) (v : Col cfg → K) :
    batch cfg g v = batch cfg (Function.update g j 0) v + g j * v (succ' cfg j) := by
  have h0 : 0 < cfg.cols := by have := j.isLt; omega
  rw [batch_split cfg h0, batch_split cfg h0, add_assoc]
  congr 1
  have e : ∀ l, g l • v (succ' cfg l) =
      Function.update g j 0 l • v (succ' cfg l) + (if l = j then g j * v (succ' cfg j) else 0) := by
    intro l
    by_cases h : l = j
    · subst h; simp
    · simp [h, Function.update_of_ne h]
  rw [sum_congr rfl (fun l _ => e l), sum_add_distrib, sum_ite_eq' univ j, if_pos (mem_univ _)]

/-- The line through the batch in direction `j`. -/
def direction (v : I → Col cfg → K) (j : Fin (cfg.cols - 1)) (g : Other K j) (k : Fin 2)
    (i : I) : K :=
  if k = 0 then batch cfg (zeroAt cfg j g) (v i) else v i (succ' cfg j)

theorem along (v : I → Col cfg → K) (j : Fin (cfg.cols - 1)) (g : Coeff K (cfg.cols - 1)) :
    mix (direction cfg v j (rest j g)) (g j) = fun i => batch cfg g (v i) := by
  funext i
  rw [mix, Fin.sum_univ_two]
  simp only [Fin.val_zero, Fin.val_one, pow_zero, pow_one, one_mul, direction, if_true,
    one_ne_zero, if_false, zeroAt_rest]
  exact (batch_update cfg j g (v i)).symm

/-- The slope index of a row: a coordinate with nonzero slope, if any. -/
def selectSlope (j₀ : Fin (cfg.cols - 1)) (r : Col cfg → K) : Fin (cfg.cols - 1) :=
  if h : ∃ j : Fin (cfg.cols - 1), r (succ' cfg j) ≠ 0 then h.choose else j₀

def slice (j₀ : Fin (cfg.cols - 1)) (r : Col cfg → K) : Direction K (cfg.cols - 1) :=
  let j := selectSlope cfg j₀ r
  ⟨j, fun g _ => short (C (batch cfg (zeroAt cfg j g) r) + C (r (succ' cfg j)) * X) 1⟩

/-- The direction test of the first nonzero row of `v`. -/
def sliceOf (j₀ : Fin (cfg.cols - 1)) (v : I → Col cfg → K) : Direction K (cfg.cols - 1) :=
  if h : ∃ i, ∃ j, v i j ≠ 0 then slice cfg j₀ (v h.choose) else slice cfg j₀ (fun _ => 0)

theorem testDirection {I₂ : Type} (j₀ : Fin (cfg.cols - 1))
    (a : Batch K (cfg.cols - 1) cfg.L (Circle I₂)) (g : Coeff K (cfg.cols - 1))
    (v : I → Col cfg → K) (k : Fin 2 × Fin cfg.L) (h : a.checks k = sliceOf cfg j₀ v) :
    DirectionTest cfg a g v := by
  intro ne
  refine ⟨ne.choose, ne.choose_spec, k, ?_⟩
  rw [h, sliceOf, dif_pos ne]
  set r := v ne.choose with hr
  set j := selectSlope cfg j₀ r with hj
  have slope : r (succ' cfg j) ≠ 0 ∨ ∀ l : Fin (cfg.cols - 1), r (succ' cfg l) = 0 := by
    rw [hj, selectSlope]
    split
    · rename_i e
      exact .inl e.choose_spec
    · rename_i e
      push_neg at e
      exact .inr e
  refine ⟨slope, 0, ?_⟩
  change (short (C (batch cfg (zeroAt cfg j (rest j g)) r) + C (r (succ' cfg j)) * X) 1).val =
    C (batch cfg g r - g j * r (succ' cfg j)) + C (r (succ' cfg j)) * X
  rw [short_val (linear_deg _ _), zeroAt_rest, batch_update cfg j g r, add_sub_cancel_right]

end Direction

/-! ## The out-of-domain weights and the endpoint law (V2 `clearedEndpoint`) -/

/-- `(b.poly δ_i).eval x`: the weight of node `i` in the evaluation at `x`. -/
def evalWeight {I : Type} [DecidableEq I] (b : Basis I K) (x : K) (i : I) : K :=
  (b.poly (Pi.single i 1)).eval x

theorem evalWeight_dot {I : Type} [Fintype I] [DecidableEq I] (b : Basis I K) (x : K)
    (v : I → K) : dot v (evalWeight b x) = (b.poly v).eval x := by
  have h : ∑ i, v i • (Pi.single i 1 : I → K) = v := by
    funext j
    simp [Finset.sum_apply, Pi.single_apply]
  conv => rhs; rw [← h]
  rw [map_sum, eval_finsetSum]
  simp only [dot, evalWeight, map_smul, eval_smul, smul_eq_mul]

section Endpoint
variable {I₂ : Type} [Fintype I₂] (D : Geometry cfg I₂ B E K)

/-- The out-of-domain weight of the point `t`: the circle-basis evaluation
weights divided by the rational-parametrisation factor. -/
def oodWeight (t : E) (i : Row cfg) : K :=
  evalWeight D.circle (D.e t) i / D.e ((1 + t ^ 2) ^ (cfg.dO / 2))

theorem clearedEndpoint {v : Tuple cfg E} (code : InCode cfg D v) (j : Col cfg) (t : E)
    (den : (1 + t ^ 2) ^ (cfg.dO / 2) ≠ 0) :
    (v j).eval t = (1 + t ^ 2) ^ (cfg.dO / 2) * Function.invFun D.e
      (dot (fun i => D.e (data cfg D v j i)) (oodWeight cfg D t)) := by
  have hs : ∑ i, D.e (data cfg D v j i) * evalWeight D.circle (D.e t) i = D.e ((v j).eval t) := by
    have e := evalWeight_dot D.circle (D.e t) (fun i => D.e (data cfg D v j i))
    unfold dot at e
    rw [e, code j, eval_map_apply]
  have h : dot (fun i => D.e (data cfg D v j i)) (oodWeight cfg D t) =
      D.e ((v j).eval t / (1 + t ^ 2) ^ (cfg.dO / 2)) := by
    unfold oodWeight dot
    simp only [div_eq_mul_inv, ← mul_assoc, ← Finset.sum_mul, hs, map_mul, map_inv₀]
  rw [h, Function.leftInverse_invFun D.e.injective]
  exact (mul_div_cancel₀ _ den).symm

end Endpoint

/-! ## The AIR laws -/

section Laws
variable {I₂ : Type} [Fintype I₂] (D : Geometry cfg I₂ B E K) (A : Air cfg I₂ E K)
variable (bits : Bits cfg ≃ Row cfg) (layout : BaseTrace cfg E → Links cfg E)
  (slots : LogUpSlots cfg)

/-- The Boolean total of the θ- and μ-combined AIR at trace `t`: the mask
total plus η times the μ-polynomial whose constant term is the contraction
at ζ of the θ-combined row table and whose other coefficients are the helper
sums (the value `trueTotal` of `IOPSemantic.lean` at `t`). -/
def booleanTotal (t : Trace cfg E) (z : Challenges E) (θ : E) (ζ : Fin cfg.n → E) (μ η : E) : E :=
  A.maskTotal t + (ofFn (cfg.helpers + 1) (Fin.cons
    (contract ζ (fun b => (ofFn cfg.lanes (A.rows z t (bits b))).eval θ) cfg.n (fun _ => false))
    (A.sums t))).eval μ * η

/-- The claims at the opening points read by the evaluator at `α`, for trace
`t` (the value `trueAnswers` of `IOPSemantic.lean` at `t`). -/
def claimsAt (t : Trace cfg E) (α : Fin cfg.n → E) (pts : Fin cfg.k → E) :
    Fin cfg.openings → Col cfg → E :=
  fun o c => Function.invFun D.e (dot (fun r => D.e (t c r))
    (A.weight α pts (Fin.castLE (openings_le cfg) o)))

/-- The semantic function `F` of the masked sumcheck at trace `t` and coins
`z θ ζ μ η`: its value at every point is the evaluator's terminal value on
the true claims, its Boolean sum is the Boolean total, and it has degree at
most `dR` in each variable. -/
structure SemLaw (t : Trace cfg E) (z : Challenges E) (θ : E) (ζ : Fin cfg.n → E) (μ η : E)
    (F : (Fin cfg.n → E) → E) : Prop where
  terminal : ∀ α pts, F α = A.terminal z θ ζ μ η α (claimsAt cfg D A t α pts)
  total : ∑ b, F (bitPoint b) = booleanTotal cfg A bits t z θ ζ μ η
  degree : Individual cfg.dR F

/-- The LogUp identity of one repetition at trace `t`: if the LogUp lane
vanishes on every row and the guard does not vanish at the challenge, the
cleared signed reciprocal sum is the difference of the two helper sums. -/
def LogUpLaw (t : Trace cfg E) (z : Challenges E) (L : Links cfg E) (c : E × E)
    (lane : Fin cfg.lanes) (a b : Fin cfg.helpers) : Prop :=
  (∀ i, A.rows z t i lane = 0) → (L.guard c.1).eval c.2 ≠ 0 →
    (L.numerator c.1).eval c.2 = (L.reduced c.1).eval c.2 * (A.sums t a - A.sums t b)

/-- The statements about the AIR that the accounting strategy needs. Fields
`evaluation`, `finalEval`, `oodWeight` concern the AIR fields set
from the geometry (`queryWeight`, `finalEval`, the out-of-domain slots of
`weight`); `semantic` the terminal function, rows, helper sums and mask total;
`links`, `linkDegree`, `logUp` the copy layout. -/
structure AirLaws : Prop where
  evaluation : ∀ v i, (D.last.poly v).eval (D.nodes.z i) = dot v (A.queryWeight i)
  finalEval : ∀ (tail : 2 ^ (cfg.n - 4) = 2 ^ cfg.f) u r, A.finalEval u r =
    V2.Sound.IOP.Cube.evaluate cfg.f (fun j => u (Fin.cast tail.symm j)) r
  oodWeight : ∀ x pts (i : Fin cfg.k), A.weight x pts (slot cfg i) = oodWeight cfg D (pts i)
  semantic : ∀ t z θ ζ μ η, ∃ F, SemLaw cfg D A bits t z θ ζ μ η F
  char : ∀ n : ℕ, 0 < n → n ≤ cfg.links → (n : E) ≠ 0
  links : ∀ t i, A.link t i = if i ∈ (layout t).enabled then
    (layout t).src i - (layout t).dst i else 0
  linkDegree : ∀ t i, ((layout t).src i).natDegree ≤ cfg.dLink ∧
    ((layout t).dst i).natDegree ≤ cfg.dLink
  logUp : ∀ (t : Trace cfg E) (z : Challenges E),
    LogUpLaw cfg A t z (layout (baseOf cfg t)) z.1 slots.lane₁ slots.a₁ slots.b₁ ∧
    LogUpLaw cfg A t z (layout (baseOf cfg t)) z.2 slots.lane₂ slots.a₂ slots.b₂

/-- The final and semantic sumchecks do not use copy slots. -/
structure SumcheckLaws : Prop where
  evaluation : ∀ v i, (D.last.poly v).eval (D.nodes.z i) = dot v (A.queryWeight i)
  finalEval : ∀ (tail : 2 ^ (cfg.n - 4) = 2 ^ cfg.f) u r, A.finalEval u r =
    V2.Sound.IOP.Cube.evaluate cfg.f (fun j => u (Fin.cast tail.symm j)) r
  oodWeight : ∀ x pts (i : Fin cfg.k), A.weight x pts (slot cfg i) = oodWeight cfg D (pts i)
  semantic : ∀ t z θ ζ μ η, ∃ F, SemLaw cfg D A bits t z θ ζ μ η F

def AirLaws.sumchecks (laws : AirLaws cfg D A bits layout slots) :
    SumcheckLaws cfg D A bits :=
  ⟨laws.evaluation,laws.finalEval,laws.oodWeight,laws.semantic⟩

/-- The semantic function chosen for a trace and coins. -/
def semF (t : Trace cfg E) (z : Challenges E) (θ : E) (ζ : Fin cfg.n → E) (μ η : E) :
    (Fin cfg.n → E) → E :=
  if h : ∃ F, SemLaw cfg D A bits t z θ ζ μ η F then h.choose else fun _ => 0

theorem semF_spec (laws : SumcheckLaws cfg D A bits) (t : Trace cfg E) (z : Challenges E)
    (θ : E) (ζ : Fin cfg.n → E) (μ η : E) : SemLaw cfg D A bits t z θ ζ μ η (semF cfg D A bits t z θ ζ μ η) := by
  have ex := laws.semantic t z θ ζ μ η
  unfold semF
  rw [dif_pos ex]
  exact ex.choose_spec

end Laws

/-! ## The strategy -/

section Strategy
variable {I₂ : Type} [Fintype I₂] (D : Geometry cfg I₂ B E K) (A : Air cfg I₂ E K)
  (m : Finset E) [Nonempty (Outside m)] [Nonempty (Sample cfg I₂)] [Fintype E] [Fintype K]
variable (bits : Bits cfg ≃ Row cfg) (layout : BaseTrace cfg E → Links cfg E)

/-- A tape extending a history; later coins are arbitrary (V2 `extend`). -/
def fill (i : Test) (h : History (Game cfg D m) i) : Coins cfg D m :=
  fun j => if lt : j.ctorIdx < i.ctorIdx then h ⟨j, lt⟩ else Classical.arbitrary _

/-- The accounting strategy for the prover `P` (V2 `adaptiveStrategy` with
`truthAt`, overwritten by `register`). Stage `i` runs `P` on the history
before `i`, lists the candidates of the received word and records, for each
candidate, the polynomial of the corresponding test. -/
def strategyOf (j₀ : Fin (cfg.cols - 1)) (P : Prover cfg D m) : Strategy (Game cfg D m)
  | .copy => fun _ j =>
    let a := layout (fun c => D.read (pcands cfg D (fun i k => D.b (P.base i k)) j c))
    (a.chooseTrial, a.chooseTrial)
  | .theta => fun h j =>
    let w := fill cfg D m .theta h
    let v := cands cfg D (word cfg D (run cfg D m P w)) j
    single (rowPoly cfg D A m w v) (cfg.lanes - 1)
  | .equality => fun h i r j =>
    let w := fill cfg D m .equality h
    let v := cands cfg D (word cfg D (run cfg D m P w)) j
    single (erasePoly r (table cfg D A m w bits v) i) 1
  | .mu => fun h j =>
    let w := fill cfg D m .mu h
    let v := cands cfg D (word cfg D (run cfg D m P w)) j
    short (helperPoly cfg D A m w bits v) cfg.helpers
  | .eta => fun h j =>
    let w := fill cfg D m .eta h
    let T := run cfg D m P w
    short (totalError cfg D A m T w bits (cands cfg D (word cfg D T) j)) 1
  | .masked => fun h =>
    let w := fill cfg D m .masked h
    ⟨P.semantic h, fun i j r =>
      let v := cands cfg D (word cfg D (run cfg D m P w)) j
      truthPoly cfg.dR (semF cfg D A bits (data cfg D v) (w .copy) (w .theta) (w .equality)
        (w .mu) (w .eta)) i r⟩
  | .ood => fun h => oodList cfg D (word cfg D (run cfg D m P (fill cfg D m .ood h)))
  | .affineBatch => fun h =>
    let w := fill cfg D m .affineBatch h
    let T := run cfg D m P w
    ⟨fun j g k x => direction cfg (fun y c => D.e (word cfg D T y c)) j g k x,
      fun k => if k.1 = 0 then sliceOf cfg j₀ (parityVec cfg D (cands cfg D (word cfg D T) k.2))
        else sliceOf cfg j₀ (discrepancy cfg D A m T w (cands cfg D (word cfg D T) k.2))⟩
  | .kappa => fun h j =>
    let w := fill cfg D m .kappa h
    let T := run cfg D m P w
    short (claimPoly cfg D m T w - truePoly cfg D A m w (cands cfg D (word cfg D T) j)) cfg.claims
  | .fold₀ => fun h =>
    let w := fill cfg D m .fold₀ h
    let T := run cfg D m P w
    ⟨U cfg D m T w, fun j => short (firstError cfg D A m T w (cands cfg D (word cfg D T) j)) cfg.dF⟩
  | .fold₁ => fun h =>
    let w := fill cfg D m .fold₁ h
    let T := run cfg D m P w
    ⟨Vchan cfg D T, fun j => short (secondError cfg D A m T w (cands cfg D (word cfg D T) j)) cfg.dF⟩
  | .queries => fun h =>
    let w := fill cfg D m .queries h
    support cfg D m (run cfg D m P w) w
  | .residual => fun h i =>
    let w := fill cfg D m .residual h
    let T := run cfg D m P w
    short (residual cfg D m w (if i = 0 then left cfg D m T w else right cfg D m T w)) (cfg.q - 1)
  | .finalBatch => fun h _ =>
    let w := fill cfg D m .finalBatch h
    short (lastError cfg D A m (run cfg D m P w) w) 1
  | .finalRounds => fun h i r _ =>
    let w := fill cfg D m .finalRounds h
    let T := run cfg D m P w
    if ht : 2 ^ (cfg.n - 4) = 2 ^ cfg.f then
      short ((P.certificate h i r).val - (stepsN cfg.f (fun j => T.final (Fin.cast ht.symm j))
        (fun j => lastWeight cfg D A m w (Fin.cast ht.symm j)) (fun j => D.e (r j)) i).val) 2
    else ⟨0, by simp⟩

end Strategy

#print axioms checks_single
#print axioms cands_spec
#print axioms oodList_spec
#print axioms pcands_spec
#print axioms Links.numerator_deg
#print axioms Links.chosen
#print axioms partialChain
#print axioms erasePrefix
#print axioms stepsN_chain
#print axioms along
#print axioms testDirection
#print axioms clearedEndpoint

end StarkGen.IOP
