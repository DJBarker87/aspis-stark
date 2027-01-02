import StarkGen.FiatShamir.Restoration

/-!
# The constant prover of a transcript and the locality of `strategyOf`

`GenRegistered` asks for a prover whose run on the coins is the submitted
transcript and whose accounting strategy `strategyOf` agrees with the book at
every logged challenge. The prover is the constant prover `constProver T`,
which sends the fields of `T` whatever the coins (`run_const`).

The book sees only the log before a challenge, so it knows only the fields of
`T` absorbed before that challenge. `mixAt r js jf T T'` takes the fields of
`T` that are absorbed before a challenge of stage rank `r` (with `js`
semantic rounds and `jf` final rounds already sent) and the rest from `T'`.
The locality lemmas state that the strategy of the constant prover at that
challenge reads only those fields: for any `T'` it is the strategy of
`constProver (mixAt … T T')`. They hold for every AIR `A`, so for every
masking mode.

Statement class: definitions and model lemmas (deterministic).
-/

open Polynomial Finset
open V2.Sound
open scoped Classical

noncomputable section
namespace StarkGen.FiatShamir.Discharge
open StarkGen StarkGen.IOP

variable (cfg : Config) {B E K I₂ : Type} [Field B] [Field E] [Field K]
  [Fintype E] [Fintype K] [Fintype I₂]
  (D : Geometry cfg I₂ B E K) (A : Air cfg I₂ E K) (m : Finset E) [Nonempty (Outside m)]
  [Nonempty (Sample cfg I₂)]

/-- The prover that sends the fields of `T` on every history. -/
def constProver (T : Messages cfg I₂ B E K) : Prover cfg D m where
  base := T.base
  mask := T.mask
  helpers _ := T.helpers
  total _ := T.total
  semantic _ i _ := T.semantic i
  claims _ i := T.answers (Fin.castLE (openings_le cfg) i)
  endpoints _ i := T.answers (slot cfg i)
  inactive _ := T.inactive
  first _ := T.first
  V _ := T.V
  second _ := T.second
  final _ := T.final
  certificate _ i _ := T.certificate i

theorem run_const (T : Messages cfg I₂ B E K) (w : Coins cfg D m) :
    run cfg D m (constProver cfg D m T) w = T := by
  cases T
  simp only [run, constProver]
  congr 1
  funext j c
  split
  · rfl
  · congr 2
    apply Fin.ext
    simp only [slot]
    omega

/-- The fields of `T` absorbed before a challenge of stage rank `r` (`Test.ctorIdx`),
after `js` semantic rounds and `jf` final rounds; the other fields from `T'`.
Absorption order: base and mask with the first root (seed), helpers with the
second root (θ row), the mask total before `η`, semantic round `j` before
masked challenge `j`, the claims and endpoints before the affine batch, the
inactive claim before `κ`, the first fold polynomial before `α₀`, the folded
oracle and second fold polynomial before `α₁`, the final polynomial before the
queries, certificate `j` before final challenge `j`. -/
def mixAt (r js jf : ℕ) (T T' : Messages cfg I₂ B E K) : Messages cfg I₂ B E K where
  base := T.base
  mask := T.mask
  helpers := if 1 ≤ r then T.helpers else T'.helpers
  total := if 4 ≤ r then T.total else T'.total
  semantic k := if k.val < js then T.semantic k else T'.semantic k
  answers := if 7 ≤ r then T.answers else T'.answers
  inactive := if 8 ≤ r then T.inactive else T'.inactive
  first := if 9 ≤ r then T.first else T'.first
  V := if 10 ≤ r then T.V else T'.V
  second := if 10 ≤ r then T.second else T'.second
  final := if 11 ≤ r then T.final else T'.final
  certificate k := if k.val < jf then T.certificate k else T'.certificate k

/-- The semantic rounds sent before a block challenge of rank `r`. -/
def semBefore (r : ℕ) : ℕ := if 5 < r then cfg.n else 0

section Local
variable (bits : Bits cfg ≃ Row cfg) (layout : BaseTrace cfg E → Links cfg E)
  (j₀ : Fin (cfg.cols - 1))

local notation "strat" => strategyOf cfg D A m bits layout j₀

/-- Block challenges: the strategy of the constant prover at stage `i` reads
only the fields absorbed before `i`. -/
theorem block_local (T T' : Messages cfg I₂ B E K) (i : Test)
    (hm : i ≠ .masked) (hf : i ≠ .finalRounds) :
    strat (constProver cfg D m T) i =
      strat (constProver cfg D m
        (mixAt cfg i.ctorIdx (semBefore cfg i.ctorIdx) 0 T T')) i := by
  cases i
  all_goals first
    | exact absurd rfl hm
    | exact absurd rfl hf
    | rfl

/-- Masked sub-rounds: the sent polynomials are the semantic messages, and the
true polynomials read only the committed word and the earlier coins. -/
theorem masked_sent (T : Messages cfg I₂ B E K)
    (h : History (Game cfg D m) .masked) (k : Fin cfg.n) (r : Fin cfg.n → E) :
    ((strat (constProver cfg D m T) .masked h : Rounds E cfg.n cfg.L cfg.dR)).sent k r =
      T.semantic k := rfl

theorem masked_truth (T T' : Messages cfg I₂ B E K) (js : ℕ)
    (h : History (Game cfg D m) .masked) :
    ((strat (constProver cfg D m T) .masked h : Rounds E cfg.n cfg.L cfg.dR)).truth =
      ((strat (constProver cfg D m (mixAt cfg 5 js 0 T T')) .masked h :
        Rounds E cfg.n cfg.L cfg.dR)).truth := rfl

theorem mix_certificate (r js jf : ℕ) (T T' : Messages cfg I₂ B E K) (k : Fin cfg.f)
    (hk : k.val < jf) : (mixAt cfg r js jf T T').certificate k = T.certificate k := by
  simp [mixAt, hk]

theorem mix_semantic (r js jf : ℕ) (T T' : Messages cfg I₂ B E K) (k : Fin cfg.n)
    (hk : k.val < js) : (mixAt cfg r js jf T T').semantic k = T.semantic k := by
  simp [mixAt, hk]

/-- Final sub-round `k`: the strategy reads certificate `k`, the final
polynomial and the earlier coins. -/
theorem final_local (T T' : Messages cfg I₂ B E K)
    (h : History (Game cfg D m) .finalRounds) (k : Fin cfg.f) (r : Fin cfg.f → E) :
    ((strat (constProver cfg D m T) .finalRounds h : Sequence E K cfg.f 1 2)) k r =
      ((strat (constProver cfg D m (mixAt cfg 14 cfg.n (k.val + 1) T T')) .finalRounds h :
        Sequence E K cfg.f 1 2)) k r := by
  have hc := mix_certificate cfg 14 cfg.n (k.val + 1) T T' k (Nat.lt_succ_self _)
  simp only [strategyOf, constProver, hc]
  rfl

end Local

/-! ## Coins before a stage -/

/-- Two tapes agree on every stage before `i`. -/
def CoinsBefore {D : Geometry cfg I₂ B E K} {m : Finset E} [Nonempty (Outside m)]
    (i : Test) (w w' : Coins cfg D m) : Prop :=
  ∀ j : Test, j.ctorIdx < i.ctorIdx → w j = w' j

theorem before_eq {i : Test} {w w' : Coins cfg D m} (h : CoinsBefore cfg i w w') :
    before (Game cfg D m) i w = before (Game cfg D m) i w' := by
  funext j
  exact h j.1 j.2

/-- `prefixAt k` reads the coordinates below `k` only. -/
theorem prefixAt_congr {n : ℕ} {X : Type} [Nonempty X] (k : Fin n) {y y' : Fin n → X}
    (h : ∀ i : Fin n, i < k → y i = y' i) : prefixAt k y = prefixAt k y' := by
  funext i
  simp only [prefixAt, earlier]
  split
  · rename_i hi
    exact h i hi
  · rfl

#print axioms run_const
#print axioms block_local
#print axioms masked_sent
#print axioms masked_truth
#print axioms final_local
#print axioms before_eq
#print axioms prefixAt_congr

end StarkGen.FiatShamir.Discharge
