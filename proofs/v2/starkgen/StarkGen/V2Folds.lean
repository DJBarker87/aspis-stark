import StarkGen.Folds
import StarkGen.V2Batching

/-!
# Layer 4 at the V2 configuration

Each theorem has exactly the statement of the V2 theorem in `Sound/Query.lean`,
`Sound/Sampler.lean`, `Sound/Opening.lean` or `Sound/Proximity.lean` and is
proved from the parametric theorem of `StarkGen/Folds.lean`; V2's proximity
proposition enters only through `prox_of_row`. The query charge `H` is matched
by rewriting `25488 - 1 = 25487`; no binomial coefficient is evaluated.
-/

open Polynomial Finset
open scoped Classical
open V2.Sound

noncomputable section
namespace StarkGen.V2

theorem line₁_card : Fintype.card Line₁ = N := by
  simp only [Line₁, Line₂, Fintype.card_prod, Fintype.card_fin, N]

section QueryFile
variable {Ω K I : Type} [Fintype Ω]

theorem sampling {S : Finset I} (hs : S.card ≤ 25487)
    (q : Ω → Finset I) (law : ∀ t : Finset I, t.card = 21 →
      prob {w | q w = t} ≤ 1 / (Nat.choose N 21 : ℚ))
    (E : Finset Ω) (hit : ∀ w ∈ E, q w ⊆ S ∧ (q w).card = 21) :
    prob E ≤ H :=
  StarkGen.sampling hs q law E hit

variable [Field K]

theorem backwards (x₁ : Line₁ → K) (x₂ : Line₂ → K)
    (u : Fin 4 → Line₁ → K) (v : Fin 4 → Line₂ → K)
    (α β : K) (V : Line₁ → K) (f : K[X]) (hf : f.natDegree ≤ 63)
    (S : Finset Line₁) (hs : 25488 ≤ S.card)
    (test₁ : ∀ i ∈ S, mix u α i = V i)
    (test₂ : ∀ i ∈ S, mix v β i.1 = f.eval (x₂ i.1))
    (good₁ : lifts x₁ 255 25488 u α) (good₂ : lifts x₂ 63 6372 v β)
    (reassemble : ∀ A, (∀ j, fits x₂ 63 A (v j)) → fits x₁ 255 (A ×ˢ univ) V)
    (x₀ : Circle → K) (batch : Circle → K)
    (circle : (∀ j, fits x₁ 255 S (u j)) → fits x₀ 1024 (S ×ˢ univ) batch) :
    101951 ≤ (S ×ˢ (univ : Finset (Fin 4))).card ∧ fits x₀ 1024 (S ×ˢ univ) batch :=
  StarkGen.backwards (by norm_num) (by norm_num) x₁ x₂ u v α β V f hf S hs test₁ test₂
    good₁ good₂ reassemble x₀ batch circle

theorem lift_cost [Fintype K] [Nonempty Ω]
    (bch25_theorem_4_6 : BCH25_Theorem_4_6 K) (order : Nat.card K = (2^31-1)^10)
    {I₀ I₁ I₂ : Type} [Fintype I₀] [Fintype I₁] [Fintype I₂]
    (len : Fintype.card I₀ = 8388608) (len₁ : Fintype.card I₁ = 2097152)
    (len₂ : Fintype.card I₂ = 524288)
    (x₀ : I₀ → K) (x₁ : I₁ → K) (x₂ : I₂ → K)
    (i₀ : Function.Injective x₀) (i₁ : Function.Injective x₁) (i₂ : Function.Injective x₂)
    {P : Type} [Fintype P] {b : ℚ} (hb : 0 ≤ b)
    (past : Fin 29 → Ω → P) (s t : Ω → P)
    (g : Fin 29 → Ω → K) (α β : Ω → K)
    (h : ∀ j, Fresh (past j) (g j) b) (h₁ : Fresh s α b) (h₂ : Fresh t β b)
    (line : Fin 29 → P → Fin 2 → I₀ → K)
    (u : P → Fin 4 → I₁ → K) (v : P → Fin 4 → I₂ → K) :
    prob ((univ.biUnion fun j => {w ∈ (univ : Finset Ω) | ¬ lifts x₀ 1024 101951 (line j (past j w)) (g j w)}) ∪
      ({w ∈ (univ : Finset Ω) | ¬ lifts x₁ 255 25488 (u (s w)) (α w)} ∪ {w ∈ (univ : Finset Ω) | ¬ lifts x₂ 63 6372 (v (t w)) (β w)}))
      ≤ 29 * (k0 * b) + (k1 * b + k2 * b) :=
  (StarkGen.lift_cost (prox_of_row bch25_theorem_4_6 order Row.circle)
    (prox_of_row bch25_theorem_4_6 order Row.first) (prox_of_row bch25_theorem_4_6 order Row.second)
    len len₁ len₂ x₀ x₁ x₂ i₀ i₁ i₂ hb past s t g α β h h₁ h₂ line u v).trans_eq
    (by push_cast; ring)

end QueryFile

example : type_of% @V2.Sound.sampling = type_of% @sampling := rfl
example : type_of% @V2.Sound.backwards = type_of% @backwards := rfl
example : type_of% @V2.Sound.lift_cost = type_of% @lift_cost := rfl

theorem sample_bound {I : Type} [Fintype I] (length : Fintype.card I = N) (S : Finset I) :
    prob (event fun w : ↥((univ : Finset I).powersetCard 21) => S.card ≤ 25487 ∧ w.val ⊆ S) ≤ H :=
  StarkGen.sample_bound length S

example : type_of% @V2.Sound.sample_bound = type_of% @sample_bound := rfl

section OpeningFile
variable {A K : Type} [Fintype A] [Nonempty A] [Field K] [Fintype K]

/-- The V2 folds are the parametric folds with 469 discrepancies of degree 6. -/
def foldOfV2 {I : Type} (t : V2.Sound.Fold I K) : StarkGen.Fold I K 469 6 :=
  ⟨t.channels, t.discrepancy⟩

theorem fold_bound {I : Type} [Fintype I] (bch25_theorem_4_6 : BCH25_Theorem_4_6 K)
    (order : Nat.card K = (2^31-1)^10) {n d T k : ℕ} (row : Row n d T 3 k)
    (len : Fintype.card I = n) (x : I → K) (inj : Function.Injective x) (t : V2.Sound.Fold I K)
    (h : 1 / (Fintype.card K : ℚ) ≤ atom^2) :
    prob (event fun w => ¬ lifts x d T t.channels w ∨ cancel t.discrepancy w) ≤
      ((k:ℚ)+6*469)*atom^2 :=
  (StarkGen.fold_bound (prox_of_row bch25_theorem_4_6 order row) len x inj (foldOfV2 t)
    (sq_nonneg atom) h).trans_eq (by push_cast; ring)

end OpeningFile

example : type_of% @V2.Sound.fold_bound = type_of% @fold_bound := rfl

section ProximityFile
variable {Ω K P : Type} [Fintype Ω] [Nonempty Ω] [Fintype P]

theorem scan {I : Type} [DecidableEq I] (past : Ω → P) (S : P → Finset I) (q : Ω → Finset I)
    (law : ∀ i (t : Finset I), t.card = 21 →
      prob {w | past w = i ∧ q w = t} ≤ prob {w | past w = i} / (Nat.choose N 21 : ℚ))
    (E : Finset Ω) (hit : ∀ w ∈ E,
      (S (past w)).card ≤ 25487 ∧ q w ⊆ S (past w) ∧ (q w).card = 21) :
    prob E ≤ H :=
  StarkGen.scan past S q law E hit

variable [Field K] [Fintype K]

theorem proximity (bch25_theorem_4_6 : BCH25_Theorem_4_6 K)
    (order : Nat.card K = (2^31-1)^10)
    (x₀ : Circle → K) (x₁ : Line₁ → K) (x₂ : Line₂ → K)
    (i₀ : Function.Injective x₀) (i₁ : Function.Injective x₁) (i₂ : Function.Injective x₂)
    {b : ℚ} (hb : 0 ≤ b) (past : Fin 29 → Ω → P) (s t r : Ω → P)
    (g : Fin 29 → Ω → K) (α β : Ω → K)
    (h : ∀ j, Fresh (past j) (g j) b) (h₁ : Fresh s α b) (h₂ : Fresh t β b)
    (line : Fin 29 → P → Fin 2 → Circle → K)
    (u : P → Fin 4 → Line₁ → K) (v : P → Fin 4 → Line₂ → K)
    (W : Ω → Circle → K) (U : Ω → Fin 29 → Circle → K)
    (batch : Ω → Circle → K) (V : Ω → Line₁ → K) (f : Ω → K[X])
    (S : P → Finset Line₁) (q : Ω → Finset Line₁)
    (law : ∀ i (a : Finset Line₁), a.card = 21 →
      prob {w | r w = i ∧ q w = a} ≤ prob {w | r w = i} / (Nat.choose N 21 : ℚ))
    (eq : ∀ w i, batch w i = W w i + ∑ j, g j w * U w j i)
    (dir : ∀ w j, line j (past j w) 1 = U w j)
    (at_g : ∀ w j, mix (line j (past j w)) (g j w) = batch w)
    (reassemble : ∀ w A, (∀ j, fits x₂ 63 A (v (t w) j)) → fits x₁ 255 (A ×ˢ univ) (V w))
    (circle : ∀ w A, (∀ j, fits x₁ 255 A (u (s w) j)) → fits x₀ 1024 (A ×ˢ univ) (batch w))
    (E : Finset Ω) (sampled : ∀ w ∈ E, q w ⊆ S (r w) ∧ (q w).card = 21)
    (hf : ∀ w ∈ E, (f w).natDegree ≤ 63)
    (test₁ : ∀ w ∈ E, ∀ i ∈ S (r w), mix (u (s w)) (α w) i = V w i)
    (test₂ : ∀ w ∈ E, ∀ i ∈ S (r w), mix (v (t w)) (β w) i.1 = (f w).eval (x₂ i.1))
    (failure : ∀ w ∈ E, ¬ V2.Sound.joint x₀ (S (r w)) (W w) (U w)) :
    prob E ≤ H + (29 * (k0 * b) + (k1 * b + k2 * b)) := by
  have e : (25488 - 1 : ℕ) = 25487 := by norm_num
  refine (StarkGen.proximity (T₁ := 25488) (N₁ := N)
    (prox_of_row bch25_theorem_4_6 order Row.circle)
    (prox_of_row bch25_theorem_4_6 order Row.first) (prox_of_row bch25_theorem_4_6 order Row.second)
    (by norm_num) (by norm_num) circle_card line₁_card (Fintype.card_fin _)
    x₀ x₁ x₂ i₀ i₁ i₂ hb past s t r g α β h h₁ h₂ line u v W U batch V f S q law eq dir at_g
    reassemble circle E sampled hf test₁ test₂ failure).trans_eq ?_
  rw [e]
  push_cast
  rfl

end ProximityFile

example : type_of% @V2.Sound.scan = type_of% @scan := rfl
example : type_of% @V2.Sound.proximity = type_of% @proximity := rfl

/-- The fold and query charges of the V2 configuration are the V2 row costs. -/
theorem fold₀_charge {K : Type} [Field K] [Fintype K] (bch25_theorem_4_6 : BCH25_Theorem_4_6 K)
    (order : Nat.card K = (2^31-1)^10) (x : Line₁ → K) (inj : Function.Injective x)
    (t : V2.Sound.Fold Line₁ K) (h : 1 / (Fintype.card K : ℚ) ≤ atom^2) :
    prob (event fun w => ¬ lifts x 255 25488 t.channels w ∨ cancel t.discrepancy w) ≤
      cost .fold₀ :=
  (StarkGen.fold₀_charge v2 (prox_of_row bch25_theorem_4_6 order Row.first) line₁_card x inj
    (foldOfV2 t) (sq_nonneg atom) h).trans_eq (v2_rowCost .fold₀)

#print axioms sampling
#print axioms backwards
#print axioms lift_cost
#print axioms sample_bound
#print axioms fold_bound
#print axioms scan
#print axioms proximity
#print axioms fold₀_charge

end StarkGen.V2
