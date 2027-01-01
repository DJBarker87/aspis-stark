import StarkGen.Batching

/-!
# Layer 4: query phase and folds, for any configuration

Model theorems. The `q` queries form a uniform `q`-subset of the `N₁`
first-line positions; all of them fall in a fixed success set of fewer than
`T₁` positions with probability at most `C(T₁-1, q)/C(N₁, q)`. Each of the two
four-to-one folds is charged by the exceptional set of its line code and by
the cancellation of `L` discrepancies of degree `dF`. If all sampled
positions pass both fold tests on a support of at least `T₁` positions,
interpolation is recovered backwards through the two folds and the affine
batch, giving joint interpolation of all columns on at least `T₀` circle
points. The proximity premises are `Prox` for the three codes.

The fold arity four is structural: the first line is `I₂ × Fin 4` and the
circle domain `(I₂ × Fin 4) × Fin 4` for an arbitrary second-line type `I₂`.
-/

open Polynomial Finset
open scoped Classical
open V2.Sound

noncomputable section
namespace StarkGen

variable {Ω K I P : Type} [Fintype Ω]

/-! ## Queries -/

/-- A fixed common support of at most `T` positions. -/
theorem sampling {S : Finset I} {q N T : ℕ} (hs : S.card ≤ T)
    (qs : Ω → Finset I) (law : ∀ t : Finset I, t.card = q →
      prob {w | qs w = t} ≤ 1 / (Nat.choose N q : ℚ))
    (E : Finset Ω) (hit : ∀ w ∈ E, qs w ⊆ S ∧ (qs w).card = q) :
    prob E ≤ (Nat.choose T q : ℚ) / Nat.choose N q := by
  have size : (S.powersetCard q).card ≤ Nat.choose T q := by
    rw [card_powersetCard]
    exact Nat.choose_le_choose q hs
  rw [← mul_one_div]
  apply le_trans _ (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr size)
    (div_nonneg zero_le_one (Nat.cast_nonneg _)))
  exact charge _ (fun t => {w | qs w = t})
    (fun w hw => ⟨qs w, mem_powersetCard.mpr (hit w hw), mem_filter.mpr ⟨mem_univ _,rfl⟩⟩)
    (fun t ht => law t (mem_powersetCard.mp ht).2)

/-- The support may depend on the whole history before the query draw. -/
theorem scan [Nonempty Ω] [Fintype P] [DecidableEq I] {q N T : ℕ} (past : Ω → P)
    (S : P → Finset I) (qs : Ω → Finset I)
    (law : ∀ i (t : Finset I), t.card = q →
      prob {w | past w = i ∧ qs w = t} ≤ prob {w | past w = i} / (Nat.choose N q : ℚ))
    (E : Finset Ω) (hit : ∀ w ∈ E,
      (S (past w)).card ≤ T ∧ qs w ⊆ S (past w) ∧ (qs w).card = q) :
    prob E ≤ (Nat.choose T q : ℚ) / Nat.choose N q := by
  let H' : ℚ := (Nat.choose T q : ℚ) / Nat.choose N q
  let mass := fun i => prob {w | past w = i}
  have total : ∑ i, mass i = 1 := by
    unfold mass prob
    simp only [div_eq_mul_inv, ← sum_mul]
    rw [← Nat.cast_sum, sum_card_fiberwise_eq_card_filter univ univ past]
    simp [Fintype.card_ne_zero]
  let D := fun i => E.filter (fun w => past w = i)
  have localBound (i : P) : prob (D i) ≤ mass i * H' := by
    have hm : 0 ≤ mass i := by unfold mass prob; positivity
    have hN : (0:ℚ) ≤ Nat.choose N q := Nat.cast_nonneg _
    by_cases h : (S i).card ≤ T
    · have size : ((S i).powersetCard q).card ≤ Nat.choose T q := by
        rw [card_powersetCard]
        exact Nat.choose_le_choose q h
      unfold H'
      rw [← mul_div_assoc, mul_comm (mass i), mul_div_assoc]
      apply le_trans _ (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr size) (div_nonneg hm hN))
      apply charge _ (fun t => {w | past w = i ∧ qs w = t}) _
        (fun t ht => law i t (mem_powersetCard.mp ht).2)
      intro w hw
      obtain ⟨hE,rfl⟩ := mem_filter.mp hw
      exact ⟨qs w, mem_powersetCard.mpr (hit w hE).2, mem_filter.mpr ⟨mem_univ _,rfl,rfl⟩⟩
    · have he : D i = ∅ := by
        apply eq_empty_of_forall_notMem
        intro w hw
        obtain ⟨hE,rfl⟩ := mem_filter.mp hw
        exact h (hit w hE).1
      rw [he, show prob (∅ : Finset Ω) = 0 by simp [prob]]
      exact mul_nonneg hm (div_nonneg (Nat.cast_nonneg _) hN)
  apply le_trans (cover univ D (fun i => mass i * H')
    (fun w hw => ⟨_, mem_univ _, mem_filter.mpr ⟨hw,rfl⟩⟩) (fun i _ => localBound i))
  rw [← sum_mul, total, one_mul]

/-- A uniform `q`-subset of `N` positions. -/
theorem sample_bound [Fintype I] {q N T : ℕ} (length : Fintype.card I = N) (S : Finset I) :
    prob (event fun w : ↥((univ : Finset I).powersetCard q) => S.card ≤ T ∧ w.val ⊆ S) ≤
      (Nat.choose T q : ℚ) / Nat.choose N q := by
  by_cases h : S.card ≤ T
  · apply sampling h Subtype.val
    · intro t ht
      rw [← length, ← card_univ, ← card_powersetCard, ← Fintype.card_coe]
      unfold prob
      apply div_le_div_of_nonneg_right _ (by positivity)
      have le : ({w : ↥((univ : Finset I).powersetCard q) | w.val = t} :
          Finset ↥((univ : Finset I).powersetCard q)).card ≤ 1 :=
        Finset.card_le_one.mpr fun _ hu _ hv => Subtype.ext
          ((mem_filter.mp hu).2.trans (mem_filter.mp hv).2.symm)
      exact_mod_cast le
    · exact fun w hw => ⟨(occurs.mp hw).2, (mem_powersetCard.mp w.property).2⟩
  · simp only [event, h, false_and, filter_false, prob, card_empty, Nat.cast_zero, zero_div]
    exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

/-- The query charge of the configuration. -/
theorem query_charge [Fintype I] (cfg : Config) (length : Fintype.card I = cfg.N₁)
    (S : Finset I) :
    prob (event fun w : ↥((univ : Finset I).powersetCard cfg.q) =>
      S.card ≤ cfg.T₁ - 1 ∧ w.val ⊆ S) ≤ cfg.rowCost .queries :=
  sample_bound length S

/-- Symbolic bound on the query charge: each of the `q` factors of the
probability without replacement is at most `(T₁-1)/N₁`. -/
theorem queryCharge_le (cfg : Config) (h₁ : cfg.T₁ - 1 ≤ cfg.N₁) (h₂ : cfg.q ≤ cfg.T₁ - 1)
    (h₃ : 0 < cfg.N₁) :
    cfg.queryCharge ≤ (((cfg.T₁ - 1 : ℕ) : ℚ) / cfg.N₁)^cfg.q :=
  choose_bound h₁ h₂ h₃

/-! ## Folds -/

/-- The four channels of a fold and its `L` discrepancies of degree `dF`. -/
structure Fold (I K : Type) [Field K] (L dF : ℕ) where
  channels : Fin 4 → I → K
  discrepancy : Polys K L dF

variable [Field K]

theorem fold_bound [Fintype K] [Fintype I] {L dF n d T cap : ℕ}
    (prox : Prox K n d T 3 cap) (len : Fintype.card I = n) (x : I → K)
    (inj : Function.Injective x) (t : Fold I K L dF) {b : ℚ} (hb : 0 ≤ b)
    (h : 1 / (Fintype.card K : ℚ) ≤ b) :
    prob (event fun w => ¬ lifts x d T t.channels w ∨ cancel t.discrepancy w) ≤
      ((cap : ℚ) + dF * L) * b := by
  have a : prob (event fun w => ¬ lifts x d T t.channels w) ≤ cap * b := by
    unfold prob
    rw [div_eq_mul_inv, ← one_div]
    apply mul_le_mul _ h (by positivity) (by positivity)
    apply Nat.cast_le.mpr
    exact (card_le_card (show event (fun w => ¬ lifts x d T t.channels w) ⊆
      {w ∈ (univ : Finset K) | ¬ lifts x d T t.channels w} by intro w; simp)).trans
      (prox len x inj t.channels)
  have c := cancels t.discrepancy hb id Function.injective_id h
  apply le_trans _ ((prob_join a c).trans_eq (by ring))
  exact prob_mono (by intro w; simp)

theorem fold₀_charge [Fintype K] [Fintype I] (cfg : Config)
    (prox : Prox K cfg.N₁ cfg.d₁ cfg.T₁ 3 cfg.K₁) (len : Fintype.card I = cfg.N₁)
    (x : I → K) (inj : Function.Injective x) (t : Fold I K cfg.L cfg.dF) (hb : 0 ≤ cfg.b)
    (h : 1 / (Fintype.card K : ℚ) ≤ cfg.b) :
    prob (event fun w => ¬ lifts x cfg.d₁ cfg.T₁ t.channels w ∨ cancel t.discrepancy w) ≤
      cfg.rowCost .fold₀ :=
  fold_bound prox len x inj t hb h

theorem fold₁_charge [Fintype K] [Fintype I] (cfg : Config)
    (prox : Prox K cfg.N₂ cfg.d₂ cfg.T₂ 3 cfg.K₂) (len : Fintype.card I = cfg.N₂)
    (x : I → K) (inj : Function.Injective x) (t : Fold I K cfg.L cfg.dF) (hb : 0 ≤ cfg.b)
    (h : 1 / (Fintype.card K : ℚ) ≤ cfg.b) :
    prob (event fun w => ¬ lifts x cfg.d₂ cfg.T₂ t.channels w ∨ cancel t.discrepancy w) ≤
      cfg.rowCost .fold₁ :=
  fold_bound prox len x inj t hb h

/-! ## Backwards through the folds -/

section Backwards
variable {I₂ : Type}

/-- Undo both folds on the same support `S`; the two reassembly hypotheses
describe the inverse changes of basis on four-point fibres. -/
theorem backwards {d₁ d₂ T₀ T₁ T₂ : ℕ} (hT : 4 * T₂ ≤ T₁) (hT₀ : T₀ ≤ 4 * T₁)
    (x₁ : I₂ × Fin 4 → K) (x₂ : I₂ → K)
    (u : Fin 4 → I₂ × Fin 4 → K) (v : Fin 4 → I₂ → K)
    (α β : K) (V : I₂ × Fin 4 → K) (f : K[X]) (hf : f.natDegree ≤ d₂)
    (S : Finset (I₂ × Fin 4)) (hs : T₁ ≤ S.card)
    (test₁ : ∀ i ∈ S, mix u α i = V i)
    (test₂ : ∀ i ∈ S, mix v β i.1 = f.eval (x₂ i.1))
    (good₁ : lifts x₁ d₁ T₁ u α) (good₂ : lifts x₂ d₂ T₂ v β)
    (reassemble : ∀ A, (∀ j, fits x₂ d₂ A (v j)) → fits x₁ d₁ (A ×ˢ univ) V)
    (x₀ : (I₂ × Fin 4) × Fin 4 → K) (batch : (I₂ × Fin 4) × Fin 4 → K) {dO : ℕ}
    (circle : (∀ j, fits x₁ d₁ S (u j)) → fits x₀ dO (S ×ˢ univ) batch) :
    T₀ ≤ (S ×ˢ (univ : Finset (Fin 4))).card ∧ fits x₀ dO (S ×ˢ univ) batch := by
  let A := S.image Prod.fst
  have sub : S ⊆ A ×ˢ (univ : Finset (Fin 4)) := fun i hi =>
    mem_product.mpr ⟨mem_image_of_mem _ hi, mem_univ _⟩
  have size := card_le_card sub
  simp only [card_product, card_univ, Fintype.card_fin] at size
  have h₂ : fits x₂ d₂ A (mix v β) := by
    refine ⟨f,hf,?_⟩
    intro j hj
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
    exact (test₂ i hi).symm
  obtain ⟨g,hg,eg⟩ := reassemble A (good₂ A (by omega) h₂)
  refine ⟨by rw [card_product, card_univ, Fintype.card_fin]; omega, ?_⟩
  exact circle (good₁ S hs ⟨g,hg,fun i hi => (eg i (sub hi)).trans (test₁ i hi).symm⟩)

end Backwards

/-! ## Lifting charges and the proximity theorem -/

theorem unionM {m : ℕ} {D : Fin m → Finset Ω} {b : ℚ} (h : ∀ j, prob (D j) ≤ b) :
    prob (univ.biUnion D) ≤ m * b := by
  simpa only [card_univ, Fintype.card_fin] using
    charge univ D (E := univ.biUnion D) (fun _ hw => mem_biUnion.mp hw) (fun j _ => h j)

/-- One line for each of the `m` free coefficients, then the two folds. -/
theorem lift_cost [Fintype K] [Nonempty Ω] {I₀ I₁ I₂ : Type} [Fintype I₀] [Fintype I₁] [Fintype I₂]
    {m N₀ N₁ N₂ dO d₁ d₂ T₀ T₁ T₂ K₀ K₁ K₂ : ℕ}
    (p₀ : Prox K N₀ dO T₀ 1 K₀) (p₁ : Prox K N₁ d₁ T₁ 3 K₁) (p₂ : Prox K N₂ d₂ T₂ 3 K₂)
    (len : Fintype.card I₀ = N₀) (len₁ : Fintype.card I₁ = N₁) (len₂ : Fintype.card I₂ = N₂)
    (x₀ : I₀ → K) (x₁ : I₁ → K) (x₂ : I₂ → K)
    (i₀ : Function.Injective x₀) (i₁ : Function.Injective x₁) (i₂ : Function.Injective x₂)
    [Fintype P] {b : ℚ} (hb : 0 ≤ b)
    (past : Fin m → Ω → P) (s t : Ω → P)
    (g : Fin m → Ω → K) (α β : Ω → K)
    (h : ∀ j, Fresh (past j) (g j) b) (h₁ : Fresh s α b) (h₂ : Fresh t β b)
    (line : Fin m → P → Fin 2 → I₀ → K)
    (u : P → Fin 4 → I₁ → K) (v : P → Fin 4 → I₂ → K) :
    prob ((univ.biUnion fun j =>
        {w ∈ (univ : Finset Ω) | ¬ lifts x₀ dO T₀ (line j (past j w)) (g j w)}) ∪
      ({w ∈ (univ : Finset Ω) | ¬ lifts x₁ d₁ T₁ (u (s w)) (α w)} ∪
        {w ∈ (univ : Finset Ω) | ¬ lifts x₂ d₂ T₂ (v (t w)) (β w)}))
      ≤ m * (K₀ * b) + (K₁ * b + K₂ * b) := by
  have c₀ := fun j => correlated p₀ len x₀ i₀ hb (h j) (line j)
  have c₁ := correlated p₁ len₁ x₁ i₁ hb h₁ u
  have c₂ := correlated p₂ len₂ x₂ i₂ hb h₂ v
  exact prob_join (unionM c₀) (prob_join c₁ c₂)

/-- The common support is large enough for a joint ambient interpolant. -/
def joint {I₂ : Type} (x : (I₂ × Fin 4) × Fin 4 → K) (T₀ dO : ℕ) {m : ℕ}
    (S : Finset (I₂ × Fin 4)) (W : (I₂ × Fin 4) × Fin 4 → K)
    (U : Fin m → (I₂ × Fin 4) × Fin 4 → K) : Prop :=
  let A := S ×ˢ (univ : Finset (Fin 4))
  T₀ ≤ A.card ∧ fits x dO A W ∧ ∀ j, fits x dO A (U j)

/-- If all `q` sampled positions pass both fold tests on the support, failure
of joint ambient interpolation costs one query charge and the lifting charges.
Each fibre reconstruction is an explicit algebraic hypothesis. -/
theorem proximity [Fintype K] [Nonempty Ω] [Fintype P] {I₂ : Type} [Fintype I₂] [DecidableEq I₂]
    {m q N₀ N₁ N₂ dO d₁ d₂ T₀ T₁ T₂ K₀ K₁ K₂ : ℕ}
    (p₀ : Prox K N₀ dO T₀ 1 K₀) (p₁ : Prox K N₁ d₁ T₁ 3 K₁) (p₂ : Prox K N₂ d₂ T₂ 3 K₂)
    (hT : 4 * T₂ ≤ T₁) (hT₀ : T₀ ≤ 4 * T₁)
    (len : Fintype.card ((I₂ × Fin 4) × Fin 4) = N₀) (len₁ : Fintype.card (I₂ × Fin 4) = N₁)
    (len₂ : Fintype.card I₂ = N₂)
    (x₀ : (I₂ × Fin 4) × Fin 4 → K) (x₁ : I₂ × Fin 4 → K) (x₂ : I₂ → K)
    (i₀ : Function.Injective x₀) (i₁ : Function.Injective x₁) (i₂ : Function.Injective x₂)
    {b : ℚ} (hb : 0 ≤ b) (past : Fin m → Ω → P) (s t r : Ω → P)
    (g : Fin m → Ω → K) (α β : Ω → K)
    (h : ∀ j, Fresh (past j) (g j) b) (h₁ : Fresh s α b) (h₂ : Fresh t β b)
    (line : Fin m → P → Fin 2 → (I₂ × Fin 4) × Fin 4 → K)
    (u : P → Fin 4 → I₂ × Fin 4 → K) (v : P → Fin 4 → I₂ → K)
    (W : Ω → (I₂ × Fin 4) × Fin 4 → K) (U : Ω → Fin m → (I₂ × Fin 4) × Fin 4 → K)
    (batch : Ω → (I₂ × Fin 4) × Fin 4 → K) (V : Ω → I₂ × Fin 4 → K) (f : Ω → K[X])
    (S : P → Finset (I₂ × Fin 4)) (qs : Ω → Finset (I₂ × Fin 4))
    (law : ∀ i (a : Finset (I₂ × Fin 4)), a.card = q →
      prob {w | r w = i ∧ qs w = a} ≤ prob {w | r w = i} / (Nat.choose N₁ q : ℚ))
    (eq : ∀ w i, batch w i = W w i + ∑ j, g j w * U w j i)
    (dir : ∀ w j, line j (past j w) 1 = U w j)
    (at_g : ∀ w j, mix (line j (past j w)) (g j w) = batch w)
    (reassemble : ∀ w A, (∀ j, fits x₂ d₂ A (v (t w) j)) → fits x₁ d₁ (A ×ˢ univ) (V w))
    (circle : ∀ w A, (∀ j, fits x₁ d₁ A (u (s w) j)) → fits x₀ dO (A ×ˢ univ) (batch w))
    (E : Finset Ω) (sampled : ∀ w ∈ E, qs w ⊆ S (r w) ∧ (qs w).card = q)
    (hf : ∀ w ∈ E, (f w).natDegree ≤ d₂)
    (test₁ : ∀ w ∈ E, ∀ i ∈ S (r w), mix (u (s w)) (α w) i = V w i)
    (test₂ : ∀ w ∈ E, ∀ i ∈ S (r w), mix (v (t w)) (β w) i.1 = (f w).eval (x₂ i.1))
    (failure : ∀ w ∈ E, ¬ joint x₀ T₀ dO (S (r w)) (W w) (U w)) :
    prob E ≤ (Nat.choose (T₁ - 1) q : ℚ) / Nat.choose N₁ q +
      (m * (K₀ * b) + (K₁ * b + K₂ * b)) := by
  have ca := lift_cost p₀ p₁ p₂ len len₁ len₂ x₀ x₁ x₂ i₀ i₁ i₂ hb past s t g α β h h₁ h₂
    line u v
  have draws := scan (T := T₁ - 1) r S qs law (E.filter fun w => (S (r w)).card ≤ T₁ - 1)
    (fun w hw => ⟨(mem_filter.mp hw).2, sampled w (mem_filter.mp hw).1⟩)
  refine (prob_mono ?_).trans (prob_join draws ca)
  intro w hw
  by_cases hs : (S (r w)).card ≤ T₁ - 1
  · exact mem_union_left _ (mem_filter.mpr ⟨hw,hs⟩)
  apply mem_union_right
  by_contra hbad
  have good₁ : lifts x₁ d₁ T₁ (u (s w)) (α w) := by
    by_contra he
    exact hbad (mem_union_right _ (mem_union_left _ (mem_filter.mpr ⟨mem_univ _,he⟩)))
  have good₂ : lifts x₂ d₂ T₂ (v (t w)) (β w) := by
    by_contra he
    exact hbad (mem_union_right _ (mem_union_right _ (mem_filter.mpr ⟨mem_univ _,he⟩)))
  have good : ∀ j, lifts x₀ dO T₀ (line j (past j w)) (g j w) := by
    intro j
    by_contra he
    exact hbad (mem_union_left _ (mem_biUnion.mpr ⟨j,mem_univ _,mem_filter.mpr ⟨mem_univ _,he⟩⟩))
  obtain ⟨size, fit⟩ := backwards hT hT₀ x₁ x₂ _ _ _ _ _ _ (hf w hw) (S (r w)) (by omega)
    (test₁ w hw) (test₂ w hw) good₁ good₂ (reassemble w) x₀ _ (circle w _)
  exact failure w hw ⟨size, affine x₀ _ size (W w) (U w) (fun j => g j w) _ (eq w)
    (fun j => line j (past j w)) (dir w) (at_g w) good fit⟩

#print axioms sampling
#print axioms scan
#print axioms sample_bound
#print axioms query_charge
#print axioms queryCharge_le
#print axioms fold_bound
#print axioms fold₀_charge
#print axioms fold₁_charge
#print axioms backwards
#print axioms lift_cost
#print axioms proximity

end StarkGen
