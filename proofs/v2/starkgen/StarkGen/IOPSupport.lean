import StarkGen.IOPRecon

/-!
# Layer 6b, part 3: the common success set, for any configuration

The counterpart of `Sound/Support.lean`. `modelFailure` extends the failure
event of `Transcript.lean` (which `transcript` bounds by `ErrorBound cfg`) by
failure of lifting on the sampled support, and `covered` shows that it lies in
the union of the fifteen row events. `recover` and `liftColumns` rebuild the
folded and the ambient interpolants on the support. The thresholds `25488`,
`6372`, `101951` become `T₁`, `T₂`, `T₀`; the degrees `1024`, `255`, `63`
become `dO`, `d₁`, `d₂`.

Statement class: model theorems (deterministic, about one tape).
-/

open Polynomial Finset
open scoped Classical
open V2.Sound
open V2.Sound.IOP (dot boundary fold dual channels Basis Block Lane foldIn Layer uniqueOn descent
  fold_eval rebuild)

set_option linter.unusedSectionVars false
noncomputable section
namespace StarkGen.IOP

variable {B E K I J : Type} [Field B] [Field E] [Field K]
variable (cfg : Config)

def onSet {n : ℕ} (x : I → K) (d : ℕ) (S : Finset I) (u : Fin (n+1) → I → K) (a : K) :=
  fits x d S (mix u a) → ∀ j, fits x d S (u j)

def parents {I₂ : Type} (S : Finset (Line₁ I₂)) := S.image Prod.fst
def children {I₂ : Type} (S : Finset (Line₁ I₂)) := S ×ˢ (univ : Finset (Fin 4))

theorem sizes {I₂ : Type} (wf : cfg.WF) {S : Finset (Line₁ I₂)} (h : cfg.T₁ ≤ S.card) :
    cfg.T₂ ≤ (parents S).card ∧ cfg.T₀ ≤ (children S).card := by
  have sub : S ⊆ parents S ×ˢ (univ : Finset (Fin 4)) := fun i hi =>
    mem_product.mpr ⟨mem_image_of_mem _ hi, mem_univ _⟩
  have size := card_le_card sub
  simp only [children, card_product, card_univ, Fintype.card_fin] at size ⊢
  have := wf.thresholds
  omega

/-- Only the actual three sets matter, even for an exceptional parameter. -/
structure Local {I₂ : Type} (x : Nodes K I₂) (a : Batch K (cfg.cols - 1) cfg.L (Circle I₂))
    (u : Fold (Line₁ I₂) K cfg.L cfg.dF) (v : Fold I₂ K cfg.L cfg.dF)
    (S : Finset (Line₁ I₂)) (g : Coeff K (cfg.cols - 1)) (α β : K) : Prop where
  large : cfg.T₁ ≤ S.card
  line : ∀ j, onSet x.x cfg.dO (children S) (a.line j (rest j g)) (g j)
  first : onSet x.y cfg.d₁ S u.channels α
  second : onSet x.z cfg.d₂ (parents S) v.channels β

variable {I₂ : Type} [Fintype I₂] (D : Geometry cfg I₂ B E K) (A : Air cfg I₂ E K)
  (m : Finset E) [Nonempty (Outside m)] [Nonempty (Sample cfg I₂)]
  [Fintype E] [Fintype K] (T : Messages cfg I₂ B E K) (w : Coins cfg D m)
variable (p : Strategy (Game cfg D m))

abbrev msg (i : Test) := play (Game cfg D m) p i w

def Enough := Local cfg D.nodes (msg cfg D m w p .affineBatch) (msg cfg D m w p .fold₀)
  (msg cfg D m w p .fold₁) (msg cfg D m w p .queries) (w .affineBatch) (w .fold₀) (w .fold₁)

def Hit := (w .queries : OrderedSample cfg I₂).1.val ⊆ (msg cfg D m w p .queries : Finset (Line₁ I₂))

attribute [-instance] Fintype.decidablePiFintype in
/-- Extend the failure event of `Transcript.lean` by failure of lifting on
the sampled support. -/
def modelFailure :=
  failure cfg m D.e D.nodes p ∪
    event (fun r : Coins cfg D m => Hit cfg D m r p ∧ ¬ Enough cfg D m r p)

attribute [-instance] Fintype.decidablePiFintype in
theorem covered (wf : cfg.WF) : modelFailure cfg D m p ⊆ groups (rowEvent (Game cfg D m) p) := by
  unfold modelFailure
  refine union_subset (accounted cfg m D.e D.nodes p wf) ?_
  refine group_inclusion (Game cfg D m) p (fun r => Hit cfg D m r p ∧ ¬ Enough cfg D m r p) ?_
  rintro r ⟨hit, hn⟩
  by_contra! h
  have large : cfg.T₁ ≤ (msg cfg D m r p .queries : Finset (Line₁ I₂)).card := by
    by_contra hl
    exact h .queries ⟨Nat.le_sub_one_of_lt (not_le.mp hl), hit⟩
  apply hn
  exact ⟨large, fun j => Classical.byContradiction fun no =>
    h .affineBatch (Or.inl ⟨j, fun lifts' => no (lifts' _ (sizes cfg wf large).2)⟩),
    Classical.byContradiction fun no => h .fold₀ (Or.inl fun l => no (l _ large)),
    Classical.byContradiction fun no => h .fold₁ (Or.inl fun l => no (l _ (sizes cfg wf large).1))⟩

/-- No loss event of `Transcript.lean` occurs; the masked-round loss is
`wrong`. -/
def Safe := ∀ i, ¬ lost cfg m D.e D.nodes i (msg cfg D m w p i) (w i)

attribute [-instance] Fintype.decidablePiFintype in
theorem safe_of_outside (h : w ∉ modelFailure cfg D m p) : Safe cfg D m w p := by
  intro i hi
  apply h
  unfold modelFailure
  rw [mem_union]
  left
  unfold failure
  rw [occurs]
  exact Or.inl ⟨i, hi⟩

structure Oracles : Prop where
  set : (msg cfg D m w p .queries : Finset (Line₁ I₂)) = support cfg D m T w
  first : (msg cfg D m w p .fold₀ : Fold (Line₁ I₂) K cfg.L cfg.dF).channels = U cfg D m T w
  second : (msg cfg D m w p .fold₁ : Fold I₂ K cfg.L cfg.dF).channels = Vchan cfg D T
  slope : ∀ j, (msg cfg D m w p .affineBatch : Batch K (cfg.cols - 1) cfg.L (Circle I₂)).line j
    (rest j (w .affineBatch)) 1 = fun i => D.e (word cfg D T i (succ' cfg j))
  value : ∀ j, mix ((msg cfg D m w p .affineBatch : Batch K (cfg.cols - 1) cfg.L (Circle I₂)).line j
    (rest j (w .affineBatch))) ((w .affineBatch : Coeff K (cfg.cols - 1)) j) = Bword cfg D m T w

structure Backwards (S : Finset (Line₁ I₂)) (c : Row cfg → K) : Prop where
  size : cfg.T₁ ≤ S.card
  agrees : ∀ i ∈ children S, (D.circle.poly c).eval (D.nodes.x i) = Bword cfg D m T w i
  middle : ∀ i ∈ S, (D.line.poly (fold (α cfg D m w) c)).eval (D.nodes.y i) = T.V i
  final : fold (β cfg D m w) (fold (α cfg D m w) c) = T.final

theorem in_support (i : Line₁ I₂) :
    i ∈ support cfg D m T w ↔ left cfg D m T w i = 0 ∧ right cfg D m T w i = 0 := by
  simp only [support, mem_filter, mem_univ, true_and]

attribute [local irreducible] support

theorem recover (wf : cfg.WF) (C : Codes cfg D) (o : Oracles cfg D m T w p)
    (h : Enough cfg D m w p) : ∃ c, Backwards cfg D m T w (support cfg D m T w) c := by
  let S := support cfg D m T w
  obtain ⟨size, _, l₁, l₂⟩ := h
  rw [o.set] at size l₁ l₂
  rw [o.first] at l₁
  rw [o.second] at l₂
  have sz := (sizes cfg wf size).1
  have eq₂ : ∀ i ∈ parents S, mix (Vchan cfg D T) (β cfg D m w) i =
      (D.last.poly T.final).eval (D.nodes.z i) := by
    intro i hi
    obtain ⟨u, hu, rfl⟩ := mem_image.mp hi
    exact sub_eq_zero.mp ((in_support cfg D m T w u).mp hu).2
  obtain ⟨v, hv, ag⟩ := rebuild C.second D.nodes.iz (parents S) (lt_of_lt_of_le wf.d₂_lt sz)
    T.V (β cfg D m w) T.final eq₂ (l₂ ⟨_, C.second.degree T.final, fun i hi => (eq₂ i hi).symm⟩)
  have mid : ∀ i ∈ S, (D.line.poly v).eval (D.nodes.y i) = T.V i :=
    fun i hi => ag i (mem_product.mpr ⟨mem_image_of_mem _ hi, mem_univ _⟩)
  have eq₁ : ∀ i ∈ S, mix (U cfg D m T w) (α cfg D m w) i = (D.line.poly v).eval (D.nodes.y i) :=
    fun i hi => (sub_eq_zero.mp ((in_support cfg D m T w i).mp hi).1).trans (mid i hi).symm
  obtain ⟨c, hc, hg⟩ := rebuild C.first D.nodes.iy S (lt_of_lt_of_le wf.d₁_lt size)
    (Bword cfg D m T w) (α cfg D m w) v eq₁ (l₁ ⟨_, C.first.degree v, fun i hi => (eq₁ i hi).symm⟩)
  exact ⟨c, size, hg, by rw [hc]; exact mid, by rw [hc]; exact hv⟩

def mixPoly (g : Coeff K (cfg.cols - 1)) (v : Tuple cfg E) :=
  batch cfg g (fun j => (v j).map D.e)
def agreesOn (S : Finset (Line₁ I₂)) (v : Tuple cfg E) :=
  ∀ i ∈ children S, ∀ j, (v j).eval (D.b (D.t i)) = word cfg D T i j

theorem liftColumns (wf : cfg.WF) (C : Codes cfg D) (o : Oracles cfg D m T w p)
    (h : Enough cfg D m w p) {c} (b : Backwards cfg D m T w (support cfg D m T w) c) :
    ∃ v, listed cfg D T v ∧ agreesOn cfg D T (support cfg D m T w) v ∧
      mixPoly cfg D (γ cfg D m w) v = D.circle.poly c := by
  let S := children (support cfg D m T w)
  let W := fun j i => D.e (word cfg D T i j)
  let g := γ cfg D m w
  have sz : cfg.T₀ ≤ S.card := (sizes cfg wf b.size).2
  have fit : fits D.nodes.x cfg.dO S (Bword cfg D m T w) := ⟨_, C.first.upper c, b.agrees⟩
  have line := h.line
  rw [o.set] at line
  have all (j : Fin (cfg.cols - 1)) : fits D.nodes.x cfg.dO S (W (succ' cfg j)) := by
    rw [show W (succ' cfg j) = _ from (o.slope j).symm]
    exact line j (by rw [o.value]; exact fit) 1
  unfold fits at all
  choose f df hf using all
  have h0 : 0 < cfg.cols := wf.cols_gt
  have each (j : Col cfg) : fits D.nodes.x cfg.dO S (W j) := by
    by_cases hj : j.val = 0
    · have e : j = ⟨0, h0⟩ := Fin.ext hj
      subst e
      refine ⟨D.circle.poly c - ∑ j, Polynomial.C (g j) * f j,
        (natDegree_sub_le _ _).trans (max_le (C.first.upper _) ?_), ?_⟩
      · exact natDegree_sum_le_of_forall_le _ _ fun j _ => (natDegree_C_mul_le _ _).trans (df j)
      · intro i hi
        rw [eval_sub, b.agrees i hi, eval_finsetSum]
        simp only [eval_mul, eval_C, fun j => hf j i hi]
        unfold Bword
        rw [batch_split cfg h0]
        simp only [smul_eq_mul]
        exact add_sub_cancel_right _ _
    · have e : j = succ' cfg ⟨j.val - 1, by omega⟩ := Fin.ext (by simp only [succ']; omega)
      rw [e]
      exact ⟨_, df _, hf _⟩
  have col (j : Col cfg) : ∃ q : E[X], q.natDegree ≤ cfg.dO ∧
      ∀ i ∈ S, q.eval (D.b (D.t i)) = word cfg D T i j := by
    obtain ⟨q, dq, eq⟩ := each j
    obtain ⟨r, dr, _, hr⟩ := descent D.e (D.b ∘ D.t) (fun i => word cfg D T i j)
      (D.b.injective.comp (distinctNodes cfg D C)) (lt_of_lt_of_le wf.dO_lt sz) dq
      (fun i hi => by rw [Function.comp_apply, ← C.coord]; exact eq i hi)
    exact ⟨r, dr, hr⟩
  choose v dv hv using col
  have ag : agreesOn cfg D T (support cfg D m T w) v := fun i hi j => hv j i hi
  refine ⟨v, ⟨dv, S, sz, ag⟩, ag, uniqueOn D.nodes.x D.nodes.ix
    (lt_of_lt_of_le wf.dO_lt sz) ?_ (C.first.upper _) ?_⟩
  · unfold mixPoly batch
    exact natDegree_sum_le_of_forall_le _ _ fun j _ =>
      (natDegree_smul_le _ _).trans (natDegree_map_le.trans (dv j))
  · intro i hi
    rw [b.agrees i hi, C.coord]
    simp only [mixPoly, batch, Bword, eval_finsetSum, eval_smul, eval_map_apply,
      fun j => hv j i hi, smul_eq_mul]

#print axioms sizes
#print axioms covered
#print axioms safe_of_outside
#print axioms recover
#print axioms liftColumns

end StarkGen.IOP
