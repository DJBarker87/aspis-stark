import StarkGen.Bytecode.Fingerprint

/-! A saturated register carries no assertion. The induction retains an
actual polynomial on every unsaturated slice. -/
open Polynomial Finset
noncomputable section
namespace StarkGen.Bytecode

variable {E : Type} [Field E] {j : ℕ} {a b : Deg} {f g : E → E}

def Slice (d : ℕ) (f : E → E) : Prop :=
  ∃ p : E[X], p.natDegree ≤ d ∧ ∀ x, p.eval x = f x

def Bd (j : ℕ) (a : Deg) (f : E → E) : Prop := a j < 255 → Slice (a j) f

theorem Bd.const (c : E) : Bd j a (fun _ => c) :=
  fun _ => ⟨C c, by simp, fun _ => eval_C⟩

theorem Bd.mono (h : Bd j a f) (hab : a j ≤ b j) : Bd j b f := by
  intro hb
  obtain ⟨p, hp, he⟩ := h (hab.trans_lt hb)
  exact ⟨p, hp.trans hab, he⟩

theorem Bd.plus (hf : Bd j a f) (hg : Bd j a g) : Bd j a (fun x => f x + g x) := by
  intro h
  obtain ⟨p, hp, ep⟩ := hf h
  obtain ⟨q, hq, eq⟩ := hg h
  exact ⟨p + q, (natDegree_add_le _ _).trans (max_le hp hq), fun x => by rw [eval_add, ep, eq]⟩

theorem Bd.minus (hf : Bd j a f) (hg : Bd j a g) : Bd j a (fun x => f x - g x) := by
  intro h
  obtain ⟨p, hp, ep⟩ := hf h
  obtain ⟨q, hq, eq⟩ := hg h
  exact ⟨p - q, (natDegree_sub_le _ _).trans (max_le hp hq), fun x => by rw [eval_sub, ep, eq]⟩

theorem Bd.left (hf : Bd j a f) (b : Deg) : Bd j (dmax a b) f := hf.mono (le_max_left _ _)
theorem Bd.right (hg : Bd j b g) (a : Deg) : Bd j (dmax a b) g := hg.mono (le_max_right _ _)
theorem Bd.add (hf : Bd j a f) (hg : Bd j b g) : Bd j (dmax a b) (fun x => f x + g x) :=
  (hf.left b).plus (hg.right a)
theorem Bd.sub (hf : Bd j a f) (hg : Bd j b g) : Bd j (dmax a b) (fun x => f x - g x) :=
  (hf.left b).minus (hg.right a)

theorem Bd.mul (hf : Bd j a f) (hg : Bd j b g) : Bd j (dadd a b) (fun x => f x * g x) := by
  simp only [Bd, dadd]
  intro h
  obtain ⟨p, hp, ep⟩ := hf (by omega)
  obtain ⟨q, hq, eq⟩ := hg (by omega)
  exact ⟨p * q, natDegree_mul_le.trans (by omega), fun x => by rw [eval_mul, ep, eq]⟩

theorem Bd.scale (hf : Bd j a f) (c : E) : Bd j a (fun x => c * f x) := by
  intro h
  obtain ⟨p, hp, ep⟩ := hf h
  exact ⟨C c * p, (natDegree_C_mul_le _ _).trans hp, fun x => by rw [eval_mul, eval_C, ep]⟩

theorem Bd.times (hf : Bd j a f) (c : E) : Bd j a (fun x => f x * c) := by
  simpa only [mul_comm c] using hf.scale c

theorem Bd.pow (hf : Bd j a f) (k : ℕ) : Bd j (dscale a k) (fun x => f x ^ k) := by
  by_cases hk : k = 0
  · subst k; simp only [pow_zero]; exact Bd.const _
  simp only [Bd, dscale]
  intro h
  have ha := Nat.le_mul_of_pos_right (a j) (Nat.pos_of_ne_zero hk)
  obtain ⟨p, hp, ep⟩ := hf (by omega)
  refine ⟨p ^ k, (natDegree_pow_le).trans ?_, fun x => by rw [eval_pow, ep]⟩
  rw [Nat.mul_comm]
  exact (Nat.mul_le_mul_right k hp).trans (by omega)

theorem Bd.list {ι : Type} {l : List ι} {v : E → ι → E}
    (h : ∀ i ∈ l, Bd j a (fun x => v x i)) : Bd j a (fun x => (l.map (v x)).sum) := by
  induction l with
  | nil => simp only [List.map_nil, List.sum_nil]; exact Bd.const _
  | cons i l ih =>
    simp only [List.map_cons, List.sum_cons]
    exact (h i (by simp)).plus (ih fun k hk => h k (List.mem_cons_of_mem _ hk))

theorem Bd.sum {ι : Type} {s : Finset ι} {v : E → ι → E}
    (h : ∀ i ∈ s, Bd j a (fun x => v x i)) : Bd j a (fun x => ∑ i ∈ s, v x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [sum_empty]; exact Bd.const _
  | @insert i s hi ih =>
    simp only [sum_insert hi]
    exact (h i (mem_insert_self ..)).plus (ih fun k hk => h k (mem_insert_of_mem hk))

theorem Bd.prod {ι : Type} {s : Finset ι} {v : E → ι → E}
    (h : ∀ i ∈ s, Bd j a (fun x => v x i)) :
    Bd j (dscale a s.card) (fun x => ∏ i ∈ s, v x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [prod_empty]; exact Bd.const _
  | @insert i s hi ih =>
    simp only [prod_insert hi, card_insert_of_notMem hi]
    refine ((h i (mem_insert_self ..)).mul (ih fun k hk => h k (mem_insert_of_mem hk))).mono ?_
    simp only [dscale, dadd, Nat.mul_succ]
    omega

theorem le_dmaxL {l : List Deg} (h : a ∈ l) (j : ℕ) : a j ≤ dmaxL l j := by
  have base (l : List Deg) (v : Deg) : v j ≤ l.foldl dmax v j := by
    induction l generalizing v with
    | nil => exact le_rfl
    | cons x l ih => exact le_trans (le_max_left _ _) (ih (dmax v x))
  unfold dmaxL
  generalize dzero = v
  induction l generalizing v with
  | nil => cases h
  | cons x l ih =>
    rcases List.mem_cons.mp h with rfl | hx
    · exact le_trans (le_max_right _ _) (base l (dmax v _))
    · exact ih hx _

theorem Bd.pack {u v : E → E} (ξ : E) (hf : Bd j a f) (hg : Bd j a g)
    (hu : Bd j a u) (hv : Bd j a v) :
    Bd j a (fun x => pack4 ξ (f x) (g x) (u x) (v x)) :=
  ((hf.plus (hg.scale ξ)).plus (hu.scale (ξ ^ 2))).plus (hv.scale (ξ ^ 3))

end StarkGen.Bytecode
