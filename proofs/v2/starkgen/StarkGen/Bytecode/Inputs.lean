import StarkGen.Bytecode.Degree

open Polynomial Finset
noncomputable section
namespace StarkGen.Bytecode
variable {E : Type} [Field E] {n : ℕ} {f g : E → E}

theorem Slice.const (c : E) : Slice n (fun _ => c) :=
  ⟨C c, by simp, fun _ => eval_C⟩

theorem Slice.mono {m : ℕ} (h : Slice n f) (hm : n ≤ m) : Slice m f := by
  obtain ⟨p, hp, ep⟩ := h
  exact ⟨p, hp.trans hm, ep⟩

theorem Slice.mul {m : ℕ} (hf : Slice n f) (hg : Slice m g) : Slice (n+m) (fun t => f t * g t) := by
  obtain ⟨p, hp, ep⟩ := hf
  obtain ⟨q, hq, eq⟩ := hg
  exact ⟨p*q, natDegree_mul_le.trans (Nat.add_le_add hp hq), fun t => by rw [eval_mul, ep, eq]⟩

theorem Slice.add (hf : Slice n f) (hg : Slice n g) : Slice n (fun t => f t + g t) := by
  obtain ⟨p, hp, ep⟩ := hf
  obtain ⟨q, hq, eq⟩ := hg
  exact ⟨p+q, (natDegree_add_le _ _).trans (max_le hp hq), fun t => by rw [eval_add, ep, eq]⟩

theorem Slice.sub (hf : Slice n f) (hg : Slice n g) : Slice n (fun t => f t - g t) := by
  obtain ⟨p, hp, ep⟩ := hf
  obtain ⟨q, hq, eq⟩ := hg
  exact ⟨p-q, (natDegree_sub_le _ _).trans (max_le hp hq), fun t => by rw [eval_sub, ep, eq]⟩

theorem Slice.pick (h : Slice n f) (b : Bool) : Slice n (fun t => Bytecode.pick b (f t)) := by
  cases b
  · exact (Slice.const 1).sub h
  · exact h

theorem Slice.prod {ι : Type} (s : Finset ι) (w : ι → ℕ) {v : E → ι → E}
    (hv : ∀ i, Slice (w i) (fun t => v t i)) (hw : ∑ i ∈ s, w i ≤ n) :
    Slice n (fun t => ∏ i ∈ s, v t i) := by
  choose p hp ep using hv
  exact ⟨∏ i ∈ s, p i, (natDegree_prod_le s p).trans ((sum_le_sum fun i _ => hp i).trans hw),
    fun t => by rw [eval_prod]; exact prod_congr rfl fun i _ => ep i t⟩

theorem point_degree (r : Fin n → E) (i k : Fin n) :
    Slice (if i = k then 1 else 0) (fun t => Function.update r i t k) := by
  by_cases he : i = k
  · subst k; simp only [ite_true, Function.update_self]; exact ⟨X, by simp, fun _ => eval_X⟩
  · simp only [Function.update_of_ne (Ne.symm he)]
    exact Slice.const _

theorem open_degree (r : Fin n → E) (i : Fin n) (o : Opening) (k : ℕ) :
    Slice (openingDeg n o i.val) (fun t => eqAt n (openPt n o (Function.update r i t)) k) := by
  cases o with
  | identity =>
    refine Slice.prod _ (fun j => if i = j then 1 else 0) (fun j => (point_degree r i j).pick _) ?_
    simp [openingDeg, i.isLt]
  | xor m =>
    refine Slice.prod _ (fun j => if i = j then 1 else 0) (fun j => Slice.pick ?_ _) ?_
    · cases h : m.testBit (n - 1 - j.val) <;> simp only [openPt, h, Bool.false_eq_true, ite_false, ite_true]
      · exact point_degree r i j
      · exact (Slice.const _).sub (point_degree r i j)
    · simp [openingDeg, i.isLt]
  | successor =>
    refine Slice.prod _ (fun j : Fin n => if j ≤ i then 1 else 0) (fun j => Slice.pick ?_ _) ?_
    · let a := fun t => Function.update r i t j
      let c := fun t => ∏ k : Fin n, if j < k then Function.update r i t k else 1
      have hc : Slice (if j < i then 1 else 0) c := by
        refine Slice.prod _ (fun k => if i = k then (if j < i then 1 else 0) else 0) ?_ (by simp)
        intro k
        by_cases hj : j < k
        · simp only [hj, ite_true]
          refine (point_degree r i k).mono ?_
          split_ifs <;> omega
        · simp only [hj, ite_false]; exact Slice.const _
      have ha : Slice (if i = j then 1 else 0) a := point_degree r i j
      have hmul := ((Slice.const (n := 0) (2:E)).mul ha).mul hc
      exact ((ha.mono (by split_ifs <;> omega)).add (hc.mono (by split_ifs <;> omega))).sub
        (hmul.mono (by split_ifs <;> omega))
    · rw [← sum_filter]
      rw [show univ.filter (fun j => j ≤ i) = Iic i by ext; simp]
      simp [openingDeg, i.isLt, Fin.card_Iic]

variable {d : Description}

def inputs (pub : ℕ → E) (bit : ℕ → Bool) (ξ : E) (ch : ℕ → E)
    (tr : IOP.Trace (cfgOf d) E) (r : Fin d.shape.n → E) (i : Fin d.shape.n) (t : E) :=
  termEnv pub bit ξ d.shape.n ch (Function.update r i t) (claimsOf d tr (Function.update r i t))

theorem claim_degree (tr : IOP.Trace (cfgOf d) E) (r : Fin d.shape.n → E) (i : Fin d.shape.n)
    (o col : ℕ) : Bd i.val (openingDeg d.shape.n (d.openingAt o))
      (fun t => claimsOf d tr (Function.update r i t) o col) := by
  simp only [claimsOf, claimAt]
  split
  · split
    · exact Bd.sum fun k _ => (Bd.scale (j := i.val) (a := openingDeg d.shape.n (d.openingAt o))
        (f := fun t => openW (c := cfgOf d) (d.openingAt o) (Function.update r i t) k)
        (fun _ => open_degree r i _ _) _)
    · exact Bd.const _
  · exact Bd.const _

theorem selector_degree (r : Fin n → E) (i : Fin n) (first len k : ℕ) :
    Slice (if first ≤ i.val ∧ i.val < first + len then 1 else 0)
      (fun t => selprodAt (fun j => if h : j < n then Function.update r i t ⟨j,h⟩ else 0) first len k) := by
  refine Slice.prod _ (fun j : ℕ => if j = i.val - first then
      (if first ≤ i.val then 1 else 0) else 0) (fun j => Slice.pick ?_ _) ?_
  · by_cases hj : first + j < n <;> simp only [hj, dite_true, dite_false]
    · refine (point_degree r i ⟨first+j,hj⟩).mono ?_
      simp only [Fin.ext_iff]
      split_ifs <;> omega
    · exact Slice.const _
  · simp only [sum_ite_eq', mem_range]; split_ifs <;> omega

#print axioms open_degree
end StarkGen.Bytecode
