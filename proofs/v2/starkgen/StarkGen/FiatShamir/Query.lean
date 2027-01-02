import StarkGen.AirModel
import P4.Draw

/-! The verifier visits consecutive words of each block. A repeated
candidate consumes a draw and leaves the output list unchanged. -/

open Finset V2.Sound V2.Sound.RO
open scoped Classical
noncomputable section
namespace StarkGen.FiatShamir

def byteOffset (n : ℕ) : Fin n × Fin 8 ≃ Fin (8*n) :=
  finProdFinEquiv.trans (finCongr (Nat.mul_comm n 8))

theorem byte_index {n : ℕ} (b : Fin n) (i : Fin 8) :
    (byteOffset n (b,i)).val = i.val + 8*b.val := rfl

def retain {I : Type} (acc : List I) (x : I) :=
  if x ∈ acc then acc else acc ++ [x]

def firstN {I : Type} (q : ℕ) : List I → List I → List I
  | [], acc => acc
  | x :: xs, acc => if acc.length = q then acc else firstN q xs (retain acc x)

theorem firstN_nodup {I : Type} (q : ℕ) (xs acc : List I) (h : acc.Nodup) :
    (firstN q xs acc).Nodup := by
  induction xs generalizing acc with
  | nil => exact h
  | cons x xs ih =>
    rw [firstN]
    split
    · exact h
    · apply ih
      unfold retain
      split
      · exact h
      · rename_i hx
        simpa [List.nodup_append, h] using (show ∀ a ∈ acc, a ≠ x from
          fun a ha e => hx (e ▸ ha))

theorem firstN_map {I J : Type} (f : I → J) (hf : Function.Injective f)
    (q : ℕ) (xs acc : List I) :
    firstN q (xs.map f) (acc.map f) = (firstN q xs acc).map f := by
  induction xs generalizing acc with
  | nil => rfl
  | cons x xs ih =>
    rw [List.map_cons, firstN, firstN, List.length_map]
    split
    · rfl
    · rw [← ih]
      have hx : f x ∈ acc.map f ↔ x ∈ acc := by simp [hf.eq_iff]
      by_cases h : x ∈ acc <;> simp [retain, hx, h]

section
variable {I : Type} [Fintype I] (cfg : Config)

def listed (s : OrderedSample cfg I) : List (IOP.Line₁ I) :=
  List.ofFn fun i => (IOP.order cfg s i).val

theorem listed_mem (s : OrderedSample cfg I) (x : IOP.Line₁ I) :
    x ∈ listed cfg s ↔ x ∈ s.1.val := by
  rw [listed, List.mem_ofFn]
  constructor
  · rintro ⟨i, rfl⟩
    exact (IOP.order cfg s i).property
  · intro h
    obtain ⟨i,hi⟩ := (IOP.order cfg s).surjective ⟨x,h⟩
    exact ⟨i,congrArg Subtype.val hi⟩

theorem listed_injective : Function.Injective (listed (I := I) cfg) := by
  rintro ⟨s,p⟩ ⟨t,r⟩ he
  have h : s = t := Subtype.ext (Finset.ext fun x =>
    (listed_mem cfg (s,p) x).symm.trans (he ▸ listed_mem cfg (t,r) x))
  subst t
  have eq := List.ofFn_injective he
  congr 1
  ext i
  exact congrArg Fin.val ((IOP.enumSet cfg s).injective (Subtype.ext (congrFun eq i)))

theorem listed_exists (xs : List (IOP.Line₁ I)) (hn : xs.Nodup) (hl : xs.length = cfg.q) :
    ∃ s : OrderedSample cfg I, listed cfg s = xs := by
  let s : Sample cfg I := ⟨xs.toFinset, mem_powersetCard.mpr
    ⟨subset_univ _, (List.toFinset_card_of_nodup hn).trans hl⟩⟩
  let f : Fin xs.length → ↥s.val := fun i =>
    ⟨xs.get i, List.mem_toFinset.mpr (List.get_mem _ _)⟩
  have bij : Function.Bijective f := by
    constructor
    · intro i j e
      exact (List.nodup_iff_injective_get.mp hn) (congrArg Subtype.val e)
    · intro x
      obtain ⟨i,he⟩ := List.mem_iff_get.mp (List.mem_toFinset.mp x.property)
      exact ⟨i,Subtype.ext he⟩
  let e := (finCongr hl.symm).trans (Equiv.ofBijective f bij)
  refine ⟨(s,e.trans (IOP.enumSet cfg s).symm), ?_⟩
  apply List.ext_getElem
  · simp [listed,hl]
  intro i hi h
  simp only [listed, List.getElem_ofFn, IOP.order, Equiv.trans_apply,
    Equiv.apply_symm_apply]
  rfl

theorem move_order (s t : OrderedSample cfg I) :
    ∃ e : Equiv.Perm (IOP.Line₁ I), (listed cfg s).map e = listed cfg t := by
  let a := (IOP.order cfg s).symm.trans (IOP.order cfg t)
  let b : {x // x ∉ s.1.val} ≃ {x // x ∉ t.1.val} := Fintype.equivOfCardEq (by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_compl, Fintype.card_coe,
      Fintype.card_coe, (mem_powersetCard.mp s.1.property).2, (mem_powersetCard.mp t.1.property).2])
  refine ⟨Equiv.subtypeCongr a b, ?_⟩
  rw [listed, listed, List.map_ofFn]
  apply congrArg List.ofFn
  funext i
  let x := IOP.order cfg s i
  have he : Equiv.subtypeCongr a b x.val = (a x).val := by
    simp [Equiv.subtypeCongr, x.property]
  refine he.trans ?_
  simp [a, x]

def chooseOrdered (draws : ℕ) {total : ℕ} (x : Fin total → IOP.Line₁ I) :
    Option (OrderedSample cfg I) :=
  if h : ∃ s, listed cfg s = firstN cfg.q ((List.ofFn x).take draws) [] then some h.choose else none

theorem scan_eventN {total draws : ℕ} (x : Fin total → IOP.Line₁ I) (s : OrderedSample cfg I) :
    chooseOrdered cfg draws x = some s ↔
      firstN cfg.q ((List.ofFn x).take draws) [] = listed cfg s := by
  unfold chooseOrdered
  split
  · rename_i h
    rw [Option.some.injEq, ← (listed_injective cfg).eq_iff, h.choose_spec]
  · rename_i h
    exact iff_of_false (by simp) (fun e => h ⟨s,e.symm⟩)

theorem scan_complete {total draws : ℕ} (x : Fin total → IOP.Line₁ I) :
    (∃ s, chooseOrdered cfg draws x = some s) ↔
      (firstN cfg.q ((List.ofFn x).take draws) []).length = cfg.q := by
  simp only [scan_eventN]
  constructor
  · rintro ⟨s,h⟩
    rw [h, listed, List.length_ofFn]
  · intro h
    obtain ⟨s,hs⟩ := listed_exists cfg _ (firstN_nodup _ _ _ List.nodup_nil) h
    exact ⟨s,hs.symm⟩

attribute [-instance] Fintype.decidablePiFintype in
theorem scan_densityN [Nonempty I] [Nonempty (Sample cfg I)] (total draws : ℕ) :
    Density (chooseOrdered (I := I) cfg draws (total := total)) 1 := by
  intro s
  let set := fun t : OrderedSample cfg I =>
    event fun x : Fin total → IOP.Line₁ I => chooseOrdered cfg draws x = some t
  have equal (t : OrderedSample cfg I) : (set s).card = (set t).card := by
    obtain ⟨e, he⟩ := move_order cfg s t
    apply card_equiv (Equiv.arrowCongr (Equiv.refl (Fin total)) e)
    intro x
    simp only [set, occurs, scan_eventN]
    change _ ↔ firstN cfg.q ((List.ofFn (e ∘ x)).take draws) [] = listed cfg t
    rw [← List.map_ofFn, ← List.map_take, ← he,
      show ([] : List (IOP.Line₁ I)) = [].map e from rfl, firstN_map e e.injective]
    exact (List.map_injective_iff.mpr e.injective).eq_iff.symm
  have count : Fintype.card (OrderedSample cfg I) * (set s).card ≤
      Fintype.card (Fin total → IOP.Line₁ I) := by
    have dis : (↑(univ : Finset (OrderedSample cfg I)) : Set _).PairwiseDisjoint set := by
      intro u _ v _ ne
      refine disjoint_left.mpr fun x h g => ?_
      simp only [set, occurs] at h g
      exact ne (Option.some.inj (h.symm.trans g))
    have le := card_le_univ (univ.biUnion set)
    rw [card_biUnion dis] at le
    simpa only [← equal, sum_const, card_univ, smul_eq_mul] using le
  rw [prob, div_le_div_iff₀ (by positivity) (by positivity), one_mul, mul_comm]
  exact_mod_cast count

end

#print axioms listed_exists
#print axioms scan_eventN
#print axioms scan_complete
#print axioms scan_densityN
end StarkGen.FiatShamir
