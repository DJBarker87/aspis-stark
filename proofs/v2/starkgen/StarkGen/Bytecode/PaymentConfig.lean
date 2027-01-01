import StarkGen.Bytecode.PaymentData
import StarkGen.Bytecode.Pairs

/-! Payment configuration and the correspondence between producer order
and the NK tag order. The three exception caps affect the bound alone. -/
namespace StarkGen.Bytecode.Payment

open V2.Sound
abbrev nkShape : Config := { v2 with links := 139 }

private theorem ceiling (a b q : ℕ) (h : q*b ≤ a+b-1) (k : a+b-1 < (q+1)*b) :
    ceilDiv a b = q := Nat.div_eq_of_lt_le h k

private theorem threshold : leastThreshold (121*1024*8388608) = 101951 := by
  have h : (121*1024*8388608+99)/100 = 10393820857 := by omega
  have e : Nat.sqrt 10393820857 = 101950 :=
    (Nat.eq_sqrt.mpr ⟨by omega, by omega⟩).symm
  unfold leastThreshold
  simp only [h,e,ite_eq_right (show 101950 * 101950 ≠ 10393820857 by omega)]

/-- NKConfig.nk has these sizes. Rust ok128::derive computes tighter caps
than the values from Sound.Query used in the hand model. -/
theorem payment_config : cfgOf payment_description =
    { nkShape with K₀ := 30488541178539, K₁ := 22956078063841, K₂ := 5807341176865 } := by
  have k₀ := ceiling (1331*8388608^2) (3*1024) 30488541178539 (by omega) (by omega)
  have k₁ := ceiling (1331*3*2097152^2) (3*255) 22956078063841 (by omega) (by omega)
  have k₂ := ceiling (1331*3*524288^2) (3*63) 5807341176865 (by omega) (by omega)
  have l : 8388608 * (101951 - 1024) / (101951^2 - 8388608 * 1024) = 469 := by
    apply Nat.div_eq_of_lt_le <;> omega
  have h₀ : 2^(shape.n + proto.logBlowup) = 8388608 := by change 2^23 = _; omega
  have h : 2^shape.n = 1024 := by change 2^10 = _; omega
  have ht := ceiling 101951 16 6372 (by omega) (by omega)
  simp only [cfgOf,configOf,payment_description,h,h₀,threshold,ht,l,k₀,k₁,k₂,
    show 8388608 / 4 = 2097152 by omega, show 2097152 / 4 = 524288 by omega,
    show 1024 / 4 - 1 = 255 by omega, show 1024 / 16 - 1 = 63 by omega]
  rfl

private def bounded (es : List Entry) := es.all (fun e => decide (e.tagDelta < 139)) = true
private theorem join {xs ys} (h : bounded xs) (k : bounded ys) : bounded (xs ++ ys) := by
  unfold bounded at *
  rw [List.all_append,h,k]; rfl

private theorem allTags : bounded (theTable payment_description).entries := by
  change bounded (entries0 ++ entries1 ++ entries2 ++ entries3 ++ entries4 ++ entries5 ++ entries6 ++ entries7 ++ entries8 ++ entries9 ++ entries10 ++ entries11 ++ entries12 ++ entries13 ++ entries14 ++ entries15 ++ entries16 ++ entries17)
  repeat' apply join
  all_goals exact Eq.refl true

open scoped Classical
private def linkIndex (i : Fin 139) := (pairEntry payment_description (c := cfgOf payment_description) i).tagDelta

private theorem tag_bound (h : Registered payment_description) (i : Fin 139) : linkIndex i < 139 := by
  have p := pair_data h.1 h.2.1 (by change 1 ≠ 0; omega)
  have he := List.mem_toFinset.mp (Finset.mem_filter.mp (producer_mem p i)).1
  exact of_decide_eq_true (List.all_eq_true.mp allTags _ he)

/-- Reindex the declared link set by the tag offset used by nkmodel/Base.tagNK. -/
noncomputable def linkOrder (h : Registered payment_description) : Fin 139 ≃ Fin 139 :=
  let f := fun i => (⟨linkIndex i,tag_bound h i⟩ : Fin 139)
  Equiv.ofBijective f (Finite.injective_iff_bijective.mp (by
    intro i j he
    exact tag_inj (pair_data h.1 h.2.1 (by change 1 ≠ 0; omega)) (congrArg Fin.val he)))

theorem first_link (h : Registered payment_description) : (linkOrder h 0).val = 15 := by
  change linkIndex 0 = 15
  rfl

#print axioms payment_config
#print axioms linkOrder
#print axioms first_link
end StarkGen.Bytecode.Payment
