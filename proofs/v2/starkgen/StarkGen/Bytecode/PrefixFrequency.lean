import StarkGen.Bytecode.PrefixCount
import P4.Blocks

/-! Exact counts with biased multiplier coordinates. The independent
rank stream may be restricted to accepted OOD and query draws. -/
noncomputable section
namespace StarkGen.Zk.Prefix
open Bytecode Finset
open V2.Sound (M F)
open V2.Sound.RO (reduce Digest radix)
open scoped Classical V2.Sound.Concrete

def frequency {X Y : Type} [Fintype X] (g : X → Y) (y : Y) :=
  count (fun x => g x = y)

theorem group_count {X Y : Type} [Fintype X] [Fintype Y] (g : X → Y) (p : Y → Prop) :
    count (fun x => p (g x)) = ∑ y, if p y then frequency g y else 0 := by
  unfold count
  rw [card_filter, ← sum_fiberwise_of_maps_to (g := g) (t := univ) (fun _ _ => mem_univ _)]
  apply sum_congr rfl
  intro y _
  rw [sum_congr rfl (g := fun _ => if p y then 1 else 0)
    (fun x hx => by simp only [(mem_filter.mp hx).2]),sum_const]
  by_cases h : p y <;> simp [h,frequency,count]

theorem pair_frequency {X Y : Type} [Fintype X] (g : X → Y) (y : Y × Y) :
    frequency (Prod.map g g) y = frequency g y.1 * frequency g y.2 := by
  rw [frequency,frequency,frequency,← count_joint]
  simp only [Prod.map,Prod.ext_iff]

def multiplicity {K : Type} {f : ℕ} (e : Fin f ≃ K) (x : K) :=
  radix / f + if (e.symm x).val < radix % f then 1 else 0

theorem reduce_frequency {K : Type} {f : ℕ} [NeZero f] (e : Fin f ≃ K) (x : K) :
    frequency (reduce e) x = multiplicity e x := by
  let i := e.symm x
  have split : radix / f * f + radix % f = radix := by rw [Nat.mul_comm,Nat.div_add_mod]
  let a : Fin (radix / f) × Fin f ⊕ Fin (radix % f) ≃ Digest :=
    (Equiv.sumCongr finProdFinEquiv (Equiv.refl _)).trans
      (finSumFinEquiv.trans (finCongr split))
  have low (j : Fin (radix / f) × Fin f) : reduce e (a (.inl j)) = x ↔ j.2 = i := by
    have val : (a (.inl j)).val = j.2.val + f * j.1.val := rfl
    rw [reduce,← e.eq_symm_apply,Fin.ext_iff]
    simp [val,Nat.mod_eq_of_lt j.2.isLt,i,Fin.ext_iff]
  have high (j : Fin (radix % f)) : reduce e (a (.inr j)) = x ↔ j.val = i.val := by
    have val : (a (.inr j)).val = radix / f * f + j.val := rfl
    rw [reduce,← e.eq_symm_apply,Fin.ext_iff]
    simp [val,Nat.mod_eq_of_lt (j.isLt.trans (Nat.mod_lt _ (NeZero.pos f))),i]
  unfold frequency count
  rw [card_filter, ← a.sum_comp (fun y => if reduce e y = x then (1 : ℕ) else 0),
    Fintype.sum_sum_type,Fintype.sum_prod_type]
  simp only [low,high,sum_ite_eq',mem_univ,ite_true,sum_const,card_univ,Fintype.card_fin,
    smul_eq_mul,mul_one]
  unfold multiplicity
  change _ = _ + if i.val < _ then _ else _
  by_cases h : i.val < radix % f
  · simp only [ite_eq_left h,show ∀ j : Fin (radix % f), j.val = i.val ↔ j = ⟨i.val,h⟩ from
      fun _ => ⟨fun a => Fin.ext a,fun a => congrArg Fin.val a⟩,sum_ite_eq',mem_univ,ite_true]
  · simp [h,show ∀ j : Fin (radix % f), j.val ≠ i.val from fun j => ne_of_lt
      (lt_of_lt_of_le j.isLt (le_of_not_gt h))]

abbrev Blocks4 := (Digest × Digest) × (Digest × Digest)

def multipliers {f : ℕ} [NeZero f] (e : Fin f ≃ F) : Blocks4 → UV :=
  let pair := Prod.map (reduce e) (reduce e)
  Prod.map pair pair

theorem weighted_guard_count {d : Description} {Ω A : Type} [Fintype Ω] [Fintype A]
    (reg : Registered d) (read : Ω → A) (draw : A → Draw (cfgOf d) M F)
    {f : ℕ} [NeZero f] (e : Fin f ≃ F) :
    count (fun x : Ω × Blocks4 => ¬ guard reg { draw (read x.1) with uv := multipliers e x.2 }) =
      Fintype.card Ω * radix^4 -
        (∑ a, if rankTest reg (draw a) then frequency read a else 0) *
        (∑ u : UV, if basisTest u then
          (multiplicity e u.1.1 * multiplicity e u.1.2) *
          (multiplicity e u.2.1 * multiplicity e u.2.2) else 0) := by
  rw [guard_count reg (fun x => draw (read x)) (multipliers e),
    group_count read (fun a => rankTest reg (draw a)),group_count (multipliers e) basisTest]
  have card : Fintype.card Blocks4 = radix^4 := by
    simp only [Blocks4,Digest,Fintype.card_prod,Fintype.card_fin]
    ring
  simp only [card,multipliers,pair_frequency,reduce_frequency]

#print axioms group_count
#print axioms reduce_frequency
#print axioms weighted_guard_count
end StarkGen.Zk.Prefix
