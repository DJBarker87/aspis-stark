import StarkGen.Bytecode.SeededExpansion

/-! The three original 1,024-row PREFIX examples have no ordinary
helpers. prefix.rs::prove writes free base cells by column, then D,
then U and V after constructing C1. The fixed tape reserves all 256
counter words for each cell, including the unused suffix. -/
noncomputable section
namespace StarkGen.Zk.Prefix.Seeded
open Bytecode V2.ZK V2.ZK.Hybrid
open V2.Sound (M F)
open V2.Sound.RO (Digest radix reduce)
open scoped Classical V2.Sound.Concrete

def number (b : ℕ) := b * 511 + 3072

def location {b : ℕ} (hb : b ≤ 253) (i : Fin (number b)) : Cell :=
  if h : i.val < b*511 then
    (⟨i.val / 511, by omega⟩, ⟨513 + i.val % 511, by omega⟩)
  else
    let k := i.val - b*511
    (⟨if k < 1024 then b+2 else b+(k-1024)/1024, by
       have := i.isLt; unfold number at this; split <;> omega⟩, ⟨k % 1024, by omega⟩)

theorem location_inj {b : ℕ} (hb : b ≤ 253) : Function.Injective (location hb) := by
  intro i j he
  have hi := i.isLt
  have hj := j.isLt
  unfold number at hi hj
  unfold location at he
  split at he <;> split at he <;>
    simp only [Prod.mk.injEq,Fin.mk.injEq] at he <;> apply Fin.ext <;>
    (try split_ifs at he) <;> omega

/-- A leaf slot covers every index, including the salted folded padding.
The suffix supplies independent coins for the circuit program. -/
def schedule {b l : ℕ} (hb : b ≤ 253) (hl : l ≤ 2^32) (extra : ℕ) :
    Schedule (number b * 256 + 3*l + extra) where
  slot i :=
    if h : i.val < number b * 256 then
      some (.inl (location hb ⟨i.val / 256, by omega⟩, ⟨i.val % 256, by omega⟩))
    else if u : i.val < number b * 256 + 3*l then
      let t := (finProdFinEquiv (m := 3) (n := l)).symm
        ⟨i.val-number b * 256, by omega⟩
      some (.inr (t.1, ⟨t.2.val, lt_of_lt_of_le t.2.isLt hl⟩))
    else none
  unique i j r hi hj := by
    split at hi <;> [skip; split at hi <;> [skip; cases hi]]
    all_goals split at hj <;> [skip; split at hj <;> [skip; cases hj]]
    all_goals
      have eq := Option.some.inj (hi.trans hj.symm)
      try exact (Sum.inl_ne_inr eq).elim
      try exact (Sum.inl_ne_inr eq.symm).elim
    all_goals
      simp only [Sum.inl.injEq,Sum.inr.injEq,Prod.mk.injEq,
        Fin.mk.injEq, (location_inj hb).eq_iff] at eq
    · apply Fin.ext; omega
    · have same : ∀ x y : Tree × Fin l, x.1 = y.1 → x.2.val = y.2.val → x = y :=
        fun _ _ a b => Prod.ext a (Fin.ext b)
      have e := finProdFinEquiv.symm.injective (same _ _ eq.1 eq.2)
      have := congrArg Fin.val e
      dsimp at this
      apply Fin.ext; omega

#print axioms schedule
#print axioms location_inj
end StarkGen.Zk.Prefix.Seeded
