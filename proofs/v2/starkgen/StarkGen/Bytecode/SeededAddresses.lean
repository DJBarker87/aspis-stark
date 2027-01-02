import StarkGen.Bytecode.SeededGeneral
import Mathlib.Data.Finset.Sort

/-! The PREFIX write order puts D between the free base rows and C2.
An extension address uses its actual column byte, including for D. -/
noncomputable section
namespace StarkGen.Zk.Prefix.Seeded
open Bytecode V2.ZK V2.ZK.Hybrid
open V2.Sound (M F)
open V2.Sound.RO (Digest radix)
open scoped Classical V2.Sound.Concrete

namespace Layouts
variable {d : Description}
local notation "cfg" => cfgOf d

def basePair (p : BIndex d) := (p.1.val,p.2.val)

def extPair : EIndex d → ℕ × IOP.Row cfg
  | .inl r => ((cfg).cols-1,r)
  | .inr (.inl (i,r)) => ((cfg).base+i.val,r.val)
  | .inr (.inr (.inl r)) => ((cfg).cols-3,r)
  | .inr (.inr (.inr r)) => ((cfg).cols-2,r)

variable (reg : Registered d) (hm : d.masked = true)
  (small : (cfgOf d).cols ≤ 256) (dim : 4 ≤ (cfgOf d).n)
  (rows : 2^(cfgOf d).n ≤ 2^32)

theorem base_inj : Function.Injective (basePair (d := d)) := by
  intro i j e
  exact Prod.ext (Fin.ext (congrArg Prod.fst e)) (Subtype.ext (congrArg Prod.snd e))

include reg hm in
theorem ext_inj : Function.Injective (extPair (d := d)) := by
  have h := (reserved reg hm).1
  rintro (r|⟨i,u⟩|r|r) (t|⟨j,v⟩|t|t) e <;>
    simp only [extPair,Prod.mk.injEq] at e
  all_goals try have hi : i.val < (cfg).cols-(cfg).base-3 := i.isLt
  all_goals try have hj : j.val < (cfg).cols-(cfg).base-3 := j.isLt
  all_goals try omega
  all_goals simp only [Sum.inr.injEq,Sum.inl.injEq,Prod.mk.injEq]
  all_goals first | exact e.2 | exact ⟨Fin.ext (Nat.add_left_cancel e.1),Subtype.ext e.2⟩

include reg hm in
theorem ext_range (i : EIndex d) :
    (cfg).base ≤ (extPair i).1 ∧ (extPair i).1 < (cfg).cols := by
  have h := (reserved reg hm).1
  rcases i with r|⟨j,r⟩|r|r <;> simp only [extPair]
  all_goals try have hj : j.val < (cfg).cols-(cfg).base-3 := j.isLt
  all_goals omega

def orderBy {A : Type} [Fintype A] (f : A → ℕ) (inj : Function.Injective f) :
    A ≃ Fin (Fintype.card A) :=
  let _ := LinearOrder.lift' f inj
  (Fintype.orderIsoFinOfCardEq A rfl).symm.toEquiv

def code (p : ℕ × IOP.Row cfg) := p.1 * 2^32 + rowIdx p.2
include dim rows in
theorem code_inj : Function.Injective (code (d := d)) := by
  intro i j e
  have hi := lt_of_lt_of_le (row_lt dim i.2) rows
  have hj := lt_of_lt_of_le (row_lt dim j.2) rows
  unfold code at e
  apply Prod.ext (by omega)
  have eq : rowIdx i.2 = rowIdx j.2 := by omega
  exact (row_inverse i.2).symm.trans ((congrArg rowOf eq).trans (row_inverse j.2))

def shift (p : ℕ × IOP.Row cfg) :=
  (if p.1 = (cfg).cols-1 then 0 else p.1+1,p.2)

theorem shift_inj : Function.Injective (shift (d := d)) := by
  intro i j e
  simp only [shift,Prod.mk.injEq] at e
  refine Prod.ext ?_ e.2
  have a := e.1
  split_ifs at a <;> omega

def ordered : Indexing d :=
  ⟨orderBy (code (d := d) ∘ basePair) ((code_inj dim rows).comp base_inj),
   orderBy (code (d := d) ∘ shift (d := d) ∘ extPair)
     ((code_inj dim rows).comp (shift_inj.comp (ext_inj reg hm)))⟩

def pair : BIndex d ⊕ EIndex d → ℕ × IOP.Row cfg := Sum.elim basePair extPair

include reg hm in
theorem pair_inj : Function.Injective (pair (d := d)) := by
  rintro (i|i) (j|j) e
  · exact congrArg Sum.inl (base_inj e)
  · exact (not_le_of_gt i.1.isLt (show (cfg).base ≤ (basePair i).1 by
      rw [show basePair i = extPair j from e]; exact (ext_range reg hm j).1)).elim
  · exact (not_le_of_gt j.1.isLt (show (cfg).base ≤ (basePair j).1 by
      rw [show basePair j = extPair i from e.symm]; exact (ext_range reg hm i).1)).elim
  · exact congrArg Sum.inr (ext_inj reg hm e)

def address (u : BIndex d ⊕ EIndex d) : Cell :=
  (⟨(pair u).1,by
    have := (reserved reg hm).1
    have bound := small
    rcases u with i|i
    · exact lt_of_lt_of_le i.1.isLt (by omega)
    · exact lt_of_lt_of_le (ext_range reg hm i).2 bound⟩,
    ⟨rowIdx (pair u).2,lt_of_lt_of_le (row_lt dim _) rows⟩)

theorem address_inj : Function.Injective (address reg hm small dim rows) := by
  intro i j e
  have a := congrArg (fun p : Cell => p.1.val) e
  have b : rowIdx (pair i).2 = rowIdx (pair j).2 := congrArg (fun p : Cell => p.2.val) e
  exact pair_inj reg hm (Prod.ext a ((row_inverse _).symm.trans
    ((congrArg rowOf b).trans (row_inverse _))))

def positions (ix : Indexing d) : Fin (cells d) ≃ BIndex d ⊕ EIndex d :=
  (finCongr (count reg hm)).trans (finSumFinEquiv.symm.trans (Equiv.sumCongr ix.base.symm ix.ext.symm))

def schedule {c l : ℕ} (loc : Fin c ↪ Cell) (hl : l ≤ 2^32) (extra : ℕ) :
    Schedule (c * 256 + 3*l + extra) where
  slot i :=
    if h : i.val < c * 256 then
      some (.inl (loc ⟨i.val / 256, by omega⟩, ⟨i.val % 256, by omega⟩))
    else if u : i.val < c * 256 + 3*l then
      let t := (finProdFinEquiv (m := 3) (n := l)).symm
        ⟨i.val-c * 256, by omega⟩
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
        Fin.mk.injEq, loc.injective.eq_iff] at eq
    · apply Fin.ext; omega
    · have same : ∀ x y : Tree × Fin l, x.1 = y.1 → x.2.val = y.2.val → x = y :=
        fun _ _ a b => Prod.ext a (Fin.ext b)
      have e := finProdFinEquiv.symm.injective (same _ _ eq.1 eq.2)
      have := congrArg Fin.val e
      dsimp at this
      apply Fin.ext; omega


def writes {l : ℕ} (hl : l ≤ 2^32) (extra : ℕ) :=
  let ix := ordered reg hm dim rows
  let f := (positions reg hm ix).toEmbedding
  let g : BIndex d ⊕ EIndex d ↪ Cell := ⟨_,address_inj reg hm small dim rows⟩
  schedule (d := d) (f.trans g) hl extra

#print axioms ordered
#print axioms address_inj
#print axioms writes
end Layouts
end StarkGen.Zk.Prefix.Seeded
