import StarkGen.Bytecode.Activity
import StarkGen.Bytecode.Balance
import StarkGen.Bytecode.Total

open Finset Polynomial
open scoped Classical
noncomputable section
namespace StarkGen.Bytecode
variable {d : Description} {E : Type} [Field E]

structure Observed (d : Description) (e : Env E) (t : IOP.BaseTrace (cfgOf d) E)
    (r : IOP.Row (cfgOf d)) (z hi lo : ℕ → E) (act : E) : Prop where
  row : ∀ u ∈ (theTable d).entries, hi u.block * lo u.lo = if location d u = r then 1 else 0
  window : ∀ u ∈ (theTable d).entries, location d u = r → ∀ a,
    ((theTable d).tagBase : E) + (u.tagDelta : E) + windowValue (theTable d) z u.window a =
      (fingerprint d t u).eval a
  active : ∀ u ∈ (theTable d).entries, location d u = r → act = 1

theorem side_cell (p : PairData d) (k : ℕ) (r : IOP.Row (cfgOf d))
    (f g : Entry → E) (he : ∀ u ∈ (theTable d).entries, f u = if location d u = r then g u else 0) :
    sideV (theTable d) f k = ∑ u ∈ cell d r k, g u := by
  rw [sideV,← List.sum_toFinset _ ((entries_nd p.valid).filter _),cell,← filter_filter,
    sum_filter]
  rw [List.toFinset_filter]
  refine sum_congr rfl fun u hu => he _ (List.mem_toFinset.mp (mem_filter.mp hu).1)

theorem cell_balance (hv : validOk d = true) (p : PairData d)
    {e : Env E} {t : IOP.BaseTrace (cfgOf d) E} {r : IOP.Row (cfgOf d)}
    {z hi lo : ℕ → E} {act : E} (o : Observed d e t r z hi lo act)
    (a : E × E) (h : ((layoutOf d e.bit t).guard a.1).eval a.2 ≠ 0) (k : ℕ) :
    let v := sideV (theTable d) (entryVal (theTable d) z hi lo a.1) k
    let w := sideV (theTable d) (fun u => hi u.block * lo u.lo * condVal e u) k
    a.2 - v ≠ 0 ∧ act * (w * (a.2 - v)⁻¹) =
      ∑ u ∈ cell d r k, contribution d e.bit t a u := by
  intro v w
  have hv' : v = ∑ u ∈ cell d r k, (fingerprint d t u).eval a.1 := by
    refine side_cell p k r _ _ fun u hu => ?_
    rw [entryVal,o.row u hu]
    split
    · rw [one_mul,o.window u hu ‹_›]
    · exact zero_mul _
  have hw : w = ∑ u ∈ cell d r k, gate e.bit u := by
    refine side_cell p k r _ _ fun u hu => ?_
    rw [o.row u hu]
    split
    · exact one_mul _
    · exact zero_mul _
  rw [hv',hw]
  rcases (cell d r k).eq_empty_or_nonempty with hh | ⟨u,hu⟩
  · simpa [hh] using (Fractions.safe _ a h).1
  · have hs : cell d r k = {u} := by
      ext f
      rw [mem_singleton]
      exact ⟨fun hf => cell_unique hv p hf hu,fun e => e.symm ▸ hu⟩
    obtain ⟨hm,_,hr⟩ := mem_filter.mp hu
    have he := List.mem_toFinset.mp hm
    rw [hs,sum_singleton,sum_singleton,sum_singleton,o.active u he hr,one_mul]
    exact ⟨endpoints_safe p _ _ _ h he,rfl⟩

theorem row_balance (hv : validOk d = true) (p : PairData d)
    {e : Env E} {t : IOP.BaseTrace (cfgOf d) E} {r : IOP.Row (cfgOf d)}
    {z hi lo : ℕ → E} {act : E} (o : Observed d e t r z hi lo act)
    (a : E × E) (h : ((layoutOf d e.bit t).guard a.1).eval a.2 ≠ 0) (v : E)
    (zero : logupOut (theTable d) e z hi lo act a.1 a.2 v = 0) :
    act * v = (∑ k ∈ sideSet (theTable d) true, ∑ u ∈ cell d r k, contribution d e.bit t a u) -
      ∑ k ∈ sideSet (theTable d) false, ∑ u ∈ cell d r k, contribution d e.bit t a u := by
  have hc := cell_balance hv p o a h
  unfold logupOut at zero
  rw [logup_row _ _ _ _ _ _ (fun k => (hc k).1) zero, mul_sub, mul_sum, mul_sum]
  exact congrArg₂ (· - ·) (sum_congr rfl fun k _ => (hc k).2) (sum_congr rfl fun k _ => (hc k).2)

#print axioms row_balance
end StarkGen.Bytecode
