import StarkGen.Bytecode.SeededChecks

/-! Produce the unguarded weighted vector before checking the determinant.
Recover its coordinates in the masking proof on a passing draw. -/
noncomputable section
namespace StarkGen.Zk.Prefix.Seeded
open Bytecode V2.ZK V2.ZK.Hybrid
open V2.Sound (M F)
open V2.Sound.RO (Digest radix)
open scoped Classical V2.Sound.Concrete
set_option synthInstance.maxSize 1024

namespace SourceModel
open V2.Sound.RO (reduce)

open Finset
variable {d : Description}
local notation "cfg" => cfgOf d

def rawBatch (p : BlocksAt) (a : Ordinary cfg M F) (z u v : Column cfg F) :=
  let w := fun (part : Pair → F) =>
    ((fun i : Bases cfg => part (weight p i.val)),
      (fun i : Helpers cfg => part (weight p ((cfg).base+i.val))),
      part (weight p ((cfg).cols-1)))
  let one := fun (part : Pair → F) =>
    part (weight p ((cfg).cols-3)) • u + part (weight p ((cfg).cols-2)) • v +
      Prefix.mix (w part) a z
  (one Prod.fst,one Prod.snd)

theorem coord (U V : Pair) (ok : U.1*V.2 ≠ U.2*V.1)
    (part : Pair → F) (hp : part = Prod.fst ∨ part = Prod.snd) (w : Pair) :
    part U * (inBasis U V w).1 + part V * (inBasis U V w).2 = part w := by
  have e := congrArg part (back U V w ok)
  rcases hp with rfl | rfl <;> simpa [mul_comm] using e

theorem expand (U V : Pair) (ok : U.1*V.2 ≠ U.2*V.1)
    (part : Pair → F) (hp : part = Prod.fst ∨ part = Prod.snd)
    (a : Ordinary cfg M F) (z u v : Column cfg F)
    (f : Bases cfg → Pair) (g : Helpers cfg → Pair) (w : Pair) (r : IOP.Row cfg) :
    let coordW := fun (c : Pair → F) => ((fun i => c (f i)),fun i => c (g i),c w)
    part U * (u + Prefix.mix (coordW (Prod.fst ∘ inBasis U V)) a z) r +
      part V * (v + Prefix.mix (coordW (Prod.snd ∘ inBasis U V)) a z) r =
      (part U • u + part V • v + Prefix.mix (coordW part) a z) r := by
  intro coordW
  have one {T : Type} [Fintype T] (b : T → Pair) (y : T → F) :
      (∑ i, part (b i) * y i) =
      part U * (∑ i, (inBasis U V (b i)).1 * y i) +
      part V * (∑ i, (inBasis U V (b i)).2 * y i) := by
    rw [mul_sum,mul_sum,← sum_add_distrib]
    exact sum_congr rfl fun i _ => by rw [← mul_assoc,← mul_assoc (part V),← add_mul,coord U V ok part hp]
  have sums {T : Type} [Fintype T] (b : T → Column cfg F) :
      (∑ i, b i) r = ∑ i, b i r := Finset.sum_apply _ _ _
  simp only [coordW,mix,Pi.add_apply,Pi.smul_apply,smul_eq_mul,sums,Function.comp_apply]
  rw [one f (fun i => liftBase (a.1 i) r),one g (fun i => a.2 i r),← coord U V ok part hp w]
  ring

theorem raw_eq (reg : Registered d) (p : BlocksAt) (pts qs)
    (a : Ordinary cfg M F) (z u v : Column cfg F)
    (pass : (tape reg (drawAt d p pts qs)).toMaps.Guard) :
    let t := tape reg (drawAt d p pts qs)
    t.toMaps.basis pass (u + mix t.weights.1 a z,v + mix t.weights.2 a z) =
      rawBatch (d := d) p a z u v := by
  intro t
  have h := expand (d := d) (weight p ((cfg).cols-3)) (weight p ((cfg).cols-2)) pass.det
  apply Prod.ext <;> funext r
  · exact h Prod.fst (.inl rfl) a z u v (fun i => weight p i.val)
      (fun i => weight p ((cfg).base+i.val)) (weight p ((cfg).cols-1)) r
  · exact h Prod.snd (.inr rfl) a z u v (fun i => weight p i.val)
      (fun i => weight p ((cfg).base+i.val)) (weight p ((cfg).cols-1)) r

#print axioms raw_eq
end SourceModel
end StarkGen.Zk.Prefix.Seeded
