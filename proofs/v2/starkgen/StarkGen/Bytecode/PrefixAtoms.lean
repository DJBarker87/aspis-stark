import StarkGen.Bytecode.PrefixPoles
import P4.Blocks

noncomputable section
namespace StarkGen.Zk.Prefix
open Bytecode V2.ZK Finset
open V2.Sound (F event prob occurs sections mass_eq)
open V2.Sound.RO (Digest reduce reduction)
open scoped Classical V2.Sound.Concrete

/-- Split off each chi block separately. The lambda in that repetition
can depend on all the other blocks. No conditioning on reaching the guard. -/
theorem block_atoms {Ω R : Type} [Fintype Ω] [Nonempty Ω] [Fintype R] [Nonempty R]
    (coins : Ω → IOP.Challenges F) (e : Fin 2 → Ω ≃ Digest × R)
    (lam : Fin 2 → R → F) {f : ℕ} [NeZero f] (decode : Fin f ≃ F)
    (size : (f : ℚ) = V2.Sound.base^5)
    (split : ∀ j : Fin 2, ∀ x, repCoin (coins x) j.val =
      (lam j (e j x).2,reduce decode (e j x).1)) :
    atomLaw (uniformOfFintype Ω) coins (V2.Sound.atom : ℝ) := by
  intro j g
  have h := sections (e j) (fun r => event (fun x => reduce decode x = g (lam j r)))
    (fun r => reduction decode size _)
  rw [mass_eq] at h
  have bound := Rat.cast_le (K := ℝ) |>.mpr h
  push_cast at bound
  unfold avg
  simp only [uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    ← mul_sum,split]
  rw [div_eq_inv_mul] at bound
  simpa only [occurs,apply_ite (fun q : ℚ => (q : ℝ)),Rat.cast_one,Rat.cast_zero] using bound

#print axioms block_atoms
end StarkGen.Zk.Prefix
