import StarkGen.Bytecode.SeededSampler

/-! ordinary_sample_f uses the low base-p digit first. The output of
prefix.rs::draw on a base column retains just this digit. -/
noncomputable section
namespace StarkGen.Zk.Prefix.Seeded
open Bytecode V2.ZK V2.ZK.Hybrid
open V2.Sound (M F)
open V2.Sound.RO (Digest radix reduce)
open scoped Classical V2.Sound.Concrete

open V2.Sound (p quintic degree_f)

private theorem nonzero : quintic ≠ 0 := fun h => by simpa [h] using degree_f

def coordinates : F ≃ (Fin 5 → M) :=
  let b := (AdjoinRoot.powerBasis nonzero).basis
  let dim : (AdjoinRoot.powerBasis nonzero).dim = 5 := by
    rw [AdjoinRoot.powerBasis_dim,degree_f]
  (b.reindex (finCongr dim)).equivFun.toEquiv

def digits : (n : ℕ) → Fin (p^n) ≃ (Fin n → M)
  | 0 => (finCongr (pow_zero p)).trans (Equiv.ofUnique _ _)
  | n+1 =>
    (finCongr (pow_succ p n)).trans
      (finProdFinEquiv.symm.trans
        ((Equiv.prodComm _ _).trans
          ((Equiv.prodCongr (ZMod.finEquiv p).toEquiv (digits n)).trans (uncons n).symm)))

def decodeF : Fin orderF ≃ F := (digits 5).trans coordinates.symm

theorem low (x : Fin orderF) :
    coordinates (decodeF x) 0 = ZMod.finEquiv p ⟨x.val % p,Nat.mod_lt _ (NeZero.pos _)⟩ := by
  change coordinates (coordinates.symm (digits 5 x)) 0 = _
  rw [Equiv.apply_symm_apply]
  rfl

theorem uniform_base {H : Type} (k : M → PMF H) :
    (uniformOfFintype F).bind (fun y => k (coordinates y 0)) =
    (uniformOfFintype M).bind k := by
  refine (bind_uniform_equiv coordinates (fun x => k (x 0))).trans ?_
  rw [first 4 (fun x _ => k x)]
  simp

#print axioms decodeF
#print axioms low
#print axioms uniform_base
end StarkGen.Zk.Prefix.Seeded
