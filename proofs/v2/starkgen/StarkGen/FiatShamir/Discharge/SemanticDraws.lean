import StarkGen.FiatShamir.Discharge.SemanticRoute

open V2.Sound V2.Sound.RO
open StarkGen.Bytecode
open scoped Classical V2.Sound.Concrete
noncomputable section
namespace StarkGen.FiatShamir.Discharge.Rust

variable {N : ℕ} {u : User} {w : Words N} {i j : Fin N} {x y : Bytes} {a b : Digest}
  {d : Description} {fmt : SeedFormat} {e : Fin orderF ≃ F} {reg : Registered d}
  {z : Trace} {l : Log Bytes (GenRaw (genSchedule d reg e))}
variable (v : GenLift d reg fmt e u N z l)
  (ok : Clean (fun _ _ _ => False) l) (scope : Scope d)
variable {st : ℕ → Digest} {body records : ℕ → Bytes} {sample : ℕ → F} {idx : ℕ → Fin N}
  (steps : semSteps v st body sample records idx)
  (seed : Produced v j x (st 0)) (hs : isSeed d fmt x)
include ok scope steps seed hs

def bundleAt (i : Fin N) := genBundle d reg e ((v.calls i).2,v.noise i)

theorem copy_draw (k : Fin 4) :
    ordinarySampleF (bundleAt v j ⟨.copy,k,(0 : Fin 1)⟩) = sample k.val := by
  have h := sem_draw v ok scope steps seed hs (by omega) (copy_slot k)
  simpa only [bundleAt,semOwner,ite_eq_left (show k.val ≤ 3 by omega)] using h

theorem theta_draw :
    ordinarySampleF (bundleAt v (idx 4) ⟨.theta,(0 : Fin 1),(0 : Fin 1)⟩) = sample 4 := by
  have h := sem_draw v ok scope steps seed hs (by omega) theta_slot
  have he : semOwner j idx d.shape.n 4 = idx 4 := by unfold semOwner; split_ifs <;> omega
  simpa only [bundleAt,he] using h

theorem equality_draw (k : Fin d.shape.n) :
    ordinarySampleF (bundleAt v (idx 5) ⟨.equality,k,(0 : Fin 1)⟩) = sample (5+k.val) := by
  have h := sem_draw v ok scope steps seed hs (by omega) (equality_slot k)
  have he : semOwner j idx d.shape.n (5+k.val) = idx 5 := by
    unfold semOwner
    split_ifs <;> first | omega | rw [show 5+k.val = 5 by omega]
  simpa only [bundleAt,he] using h

theorem mu_draw :
    let r := d.shape.n+5
    ordinarySampleF (bundleAt v (idx r) ⟨.mu,(0 : Fin 1),(0 : Fin 1)⟩) = sample r := by
  intro r
  have h := sem_draw v ok scope steps seed hs (by omega) mu_slot
  have he : semOwner j idx d.shape.n r = idx r := by
    unfold semOwner
    split_ifs <;> omega
  dsimp only at h
  rw [show semOwner j idx d.shape.n (d.shape.n+5) = idx r from he] at h
  exact h

theorem eta_draw :
    let r := d.shape.n+6
    ordinarySampleF (bundleAt v (idx r) ⟨.eta,(0 : Fin 1),(0 : Fin 1)⟩) = sample r := by
  intro r
  have h := sem_draw v ok scope steps seed hs (by omega) eta_slot
  have he : semOwner j idx d.shape.n r = idx r := by
    unfold semOwner
    split_ifs <;> omega
  dsimp only at h
  rw [show semOwner j idx d.shape.n (d.shape.n+6) = idx r from he] at h
  exact h

theorem masked_draw (k : Fin d.shape.n) :
    let r := d.shape.n+7+k.val
    ordinarySampleF (bundleAt v (idx r) ⟨.masked,k,(0 : Fin 1)⟩) = sample r := by
  intro r
  have h := sem_draw v ok scope steps seed hs (by omega) (masked_slot k)
  have he : semOwner j idx d.shape.n r = idx r := by
    unfold semOwner
    split_ifs <;> omega
  dsimp only at h
  rw [show semOwner j idx d.shape.n (d.shape.n+7+k.val) = idx r from he] at h
  exact h

#print axioms copy_draw
#print axioms theta_draw
#print axioms equality_draw
#print axioms mu_draw
#print axioms eta_draw
#print axioms masked_draw
end StarkGen.FiatShamir.Discharge.Rust
