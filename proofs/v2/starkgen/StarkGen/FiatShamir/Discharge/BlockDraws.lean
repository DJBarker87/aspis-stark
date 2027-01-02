import StarkGen.FiatShamir.Discharge.FrameSizes
import StarkGen.FiatShamir.Discharge.LoopChain
import StarkGen.FiatShamir.Discharge.CertificateRows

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
variable {cs : List (Exchange.Cell (GenRaw (genSchedule d reg e)))} {p : Bytes} {s last : Digest} {r : ℕ}
include ok scope

theorem kappa_draw {t : F} (hm : openShape d 31 = some p.length)
    (h : scalarF (fun x => z.lookup x) s 31 p = some (t,last)) :
    ∃ i, OpenStep v i s 31 p last ∧
      ordinarySampleF (bundleAt v i ⟨.kappa,(0 : Fin 1),(0 : Fin 1)⟩) = t :=
  scalar_draw v ok scope (by decide) hm (by apply slot_at <;> rfl) h

theorem fold₀_draw {t : G} (hm : openShape d 32 = some p.length)
    (h : scalarG (fun x => z.lookup x) s 32 p = some (t,last)) :
    ∃ i, OpenStep v i s 32 p last ∧
      ordinarySampleG (bundleAt v i ⟨.fold₀,(0 : Fin 2),(0 : Fin 1)⟩)
        (bundleAt v i ⟨.fold₀,(1 : Fin 2),(0 : Fin 1)⟩) = t :=
  extension_draw v ok scope (by decide) hm (by apply slot_at <;> rfl)
    (by apply slot_at <;> rfl) h

theorem fold₁_draw {t : G} (hm : openShape d 33 = some p.length)
    (h : scalarG (fun x => z.lookup x) s 33 p = some (t,last)) :
    ∃ i, OpenStep v i s 33 p last ∧
      ordinarySampleG (bundleAt v i ⟨.fold₁,(0 : Fin 2),(0 : Fin 1)⟩)
        (bundleAt v i ⟨.fold₁,(1 : Fin 2),(0 : Fin 1)⟩) = t :=
  extension_draw v ok scope (by decide) hm (by apply slot_at <;> rfl)
    (by apply slot_at <;> rfl) h

theorem residual_draw {t : F} (hm : openShape d 35 = some p.length)
    (h : scalarF (fun x => z.lookup x) s 35 p = some (t,last)) :
    ∃ i, OpenStep v i s 35 p last ∧
      ordinarySampleF (bundleAt v i ⟨.residual,(0 : Fin 1),(0 : Fin 1)⟩) = t :=
  scalar_draw v ok scope (by decide) hm (by apply slot_at <;> rfl) h

theorem finalBatch_draw {t : F} (hm : openShape d 49 = some p.length)
    (h : scalarF (fun x => z.lookup x) s 49 p = some (t,last)) :
    ∃ i, OpenStep v i s 49 p last ∧
      ordinarySampleF (bundleAt v i ⟨.finalBatch,(0 : Fin 1),(0 : Fin 1)⟩) = t :=
  scalar_draw v ok scope (by decide) hm (by apply slot_at <;> rfl) h

theorem certificate_draws {cert : Bytes} {initial current : G} {rs : List F}
    (len : cert.length = 80*(d.shape.n-4))
    (h : finalRoundsG (fun x => z.lookup x) s cert initial (d.shape.n-4) = some (current,last,rs)) :
    ∃ (st : ℕ → Digest) (t : Fin (d.shape.n-4) → F) (idx : Fin (d.shape.n-4) → Fin N),
      st 0 = s ∧ st (d.shape.n-4) = last ∧ rs = List.ofFn t ∧
      (∀ k : Fin (d.shape.n-4), OpenStep v (idx k) (st k.val) (50+k.val)
        (slice cert (80*k.val) 80) (st (k.val+1)) ∧
        ordinarySampleF (bundleAt v (idx k) ⟨.finalRounds,k,(0 : Fin 1)⟩) = t k) ∧
      V2.Sound.IOP.Sequential.running
        (fun i => V2.Sound.RO.Exchange.Strict.Sequential.quad (slice cert (80*i.val) 80))
        (toG ∘ t) initial (d.shape.n-4) = current := by
  obtain ⟨st,t,h0,he,hr,steps,run⟩ := certificate_rows _ _ _ _ _ _ _ _ h
  have f := fun k => final_draw v ok scope k (final_size len k) (steps k)
  choose idx hi using f
  exact ⟨st,t,idx,h0,he,hr,hi,run⟩

#print axioms kappa_draw
#print axioms fold₀_draw
#print axioms fold₁_draw
#print axioms residual_draw
#print axioms finalBatch_draw
#print axioms certificate_draws
end StarkGen.FiatShamir.Discharge.Rust
