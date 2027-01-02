import StarkGen.FiatShamir.Discharge.StageSlot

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

def semOwner (seed : Fin N) (idx : ℕ → Fin N) (n r : ℕ) :=
  if r ≤ 3 then seed else if 6 ≤ r ∧ r ≤ n+4 then idx 5 else idx r

def semSteps (st : ℕ → Digest) (body : ℕ → Bytes) (sample : ℕ → F)
    (records : ℕ → Bytes) (idx : ℕ → Fin N) : Prop :=
  ∀ r < 2*d.shape.n+7,
    parseRecord d r (records r) = some (body r) ∧
    Produced v (idx r) (semanticInput (st r) r (records r)) (v.offers (idx r)) ∧
    z.lookup (octets (v.offers (idx r)) ++ [2]) = some (st (r+1)) ∧
    ∃ b, z.lookup (octets (v.offers (idx r)) ++ [1]) = some b ∧ ordinarySampleF b = sample r

theorem sem_steps {st : ℕ → Digest} {body : ℕ → Bytes} {sample : ℕ → F}
    (nonempty : Fin N)
    (rows : ∀ r < 2*d.shape.n+7, ∃ p a b, parseRecord d r p = some (body r) ∧
      z.lookup (semanticInput (st r) r p) = some a ∧ z.lookup (octets a ++ [1]) = some b ∧
      z.lookup (octets a ++ [2]) = some (st (r+1)) ∧ ordinarySampleF b = sample r) :
    ∃ records idx, semSteps v st body sample records idx := by
  let _ : Nonempty (Fin N) := ⟨nonempty⟩
  have step (r : ℕ) (hr : r < 2*d.shape.n+7) :
      ∃ p i, parseRecord d r p = some (body r) ∧
        Produced v i (semanticInput (st r) r p) (v.offers i) ∧
        z.lookup (octets (v.offers i) ++ [2]) = some (st (r+1)) ∧
        ∃ b, z.lookup (octets (v.offers i) ++ [1]) = some b ∧ ordinarySampleF b = sample r := by
    obtain ⟨p,a,b,hp,ha,hb,hn,hs⟩ := rows r hr
    obtain ⟨_,_,_,hl,_⟩ := record_frame hp (st r)
    obtain ⟨i,h⟩ := produced_long v ha (by omega)
    rw [← h.2.2] at hb hn
    exact ⟨p,i,hp,⟨h.1,h.2.1,rfl⟩,hn,b,hb,hs⟩
  choose! records idx h using step
  exact ⟨records,idx,h⟩

variable {st : ℕ → Digest} {body records : ℕ → Bytes} {sample : ℕ → F} {idx : ℕ → Fin N}
  (steps : semSteps v st body sample records idx)
  (seed : Produced v j x (st 0)) (hs : isSeed d fmt x)
include ok scope steps

theorem back_segment {start : ℕ} (base : BackTo v i (idx start)
    (semanticInput (st start) start (records start)) start 0)
    (k : ℕ) (hk : start+k < 2*d.shape.n+7) :
    BackTo v i (idx (start+k)) (semanticInput (st (start+k)) (start+k) (records (start+k))) start k := by
  induction k with
  | zero => exact base
  | succ k ih =>
    obtain ⟨_,prev,adv,_⟩ := steps (start+k) (by omega)
    obtain ⟨p,next,_⟩ := steps (start+k+1) hk
    exact back_next v ok scope prev (ih (by omega)) adv next (record_frame p _)

include seed hs

theorem sem_located (r : ℕ) (hr : r < 2*d.shape.n+7) :
    Located v (semOwner j idx d.shape.n r) (v.offers (idx r)) false r 0 := by
  have hv := reg.1
  simp only [validOk,shapeOk,Bool.and_eq_true,decide_eq_true_eq] at hv
  obtain ⟨p,frame,_⟩ := steps r hr
  apply semantic_located v ok (r := r) (by omega) (record_frame p _) frame
  unfold semOwner
  split_ifs
  · obtain ⟨h0,f0,_⟩ := steps 0 (by omega)
    have base := back_seed v ok scope hs seed f0 (record_frame h0 _)
    simpa only [zero_add] using back_segment v ok scope steps base r (by omega)
  · have h5 := (steps 5 (by omega)).1
    have base := back_equality v (i := idx 5) (record_frame h5 (st 5))
    simpa only [show 5+(r-5) = r by omega] using
      back_segment v ok scope steps base (r-5) (by omega)
  · rfl

theorem sem_draw {r : ℕ} (hr : r < 2*d.shape.n+7) {slot : GenSlot d reg e}
    (coord : genSlotAt d reg e false r [1] 0 = some slot) :
    let k := semOwner j idx d.shape.n r
    ordinarySampleF (genBundle d reg e ((v.calls k).2,v.noise k) slot) = sample r := by
  obtain ⟨b,hb,he⟩ := (steps r hr).2.2.2
  rw [located_digest v ok scope (sem_located v ok scope steps seed hs r hr)
    coord hb (Nat.zero_le _)] at he
  exact he

#print axioms sem_steps
#print axioms back_segment
#print axioms sem_located
#print axioms sem_draw
end StarkGen.FiatShamir.Discharge.Rust
