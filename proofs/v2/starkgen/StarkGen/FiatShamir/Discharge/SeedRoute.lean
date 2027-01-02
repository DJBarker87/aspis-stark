import StarkGen.FiatShamir.Discharge.BlockDraws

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

theorem seed_bytes {pub : List Bytes} {id : Digest} {sem : Bytes}
    (len : pub.flatten.length = publicBytes d) (size : 32 ≤ sem.length) :
    seedInput d id pub (sem.take 32) =
      seedPrefix d (.bound id) ++ pub.flatten ++ octets (digest sem 0) := by
  rw [seedInput,len,digest_take size]
  rfl

theorem seed_public {pub : List Bytes} (hp : pub.flatten.length = publicBytes d)
    (root : Digest) :
    slice (seedPrefix d fmt ++ pub.flatten ++ octets root)
      (seedPrefix d fmt).length (publicBytes d) = pub.flatten := by
  rw [slice,List.append_assoc,List.drop_left,← hp,List.take_left]

include scope

theorem bound_seed {pub : List Bytes} {id : Digest} {sem : Bytes}
    (bound : GenLift d reg (.bound id) e u N z l)
    (len : pub.flatten.length = publicBytes d) (size : 32 ≤ sem.length)
    (h : seed d id pub (sem.take 32) (fun x => z.lookup x) = some s) :
    let input := seedPrefix d (.bound id) ++ pub.flatten ++ octets (digest sem 0)
    isSeed d (.bound id) input ∧ ∃ i, Produced bound i input s ∧
      (rootEntry bound i input 0 (digest sem 0)).absorbed l .copy := by
  have eq := seed_bytes (id := id) len size
  have key := seed_frame d id (digest sem 0) pub len
  rw [digest_take size,eq] at key
  obtain ⟨_,_,hs⟩ := Option.bind_eq_some_iff.mp h
  rw [eq] at hs
  exact ⟨key,seed_produced bound scope key hs⟩

theorem sem_payload {body : Bytes} (hp : parseRecord d r p = some body)
    (ne : (semStage d r).1 ≠ .copy)
    (le : (semStage d r).1.ctorIdx ≤ Test.ood.ctorIdx) :
    payloadAt (cellAt v i (semanticInput s r p) :: cs) (semStage d r).1 (semStage d r).2 =
      body := by
  rw [payloadAt,cell_frame v (sem_key (reg := reg) scope hp)]
  simpa only [ite_eq_right ne,ite_eq_left le,Option.map_some,Option.getD_some,rootEntry]
    using semantic_drop s hp

theorem open_payload (hr : r < 96) (hm : openShape d r = some p.length) :
    payloadAt (cellAt v i (absorbInput s r p) :: cs) (openStage r).1 (openStage r).2 = p := by
  have gt : Test.ood.ctorIdx < (openStage r).1.ctorIdx := by
    delta openStage
    split
    · exact (by decide : Test.ood.ctorIdx < Test.finalRounds.ctorIdx)
    · split <;> decide
  have ne : (openStage r).1 ≠ .copy := by
    intro he
    rw [he] at gt
    exact (by decide : ¬ Test.ood.ctorIdx < Test.copy.ctorIdx) gt
  rw [payloadAt,cell_frame v (open_key (reg := reg) scope hr hm)]
  simpa only [ite_eq_right ne,ite_eq_right (not_le.mpr gt),Option.map_some,
    Option.getD_some,rootEntry] using opening_drop s r p

#print axioms seed_bytes
#print axioms seed_public
#print axioms bound_seed
#print axioms sem_payload
#print axioms open_payload
end StarkGen.FiatShamir.Discharge.Rust
