import StarkGen.FiatShamir.Discharge.SeedRoute
import StarkGen.FiatShamir.Discharge.ModeData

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

include scope in
theorem mode_seed {pub : List Bytes} {sem : Bytes}
    (len : pub.flatten.length = publicBytes d) (size : 32 ≤ sem.length)
    (h : startFor d fmt pub (sem.take 32) (fun x => z.lookup x) = some s) :
    let input := seedPrefix d fmt ++ pub.flatten ++ octets (digest sem 0)
    isSeed d fmt input ∧ ∃ i, Produced v i input s ∧
      (rootEntry v i input 0 (digest sem 0)).absorbed l .copy := by
  cases fmt with
  | bound id => exact bound_seed scope v len size h
  | unbound =>
    have eq : unboundInput d pub (sem.take 32) =
        seedPrefix d .unbound ++ pub.flatten ++ octets (digest sem 0) := by
      rw [unboundInput,len,digest_take size]
      rfl
    have key := unbound_frame d (digest sem 0) pub len
    rw [digest_take size,eq] at key
    rw [startFor] at h
    obtain ⟨_,_,hs⟩ := Option.bind_eq_some_iff.mp h
    rw [eq] at hs
    exact ⟨key,seed_produced v scope key hs⟩

#print axioms mode_seed
end StarkGen.FiatShamir.Discharge.Rust
