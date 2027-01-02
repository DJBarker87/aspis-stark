import StarkGen.FiatShamir.Discharge.FrameChain
import StarkGen.FiatShamir.Discharge.SemanticRows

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

theorem semantic_drop (s : Digest) {body : Bytes} (hp : parseRecord d r p = some body) :
    (semanticInput s r p).drop 39 = body := by
  rw [show 39 = 32+7 by rfl,← List.drop_drop,semanticInput,← octets_length s,
    List.drop_left]
  exact parsed_body hp

theorem opening_drop (s : Digest) (r : ℕ) (p : Bytes) : (absorbInput s r p).drop 38 = p := by
  have len : (octets s ++ [0,(160+r).toUInt8] ++ le32 p.length).length = 38 := by
    rw [List.length_append,List.length_append,octets_length,le32_length]; rfl
  rw [absorbInput,← len,List.drop_left]

theorem cell_frame {t : Test} {prev root : Digest}
    (key : parse d fmt x = .ask t r x prev root) :
    frame t r (cellAt v i x :: cs) = some (rootEntry v i x prev root) := by
  rw [cellAt,key,frame,ite_eq_left ⟨rfl,rfl⟩]
  rfl

include scope

include reg

theorem sem_key {body : Bytes} (hp : parseRecord d r p = some body) :
    parse d fmt (semanticInput s r p) =
      .ask (semStage d r).1 (semStage d r).2 (semanticInput s r p) s
        (if r = 4 then digest body 0 else 0) := by
  have eq : digest (semanticInput s r p) 39 = digest body 0 := by
    rw [← semantic_drop s hp,digest_drop]
  rw [parse_semFramed reg scope fmt (record_frame hp s),eq,semanticInput,digest_append]

theorem open_key (hr : r < 96) (hm : openShape d r = some p.length) :
    parse d fmt (absorbInput s r p) =
      .ask (openStage r).1 (openStage r).2 (absorbInput s r p) s
        (if r = 33 then digest p 0 else 0) := by
  have eq : digest (absorbInput s r p) 38 = digest p 0 := by
    calc
      _ = digest ((absorbInput s r p).drop 38) 0 := (digest_drop _ _ _).symm
      _ = _ := by rw [opening_drop]
  rw [parse_openFramed reg scope fmt (absorb_openFramed d s r hr p hm),eq,absorb_prev]

theorem seed_produced {root : Digest}
    (key : isSeed d fmt (p ++ octets root))
    (h : z.lookup (p ++ octets root) = some s) :
    ∃ i, Produced v i (p ++ octets root) s ∧
      (rootEntry v i (p ++ octets root) 0 root).absorbed l .copy := by
  have len := key.1
  rw [List.length_append,octets_length] at len
  obtain ⟨i,prod⟩ := produced_long v h (by rw [key.1]; cases fmt <;>
    simp only [seedLenOf,boundSeedSize,unboundSeedSize] <;> omega)
  have hk := parse_seed reg scope fmt key
  rw [show seedLenOf d fmt - 32 = p.length by omega,digest_suffix] at hk
  exact ⟨i,prod,(frame_entry v prod hk).1⟩

theorem theta_absorbed {body : Bytes} (hp : parseRecord d 4 p = some body)
    (prod : Produced v i (semanticInput s 4 p) a) :
    (rootEntry v i (semanticInput s 4 p) s (digest body 0)).absorbed l .theta :=
  (frame_entry v prod (sem_key (reg := reg) scope hp)).1

theorem folded_absorbed (hm : openShape d 33 = some p.length)
    (prod : Produced v i (absorbInput s 33 p) a) :
    (rootEntry v i (absorbInput s 33 p) s (digest p 0)).absorbed l .fold₁ :=
  (frame_entry v prod (open_key (reg := reg) scope (by decide) hm)).1

#print axioms semantic_drop
#print axioms opening_drop
#print axioms cell_frame
#print axioms sem_key
#print axioms open_key
#print axioms seed_produced
#print axioms theta_absorbed
#print axioms folded_absorbed
end StarkGen.FiatShamir.Discharge.Rust
