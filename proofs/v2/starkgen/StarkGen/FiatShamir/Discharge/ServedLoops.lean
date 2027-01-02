import StarkGen.FiatShamir.Discharge.StageSlot
import StarkGen.FiatShamir.Discharge.Outside

open V2.Sound V2.Sound.RO
open StarkGen.Bytecode
open scoped Classical V2.Sound.Concrete
noncomputable section
namespace StarkGen.FiatShamir.Discharge.Rust
open V2.Sound.Record (excluded)

variable {N : ℕ} {u : User} {w : Words N} {i j : Fin N} {x y : Bytes} {a b : Digest}
  {d : Description} {fmt : SeedFormat} {reg : Registered d}
  {z : Trace} {l : Log Bytes (GenRaw (genSchedule d reg fieldEnum))}
variable (v : GenLift d reg fmt fieldEnum u N z l)
  (ok : Clean (fun _ _ _ => False) l) (scope : Scope d)
include ok scope

theorem query_served {k : ℕ} (loc : Located v j a true 34 k)
    (n : ℕ) (acc : List ℕ) (used : ℕ) :
    Served d (fun t => z.lookup t)
      (fun i => genBundle d reg fieldEnum ((v.calls j).2,v.noise j) ⟨.queries,(0 : Fin 1),i⟩)
      n k a acc used := by
  induction n generalizing k a acc used with
  | zero => exact True.intro
  | succ n ih =>
    intro b next hb hn
    constructor
    · intro h
      exact located_digest v ok scope loc (query_slot ⟨k,h⟩) hb h.le
    · intro _ _
      exact ih (query_advance v ok scope loc hn) _ _

theorem outside_served (lim : d.protocol.oodMaxAttempts ≤ 255)
    (loc : Located v j a false (2*d.shape.n+7) 0)
    {hits : List ((F × F) × UInt8)}
    (h : (List.range d.protocol.oodPoints).mapM (fun r =>
      drawOOD (fun t => z.lookup t) a r d.protocol.oodMaxAttempts 0) = some hits) :
    ∃ t : Fin d.protocol.oodPoints → Outside excluded,
      (∀ r, outsideDraw excluded ordinarySampleF d.protocol.oodMaxAttempts
        ((v.calls j).2 .ood r) = some (t r)) ∧
      hits.map Prod.fst = List.ofFn (parameter ∘ t) := by
  let request := fun (r i : ℕ) => z.lookup (octets a ++ [1,r.toUInt8,i.toUInt8])
  let tape : Fin d.protocol.oodPoints → Fin d.protocol.oodMaxAttempts → Digest :=
    (v.calls j).2 .ood
  have served (r : Fin d.protocol.oodPoints) (i : Fin d.protocol.oodMaxAttempts)
      (b : Digest) (hb : request r.val i.val = some b) : b = tape r i :=
    located_digest v ok scope loc (ood_slot_at lim r i) hb (Nat.zero_le _)
  have each (r : Fin d.protocol.oodPoints) : ∃ t,
      outsideDraw excluded ordinarySampleF d.protocol.oodMaxAttempts (tape r) = some t := by
    obtain ⟨⟨pt,c⟩,hit,_⟩ := (successful_map h).2 r.val (by simp)
    rw [List.getElem_range] at hit
    obtain ⟨t,ht,_⟩ := retry_spec (request r.val) (circlePoint ∘ ordinarySampleF)
      excluded ordinarySampleF parameter
      (fun b h => by rw [Function.comp_apply,circle_draw,dite_eq_left h])
      (fun b h => by rw [Function.comp_apply,circle_draw,dite_eq_right h])
      _ 0 (tape r) (by simpa using served r) pt c hit
    exact ⟨t,ht⟩
  let t := fun r => (each r).choose
  have ht := fun r => (each r).choose_spec
  refine ⟨t,ht,outside_list request tape served hits h t ?_⟩
  rw [pack,dite_eq_left each]
  exact congrArg some (funext fun i => Option.some.inj ((each i).choose_spec.symm.trans (ht i)))

#print axioms query_served
#print axioms outside_served
end StarkGen.FiatShamir.Discharge.Rust
