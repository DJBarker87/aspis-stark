import StarkGen.FiatShamir.Discharge.FrameChain
import StarkGen.FiatShamir.Discharge.ServedLoops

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
variable {cs : List (Exchange.Cell (GenRaw (genSchedule d reg fieldEnum)))}
  {p : Bytes} {s last : Digest}

theorem chain_loop {n used : ℕ} {acc xs : List ℕ} (c : Chain v a cs)
    (h : queryLoop d (fun x => z.lookup x) n a acc used = some (xs,last)) :
    ∃ tail, Chain v last tail := by
  induction n generalizing a cs used acc with
  | zero =>
    rw [queryLoop] at h
    cases Option.some.inj h
    exact ⟨cs,c⟩
  | succ n ih =>
    rw [queryLoop] at h
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff] at h
    obtain ⟨b,_,next,hn,h⟩ := h
    obtain ⟨i,path⟩ := chain_advance v c (p := []) (by simp) hn
    split at h
    · cases Option.some.inj h
      exact ⟨_,path⟩
    · exact ih path h

include ok scope

theorem query_draw {qs : List ℕ} (c : Chain v s cs)
    (hm : openShape d 34 = some p.length)
    (h : queries (fun x => z.lookup x) s d 34 p = some (qs,last)) :
    ∃ i t, Produced v i (absorbInput s 34 p) (v.offers i) ∧
      chooseOrdered (cfgOf d) d.protocol.queryDraws ((v.calls i).2 .queries (0 : Fin 1)) = some t ∧
      qs = List.ofFn (fun j => (lineCardEquiv d reg (StarkGen.IOP.order (cfgOf d) t j).val).val) ∧
      ∃ tail, Chain v last tail := by
  have steps := h
  unfold queries at steps
  simp only [Option.bind_eq_bind,Option.bind_eq_some_iff] at steps
  obtain ⟨a,ha,⟨ys,next⟩,loop,_,_,he⟩ := steps
  cases Option.some.inj he
  obtain ⟨i,f,eq,loc⟩ := open_route v ok scope (by decide) hm ha
  obtain ⟨t,ht,hq⟩ := queries_order d reg _ ((v.calls i).2 .queries (0 : Fin 1))
    (v.noise i .queries (0 : Fin 1)) s a next p ys ha (query_served v ok scope loc _ _ _) h
  have path := chain_next v c (.opening s 34 p (by decide) hm) f
  rw [eq] at path
  exact ⟨i,t,f,ht,hq,chain_loop v path loop⟩

theorem outside_draw {points : List (F × F)} {body : Bytes} (c : Chain v s cs)
    (lim : d.protocol.oodMaxAttempts ≤ 255)
    (hp : parseRecord d (2*d.shape.n+7) p = some body)
    (h : sampleOOD d s (2*d.shape.n+7) p (fun x => z.lookup x) = some (last,points)) :
    ∃ i, ∃ t : Fin d.protocol.oodPoints → Outside excluded,
      Produced v i (semanticInput s (2*d.shape.n+7) p) (v.offers i) ∧
      (∀ r, outsideDraw excluded ordinarySampleF d.protocol.oodMaxAttempts
        ((v.calls i).2 .ood r) = some (t r)) ∧
      points = List.ofFn (parameter ∘ t) ∧
      (∀ i j, i ≠ j → (t i).val ≠ (t j).val) ∧ ∃ tail, Chain v last tail := by
  unfold sampleOOD at h
  simp only [Option.bind_eq_bind,Option.bind_eq_some_iff] at h
  obtain ⟨a,ha,hits,hh,_,hg,next,hn,he⟩ := h
  cases Option.some.inj he
  have hv := reg.1
  simp only [validOk,shapeOk,protocolOk,Bool.and_eq_true,decide_eq_true_eq] at hv
  have hf := record_frame hp s
  have len := (successful_map hh).1
  rw [List.length_range] at len
  obtain ⟨i,f⟩ := produced_long v ha (by obtain ⟨_,_,_,hl,_⟩ := hf; omega)
  have loc := semantic_located v ok (by omega) hf f (by
    split_ifs <;> first | rfl | omega)
  obtain ⟨t,ht,he⟩ := outside_served v ok scope lim loc hh
  have nd : (hits.map Prod.fst).Nodup := by
    by_contra bad
    simp [guard,bad] at hg
  have path := chain_next v c (.semantic _ _ _ hf) f
  obtain ⟨_,tail⟩ := chain_advance v path (p := hits.map Prod.snd)
    (by rw [List.length_map,len]; omega) hn
  exact ⟨i,t,⟨f.1,f.2.1,rfl⟩,ht,he,nodup_points t (he ▸ nd),_,tail⟩

#print axioms chain_loop
#print axioms query_draw
#print axioms outside_draw
end StarkGen.FiatShamir.Discharge.Rust
