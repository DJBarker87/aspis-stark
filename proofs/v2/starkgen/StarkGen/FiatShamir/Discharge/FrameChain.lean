import StarkGen.FiatShamir.Discharge.OpeningDraws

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

def cellAt (i : Fin N) (x : Bytes) : Exchange.Cell (GenRaw (genSchedule d reg e)) :=
  ⟨logPrefix u v.offers v.calls d fmt i.val,parse d fmt x,v.calls i⟩

def Chain (s : Digest) (cs : List (Exchange.Cell (GenRaw (genSchedule d reg e)))) : Prop :=
  ∃ i x tail, Produced v i x s ∧ ToSeed d fmt l x tail ∧ cs = cellAt v i x :: tail

theorem chain_seed (prod : Produced v j x a) (key : isSeed d fmt x) :
    Chain v a [cellAt v j x] := ⟨j,x,[],prod,.seed key,rfl⟩

theorem chain_path (c : Chain v s cs) (edge : Edge d s x) : ToSeed d fmt l x cs := by
  obtain ⟨i,y,tail,h,path,rfl⟩ := c
  have he := (plain_offer v h.1 h.2.1).symm.trans h.2.2
  exact .step (he.symm ▸ edge) (lift_at v h.1) path

theorem chain_next (c : Chain v s cs) (edge : Edge d s x) (prod : Produced v i x a) :
    Chain v a (cellAt v i x :: cs) :=
  ⟨i,x,cs,prod,chain_path v c edge,rfl⟩

theorem chain_read (ok : Clean (fun _ _ _ => False) l) (scope : Scope d)
    (c : Chain v s cs) (edge : Edge d s x) (prod : Produced v i x a) :
    readBack (logPrefix u v.offers v.calls d fmt i.val) (parse d fmt x) = cs :=
  readBack_eq reg scope ok (lift_at v prod.1) (chain_path v c edge)

theorem chain_advance (c : Chain v a cs) (hc : p.length ≤ 4)
    (hn : z.lookup (octets a ++ (2 :: p)) = some b) :
    ∃ i, Chain v b (cellAt v i (octets a ++ (2 :: p)) :: cs) := by
  obtain ⟨i,h⟩ := produced_at v hn (by
    intro h
    have bad := h.2.2
    rw [List.getElem?_append_right (le_of_eq (octets_length _)),octets_length] at bad
    change some (2 : UInt8) = some 1 at bad
    contradiction)
  exact ⟨i,chain_next v c (.advance a p hc) h⟩

theorem chain_open (c : Chain v s cs) (hr : r < 96) (hm : openShape d r = some p.length)
    (h : OpenStep v i s r p last) :
    ∃ j, Chain v last (cellAt v j (octets (v.offers i) ++ [2]) ::
      cellAt v i (absorbInput s r p) :: cs) :=
  chain_advance v (chain_next v c (.opening s r p hr hm) h.1) (p := []) (by simp) h.2

include scope in
theorem chain_init (c : Chain v s cs) (hn : z.lookup (openingPrefix d ++ octets s) = some b) :
    ∃ i, Chain v b (cellAt v i (openingPrefix d ++ octets s) :: cs) := by
  have hs := scope.2.2.2.2
  simp only [s12, Bool.and_eq_true, separateInit, decide_eq_true_eq] at hs
  have hl : 37 < openingSize d := hs.2.1.1
  obtain ⟨i,h⟩ := produced_long v hn (by
    simp only [openingPrefix,List.length_append,List.length_map,List.length_singleton,octets_length]
    unfold openingSize at hl
    omega)
  exact ⟨i,chain_next v c (.init s) h⟩

theorem chain_rows {st : ℕ → Digest} {body records : ℕ → Bytes} {sample : ℕ → F}
    {idx : ℕ → Fin N} (steps : semSteps v st body sample records idx)
    (c : Chain v (st 0) cs) (k : ℕ) (hk : k ≤ 2*d.shape.n+7) :
    ∃ tail, Chain v (st k) tail := by
  induction k with
  | zero => exact ⟨cs,c⟩
  | succ k ih =>
    obtain ⟨tail,path⟩ := ih (by omega)
    obtain ⟨hp,h,hn,_⟩ := steps k hk
    have step := chain_next v path (.semantic _ _ _ (record_frame hp _)) h
    obtain ⟨i,hc⟩ := chain_advance v step (p := []) (by simp) hn
    exact ⟨_,hc⟩

#print axioms chain_seed
#print axioms chain_path
#print axioms chain_next
#print axioms chain_read
#print axioms chain_advance
#print axioms chain_open
#print axioms chain_init
#print axioms chain_rows
end StarkGen.FiatShamir.Discharge.Rust
