import StarkGen.FiatShamir.Discharge.LocateValue
import StarkGen.FiatShamir.Discharge.Reader

/-! A state can be used by any later squeeze. For the query stream,
the counter counts the advances already traversed in reverse. -/
open V2.Sound V2.Sound.RO
open StarkGen.Bytecode
open scoped Classical V2.Sound.Concrete
noncomputable section
namespace StarkGen.FiatShamir.Discharge.Rust

variable {N : ℕ} {u : User} {w : Words N} {i j : Fin N} {x y : Bytes} {a b : Digest}
  {d : Description} {fmt : SeedFormat} {e : Fin orderF ≃ F} {reg : Registered d}
  {z : Trace} {l : Log Bytes (GenRaw (genSchedule d reg e))}
variable (v : GenLift d reg fmt e u N z l)

def Produced (i : Fin N) (x : Bytes) (a : Digest) :=
  FirstRequest u v.offers i x ∧ ¬ SqueezeKey x ∧ v.offers i = a

def Located (j : Fin N) (a : Digest) (o : Bool) (r scan : ℕ) :=
  ∃ i x, Produced v i x a ∧ j ≤ i ∧
    ∀ n (h : n ≤ N), i.val < n → ∀ m fuel, scan < fuel → (m = 0 ∨ o = true ∧ r = 34) →
      genLocate d fmt (history u v.offers n h) a m fuel = some (j.val,o,r,m+scan)

def BackTo (j i : Fin N) (x : Bytes) (start steps : ℕ) :=
  j ≤ i ∧ ∀ n (h : n ≤ N), i.val < n →
    genBack d fmt (history u v.offers n h) start steps i.val x = some j.val

def rootEntry (i : Fin N) (x : Bytes) (prev root : Digest) :=
  (⟨logPrefix u v.offers v.calls d fmt i.val,prev,root,x,v.calls i⟩ :
    GenRoot Bytes (GenRaw (genSchedule d reg e)))

theorem produced_at (hx : z.lookup x = some a) (plain : ¬ SqueezeKey x) :
    ∃ i, Produced v i x a := by
  obtain ⟨i,p,he⟩ := first_of_lookup v hx
  exact ⟨i,p,plain,he⟩

theorem produced_long (hx : z.lookup x = some a) (len : 35 < x.length) :
    ∃ i, Produced v i x a :=
  produced_at v hx (fun h => (Nat.not_le.mpr len) h.2.1)

theorem frame_entry (p : Produced v i x a) {t : Test} {r : ℕ} {prev root : Digest}
    (hk : parse d fmt x = .ask t r x prev root) :
    let entry := rootEntry v i x prev root
    At l entry.pre (.ask t r entry.payload entry.state entry.digest) entry.answer ∧
      entry.answer.1 = a := by
  have ha := lift_at v p.1
  rw [hk] at ha
  exact ⟨ha,(plain_offer v p.1 p.2.1).symm.trans p.2.2⟩

variable (ok : Clean (fun _ _ _ => False) l) (scope : Scope d)
include ok scope

theorem edge_order (p : Produced v i x a) (q : Produced v j y b) (he : Edge d a y) :
    i < j :=
  (producer_before v ok p.1 p.2.1 p.2.2 q.1 (edge_prev reg scope fmt he).2).1

theorem located_digest {o : Bool} {r scan : ℕ} {suffix : Bytes} {slot : GenSlot d reg e}
    (loc : Located v j a o r scan) (hs : genSlotAt d reg e o r suffix scan = some slot)
    (hb : z.lookup (octets a ++ suffix) = some b) (lt : scan ≤ d.protocol.queryBlocks) :
    b = genBundle d reg e ((v.calls j).2,v.noise j) slot := by
  obtain ⟨k,t,p,hk,step⟩ := loc
  refine served_digest v hb hs fun i q => ?_
  have pos : ∃ m n, position d o r suffix scan = some (m,n) := by
    unfold genSlotAt at hs
    obtain ⟨⟨m,n⟩,hp,_⟩ := Option.bind_eq_some_iff.mp hs
    exact ⟨m,n,hp⟩
  obtain ⟨m,n,hp⟩ := pos
  have tail : (octets a ++ suffix).drop 32 = suffix := by rw [← octets_length a,List.drop_left]
  have short := position_short (x := octets a ++ suffix) (tail.symm ▸ hp :
    position d o r ((octets a ++ suffix).drop 32) scan = some (m,n))
  have key : isShort (octets a ++ suffix) :=
    ⟨short.1,le_trans short.2.1 (by decide),Or.inl short.2.2⟩
  have ref : a ∈ refs (parse d fmt (octets a ++ suffix)) := by
    rw [parse_short reg scope fmt key,digest_append]
    simp [refs]
  have ki := (producer_before v ok p.1 p.2.1 p.2.2 q ref).1
  refine ⟨hk.trans_lt ki,?_⟩
  simpa only [zero_add] using step i.val i.isLt.le ki 0 _ (Nat.lt_succ_of_le lt) (Or.inl rfl)

omit ok scope in
theorem advanced {next : Digest} (h : z.lookup (octets a ++ [2]) = some next) :
    ∃ i, Produced v i (octets a ++ [2]) next := by
  apply produced_at v h
  intro he
  have k := he.2.2
  rw [List.getElem?_append_right (le_of_eq (octets_length _)),octets_length] at k
  contradiction

theorem query_advance {scan : ℕ} (loc : Located v j a true 34 scan)
    (ha : z.lookup (octets a ++ [2]) = some b) : Located v j b true 34 (scan+1) := by
  obtain ⟨k,x,p,hk,step⟩ := loc
  obtain ⟨i,q⟩ := advanced v ha
  have ki := edge_order v ok scope p q (.advance a [] (by simp))
  refine ⟨i,_,q,hk.trans ki.le,?_⟩
  intro n hn lt m fuel hf _
  cases fuel with
  | zero => omega
  | succ fuel =>
    have hd : (octets a ++ [2]).drop 32 = [2] := by rw [← octets_length a,List.drop_left]
    rw [genLocate,producer_at v ok q.1 q.2.1 q.2.2 n hn lt]
    simp only [Option.bind_eq_bind,Option.bind_some,hd,ite_true,digest_append]
    rw [step n hn (by omega) (m+1) fuel (by omega) (Or.inr ⟨rfl,rfl⟩),
      show m+1+scan = m+(scan+1) by omega]

#print axioms frame_entry
#print axioms located_digest
#print axioms query_advance
end StarkGen.FiatShamir.Discharge.Rust
