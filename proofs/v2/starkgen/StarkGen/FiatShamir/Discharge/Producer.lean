import StarkGen.FiatShamir.Discharge.FirstRequest

/-! A squeeze can take its digest from a reserved coordinate.
Every other first reply is the digest of its own grouped entry. -/
open V2.Sound V2.Sound.RO
open StarkGen.Bytecode
open scoped Classical V2.Sound.Concrete
noncomputable section
namespace StarkGen.FiatShamir.Discharge.Rust

variable {N : ℕ} {u : User} {w : Words N} {i j : Fin N} {x y : Bytes} {a b : Digest}
  {d : Description} {fmt : SeedFormat} {e : Fin orderF ≃ F} {reg : Registered d}
  {z : Trace} {l : Log Bytes (GenRaw (genSchedule d reg e))}

def SqueezeKey (x : Bytes) :=
  33 ≤ x.length ∧ x.length ≤ 35 ∧ x[32]? = some 1

theorem position_short {o : Bool} {r n p q : ℕ}
    (h : position d o r (x.drop 32) n = some (p,q)) : SqueezeKey x := by
  have tail : ∃ t : Bytes, x.drop 32 = 1 :: t ∧ t.length ≤ 2 := by
    generalize x.drop 32 = s at *
    unfold position at h
    dsimp only at h
    split at h <;> split at h <;> first | contradiction | exact ⟨_,rfl,by simp⟩
  obtain ⟨t,ht,le⟩ := tail
  have len := congrArg List.length ht
  rw [List.length_drop,List.length_cons] at len
  refine ⟨by omega,by omega,?_⟩
  have h0 := congrArg (fun z : Bytes => z[0]?) ht
  simpa using h0

theorem proposed_short {k : GenReservoir d reg e N}
    (h : genProposed d reg fmt e u i (past i w) = some k) :
    SqueezeKey (requestAt u w i) := by
  unfold genProposed at h
  simp only [Option.bind_eq_bind,Option.bind_eq_some_iff] at h
  obtain ⟨⟨_,o,r,n⟩,_,_,hs,_⟩ := h
  unfold genSlotAt at hs
  obtain ⟨⟨p,q⟩,hp,_⟩ := Option.bind_eq_some_iff.mp hs
  exact position_short hp

theorem plain_offer (v : GenLift d reg fmt e u N z l)
    (p : FirstRequest u v.offers i x) (h : ¬ SqueezeKey x) : v.offers i = (v.calls i).1 := by
  rw [v.link]
  cases h0 : genOnce (genProposed d reg fmt e u) i (past i v.offers) with
  | none => rfl
  | some k => exact (h (p.1 ▸ proposed_short (genOrigin _ _ _ h0))).elim

theorem lookup_at (v : GenLift d reg fmt e u N z l) (p : FirstRequest u v.offers i x) :
    z.lookup x = some (v.offers i) := by
  refine (congrArg (fun t : Trace => t.lookup x) v.byteLog.symm).trans ?_
  rw [← history_full,first_reply]
  exact ⟨i,i.isLt,p,rfl⟩

theorem history_length (n : ℕ) (h : n ≤ N) : (history u w n h).length = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [history_step u w ⟨n,h⟩,recordByte,List.length_cons,ih]

theorem producer_exists {t : Trace} (hx : t.lookup x = some a) (plain : ¬ SqueezeKey x) :
    genProducer t a ≠ none := by
  have h := lookup_mem t x a hx
  clear hx
  induction t with
  | nil => contradiction
  | cons b t ih =>
    rcases b with ⟨y,r⟩
    rw [genProducer]
    cases he : genProducer t a with
    | some p => simp
    | none =>
      rcases List.mem_cons.mp h with h|h
      · cases h
        simp [show ¬ (33 ≤ x.length ∧ x.length ≤ 35 ∧ x[32]? = some 1) from plain]
      · exact (ih h he).elim

theorem producer_sound (n : ℕ) (h : n ≤ N) {k : ℕ}
    (hp : genProducer (history u w n h) a = some (k,x)) :
    ∃ i : Fin N, i.val = k ∧ k < n ∧ FirstRequest u w i x ∧ w i = a ∧ ¬ SqueezeKey x := by
  induction n with
  | zero => contradiction
  | succ n ih =>
    let i : Fin N := ⟨n,h⟩
    rw [history_step u w i,recordByte,genProducer] at hp
    cases he : genProducer (history u w n i.isLt.le) a with
    | some pair =>
      rw [he] at hp
      have eq : pair = (k,x) := Option.some.inj hp
      subst pair
      obtain ⟨j,hj,lt,p,hw,hx⟩ := ih i.isLt.le he
      exact ⟨j,hj,by omega,p,hw,hx⟩
    | none =>
      rw [he] at hp
      simp only [history_length] at hp
      split at hp
      · rename_i cond
        obtain ⟨hk,hx⟩ := Prod.mk.inj (Option.some.inj hp)
        subst k x
        have miss : ∀ j < i, requestAt u w j ≠ requestAt u w i := by
          intro j hj hjx
          obtain ⟨r,hr⟩ := (requested (u := u) (w := w) n i.isLt.le).mpr ⟨j,hj,hjx⟩
          have hv := cond.1
          rw [history_lookup] at hr
          unfold requestAt at hr
          rw [hr,Option.getD_some] at hv
          subst r
          exact producer_exists hr cond.2 he
        have hn : (history u w n i.isLt.le).lookup (requestAt u w i) = none := by
          cases hv : (history u w n i.isLt.le).lookup (requestAt u w i) with
          | none => rfl
          | some r =>
            obtain ⟨j,hj,hjx⟩ := (requested n i.isLt.le).mp ⟨r,lookup_mem _ _ _ hv⟩
            exact (miss j hj hjx).elim
        have hv := cond.1
        unfold requestAt at hn
        rw [hn,Option.getD_none] at hv
        exact ⟨i,rfl,Nat.lt_succ_self _,⟨rfl,miss⟩,hv,cond.2⟩
      · contradiction

#print axioms producer_sound

private theorem at_mem {P X : Type} {log prior : Log P X} {k : Key P} {r : Answer X}
    (h : At log prior k r) : (k,r) ∈ log := by
  obtain ⟨ys,rfl⟩ := h
  exact List.mem_append_right ys List.mem_cons_self

theorem producer_at (v : GenLift d reg fmt e u N z l) (ok : Clean (fun _ _ _ => False) l)
    (p : FirstRequest u v.offers i x) (plain : ¬ SqueezeKey x) (h : v.offers i = a)
    (n : ℕ) (hn : n ≤ N) (lt : i.val < n) :
    genProducer (history u v.offers n hn) a = some (i.val,x) := by
  have hx := (first_reply (x := x) (a := a) (w := v.offers) (u := u) n hn).mpr ⟨i,lt,p,h⟩
  cases he : genProducer (history u v.offers n hn) a with
  | none => exact (producer_exists hx plain he).elim
  | some pair =>
    obtain ⟨k,y⟩ := pair
    obtain ⟨j,hk,_,q,hj,py⟩ := producer_sound n hn he
    have mem (r : Fin N) (b : Bytes) (f : FirstRequest u v.offers r b) :
        (parse d fmt b,v.calls r) ∈ l := at_mem (lift_at v f)
    have eq : x = y := distinct d fmt (binding ok (mem i x p) (mem j y q)
      ((plain_offer v p plain).symm.trans (h.trans (hj.symm.trans (plain_offer v q py)))))
    subst y
    rw [← hk,p.unique q]

theorem producer_before (v : GenLift d reg fmt e u N z l) (ok : Clean (fun _ _ _ => False) l)
    (p : FirstRequest u v.offers i x) (plain : ¬ SqueezeKey x) (h : v.offers i = a)
    (q : FirstRequest u v.offers j y) (ref : a ∈ refs (parse d fmt y)) :
    i < j ∧ genProducer (history u v.offers j.val j.isLt.le) a = some (i.val,x) := by
  have hi := first_before v ok p q (by rw [← plain_offer v p plain,h]; exact ref)
  exact ⟨hi,producer_at v ok p plain h _ _ hi⟩

theorem fresh_bundle (v : GenLift d reg fmt e u N z l)
    (p : FirstRequest u v.offers i x) (s : GenSlot d reg e)
    (route : genProposed d reg fmt e u i (past i v.offers) = some (j,s))
    (same : ∀ k < i, genProposed d reg fmt e u k (past k v.offers) = some (j,s) →
      requestAt u v.offers k = x) :
    v.offers i = genBundle d reg e ((v.calls j).2,v.noise j) s := by
  rw [v.link,genOnce]
  split
  · rename_i prev
    obtain ⟨k,hk,eq⟩ := prev
    exact (p.2 k hk (same k hk (eq.trans route))).elim
  · rw [route]
    rfl

#print axioms producer_at
#print axioms producer_before
#print axioms fresh_bundle
end StarkGen.FiatShamir.Discharge.Rust
