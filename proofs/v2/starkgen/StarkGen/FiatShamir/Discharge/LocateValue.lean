import StarkGen.FiatShamir.Discharge.BackValue

/-! An earlier proposal at a coordinate must be for the same byte string.
Consequently the first request for those bytes receives the reserved digest. -/
open V2.Sound V2.Sound.RO
open StarkGen.Bytecode
open scoped Classical V2.Sound.Concrete
noncomputable section
namespace StarkGen.FiatShamir.Discharge.Rust

variable {N : ℕ} {u : User} {w : Words N} {i j : Fin N} {x y : Bytes} {a b : Digest}
  {d : Description} {fmt : SeedFormat} {e : Fin orderF ≃ F} {reg : Registered d}
  {z : Trace} {l : Log Bytes (GenRaw (genSchedule d reg e))}

def locatedState (d : Description) (z : Trace) (a : Digest) (o : Bool) (r : ℕ) :=
  if o then a else if r ≤ 3 then backState z a 0 r
  else if 6 ≤ r ∧ r ≤ d.shape.n+4 then backState z a 5 (r-5) else a

theorem locate_value (v : GenLift d reg fmt e u N z l) {n : ℕ} {h : n ≤ N}
    {base r scan : ℕ} {o : Bool} (fuel m : ℕ)
    (hl : genLocate d fmt (history u v.offers n h) a m fuel = some (base,o,r,scan)) :
    (scan = 0 ∨ o = true ∧ r = 34) ∧ m ≤ scan ∧
    a = ((advanceState z)^[scan-m]) (locatedState d z (wordAt v.offers base) o r) := by
  induction fuel generalizing m a with
  | zero => contradiction
  | succ fuel ih =>
    rw [genLocate] at hl
    obtain ⟨⟨k,t⟩,hp,step⟩ := Option.bind_eq_some_iff.mp hl
    clear hl
    have hl := step
    clear step
    dsimp only at hl
    split at hl
    · rename_i ha
      obtain ⟨sc,le,hv⟩ := ih (m+1) hl
      refine ⟨sc,by omega,?_⟩
      have he := split_input ha (by simp)
      rw [show scan-m = scan-(m+1)+1 by omega,Function.iterate_succ_apply',← hv,
        advanceState,← he,(producer_word v hp).2]
      rfl
    split at hl
    · split at hl
      · contradiction
      rename_i hm
      have hm0 : m = 0 := not_not.mp hm
      subst m
      split at hl
      · rename_i hr
        obtain ⟨j,hb,he⟩ := Option.bind_eq_some_iff.mp hl
        simp only [pure,Option.some.injEq,Prod.mk.injEq] at he
        obtain ⟨rfl,rfl,rfl,rfl⟩ := he
        refine ⟨Or.inl rfl,le_rfl,?_⟩
        simp only [Nat.sub_zero,Function.iterate_zero_apply,locatedState,Bool.false_eq_true,
          ite_false,hr,ite_true]
        exact back_value v _ (Or.inl ⟨rfl,hr⟩) hp hb
      split at hl
      · rename_i hr
        obtain ⟨j,hb,he⟩ := Option.bind_eq_some_iff.mp hl
        simp only [pure,Option.some.injEq,Prod.mk.injEq] at he
        obtain ⟨rfl,rfl,rfl,rfl⟩ := he
        refine ⟨Or.inl rfl,le_rfl,?_⟩
        simp only [Nat.sub_zero,Function.iterate_zero_apply,locatedState,Bool.false_eq_true,
          ite_false,show ¬ row t ≤ 3 by omega,hr.1,hr.2,and_self,ite_true]
        exact back_value v (row t-5) (start := 5) (Or.inr ⟨rfl,by omega⟩) hp hb
      · rename_i h₁ h₂
        simp only [Option.some.injEq,Prod.mk.injEq] at hl
        obtain ⟨rfl,rfl,rfl,rfl⟩ := hl
        refine ⟨Or.inl rfl,le_rfl,?_⟩
        simpa only [Nat.sub_zero,Function.iterate_zero_apply,locatedState,Bool.false_eq_true,
          ite_false,h₁,h₂] using (producer_word v hp).1.symm
    · split at hl
      · split at hl
        · contradiction
        rename_i hr
        simp only [Option.some.injEq,Prod.mk.injEq] at hl
        obtain ⟨rfl,rfl,rfl,rfl⟩ := hl
        refine ⟨?_,le_rfl,?_⟩
        · by_cases h0 : m = 0
          · exact Or.inl h0
          exact Or.inr ⟨rfl,by by_contra hn; exact hr ⟨h0,hn⟩⟩
        · simpa only [Nat.sub_self,Function.iterate_zero_apply,locatedState,ite_true]
            using (producer_word v hp).1.symm
      · contradiction

#print axioms locate_value

def squeezeInput (d : Description) (z : Trace) (a : Digest) (p : Bool × ℕ × Bytes × ℕ) :=
  octets (((advanceState z)^[p.2.2.2]) (locatedState d z a p.1 p.2.1)) ++ p.2.2.1

theorem proposed_input (v : GenLift d reg fmt e u N z l) {s : GenSlot d reg e}
    (hp : genProposed d reg fmt e u i (past i v.offers) = some (j,s)) :
    requestAt u v.offers i = squeezeInput d z (v.offers j) (slotAddress s) := by
  have len := (proposed_short hp).1
  unfold genProposed at hp
  simp only [Option.bind_eq_bind,Option.bind_eq_some_iff] at hp
  obtain ⟨⟨k,o,r,scan⟩,hl,t,ht,hj⟩ := hp
  split at hj
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj hj)
    obtain ⟨hs,_,ha⟩ := locate_value v (n := i.val) (h := i.isLt.le) _ _ hl
    rw [Nat.sub_zero,wordAt,dite_eq_left (by omega)] at ha
    rw [slot_address hs ht,squeezeInput]
    dsimp only
    rw [← ha,digest_take (by exact Nat.le_trans (by decide : 32 ≤ 33) len),
      List.take_append_drop]
    rfl
  · contradiction

theorem served_bundle (v : GenLift d reg fmt e u N z l)
    (p : FirstRequest u v.offers i x) (s : GenSlot d reg e)
    (route : genProposed d reg fmt e u i (past i v.offers) = some (j,s)) :
    v.offers i = genBundle d reg e ((v.calls j).2,v.noise j) s := by
  refine fresh_bundle v p s route fun k _ hk => ?_
  exact (proposed_input v hk).trans ((proposed_input v route).symm.trans p.1)

theorem served_digest (v : GenLift d reg fmt e u N z l) {s : GenSlot d reg e}
    {o : Bool} {r scan : ℕ} {suffix : Bytes}
    (h : z.lookup (octets a ++ suffix) = some b)
    (slot : genSlotAt d reg e o r suffix scan = some s)
    (loc : ∀ i : Fin N, FirstRequest u v.offers i (octets a ++ suffix) →
      j < i ∧ genLocate d fmt (history u v.offers i.val i.isLt.le) a 0
        (d.protocol.queryBlocks+1) = some (j.val,o,r,scan)) :
    b = genBundle d reg e ((v.calls j).2,v.noise j) s := by
  obtain ⟨i,p,he⟩ := first_of_lookup v h
  obtain ⟨lt,hl⟩ := loc i p
  refine he.symm.trans (served_bundle v p s ?_)
  have hx : genRequest u i (past i v.offers) = octets a ++ suffix := p.1
  have hd : (octets a ++ suffix).drop 32 = suffix := by
    rw [← octets_length a,List.drop_left]
  change genLocate d fmt (genHistory u i (past i v.offers)) a 0 _ = _ at hl
  simp only [genProposed,hx,digest_append,hl,Option.bind_eq_bind,Option.bind_some,hd,slot]
  rw [dite_eq_left (show j.val < i.val from lt)]

#print axioms proposed_input
#print axioms served_bundle
#print axioms served_digest
end StarkGen.FiatShamir.Discharge.Rust
