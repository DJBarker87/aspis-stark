import StarkGen.FiatShamir.Discharge.History

/-! A tree input is longer than every squeeze request. Its first
reply is therefore the digest in the grouped log. -/
open V2.Sound V2.Sound.RO
open StarkGen.Bytecode
open scoped Classical V2.Sound.Concrete
noncomputable section
namespace StarkGen.FiatShamir.Discharge.Rust
variable {d : Description} {fmt : SeedFormat}

theorem tree_length (reg : Registered d) {x : Bytes} (h : treeKey (parse d fmt x)) :
    35 < x.length := by
  unfold parse at h
  split at h
  · rename_i he
    rw [he, branch_length]
    decide
  split at h
  · rename_i hl
    have hv := reg.1
    simp only [validOk, shapeOk, Bool.and_eq_true, decide_eq_true_eq] at hv
    unfold leaf at hl
    omega
  split_ifs at h <;> exact False.elim h

theorem long_position (d : Description) (o : Bool) (r n : ℕ) (xs : Bytes)
    (h : 3 < xs.length) : position d o r xs n = none := by
  delta position
  dsimp only
  split <;> split <;> first | rfl | simp at h

variable {N : ℕ} {u : User} {e : Fin orderF ≃ F} {reg : Registered d}
  {z : Trace} {l : Log Bytes (GenRaw (genSchedule d reg e))}

theorem long_reply (lift : GenLift d reg fmt e u N z l) (i : Fin N)
    (h : 35 < (genRequest u i (past i lift.offers)).length) :
    lift.offers i = (lift.calls i).1 := by
  have hn : genProposed d reg fmt e u i (past i lift.offers) = none := by
    have len : 3 < ((genRequest u i (past i lift.offers)).drop 32).length := by
      rw [List.length_drop]; omega
    simp only [genProposed, Option.bind_eq_bind]
    cases genLocate d fmt (genHistory u i (past i lift.offers))
        (digest (genRequest u i (past i lift.offers)) 0) 0 (d.protocol.queryBlocks+1) with
    | none => rfl
    | some v =>
      obtain ⟨j,o,r,n⟩ := v
      simp only [Option.bind_eq_bind, Option.bind, genSlotAt, long_position d o r n _ len]
  have once : genOnce (genProposed d reg fmt e u) i (past i lift.offers) = none := by
    unfold genOnce
    split <;> first | rfl | exact hn
  exact (lift.link i).trans (by rw [once]; rfl)

theorem parsed_entry {X : Type} (f : Tape X N → Fin N → Bytes)
    (w : Tape X N) (n : ℕ) (k : Key Bytes) (a : Answer X)
    (h : (k,a) ∈ logAt (fun w i => parse d fmt (f w i)) w n) : ∃ x, k = parse d fmt x := by
  induction n with
  | zero => contradiction
  | succ n ih =>
    rw [logAt] at h
    split at h
    · unfold next at h
      split at h
      · exact ih h
      rw [List.mem_cons] at h
      exact h.elim (fun he => ⟨_,(Prod.mk.inj he).1⟩) ih
    · exact ih h

theorem lift_tree (lift : GenLift d reg fmt e u N z l) (k : Key Bytes) (r : Digest)
    (ht : treeKey k) :
    (∃ x, (k,r,x) ∈ l) ↔ ∃ y, (k,r,y) ∈ byteLog d fmt z := by
  have key (x : Bytes) (hx : k = parse d fmt x) :
      (∃ v, (k,r,v) ∈ l) ↔ (x,r) ∈ z := by
    have len := tree_length reg (hx ▸ ht : treeKey (parse d fmt x))
    have h := history_log u lift.offers lift.calls d fmt x
      (fun i hi => long_reply lift i (hi.symm ▸ len)) N le_rfl r
    rw [history_full, lift.byteLog] at h
    unfold logPrefix at h
    rw [lift.groupedLog] at h
    rw [hx]
    exact h
  constructor
  · rintro ⟨v,hv⟩
    have h := hv
    rw [← lift.groupedLog] at h
    obtain ⟨x,hx⟩ := parsed_entry (d := d) (fmt := fmt)
      (fun _ i => genRequest u i (past i lift.offers)) lift.calls N _ _ h
    exact ⟨(), List.mem_map.mpr ⟨(x,r),(key x hx).mp ⟨v,hv⟩, by simp [hx]⟩⟩
  · rintro ⟨y,hy⟩
    obtain ⟨⟨x,v⟩,hx,he⟩ := List.mem_map.mp hy
    obtain ⟨hk,hv,_⟩ := by simpa only [Prod.mk.injEq] using he
    subst v
    exact (key x hk.symm).mpr hx

#print axioms long_reply
#print axioms lift_tree
end StarkGen.FiatShamir.Discharge.Rust
