import StarkGen.FiatShamir.Discharge.ByteLeaves

/-! Relate byteRun, which retains repeat calls, to the grouped log,
which keeps the first entry for a key. -/
open V2.Sound V2.Sound.RO
open StarkGen.Bytecode
open scoped Classical V2.Sound.Concrete
noncomputable section
namespace StarkGen.FiatShamir.Discharge.Rust

def recordByte (t : Trace) (x : Bytes) (r : Digest) : Trace :=
  (x,(t.lookup x).getD r)::t

theorem byte_snoc (u : User) (n : ℕ) (z : Trace) (w : Words (n+1)) :
    byteRun u (n+1) z w =
      let t := byteRun (fun i => u (i+1)) n z (Fin.init w)
      recordByte t (u 0 t) (w (Fin.last n)) := by
  induction n generalizing z with
  | zero => rfl
  | succ n ih =>
    rw [byteRun, ih]
    rfl

variable {N : ℕ} (u : User) (w : Words N)

def history (n : ℕ) (h : n ≤ N) : Trace :=
  byteRun (fun i => u (N-n+i)) n [] (fun j => w (Fin.castLE h j))

theorem history_step (i : Fin N) :
    history u w (i.val+1) i.isLt =
      recordByte (history u w i.val i.isLt.le) (genRequest u i (past i w)) (w i) := by
  unfold history
  rw [byte_snoc]
  have he : (fun j => u (N-(i.val+1)+(j+1))) = (fun j => u (N-i.val+j)) := by
    funext j
    rw [show N-(i.val+1)+(j+1) = N-i.val+j by omega]
  rw [he, show N-(i.val+1)+0 = N-i.val-1 by omega]
  rfl

theorem history_full : history u w N le_rfl = byteRun u N [] w := by
  simp only [history,Nat.sub_self,zero_add,Fin.castLE_refl]

variable {X : Type} (calls : Tape X N) (d : Description) (fmt : SeedFormat)

def logPrefix (n : ℕ) := logAt (fun _ i => parse d fmt (genRequest u i (past i w))) calls n

theorem log_step (l : Log Bytes X) (x y : Bytes) (a : Answer X) (r : Digest) :
    (∃ v, (parse d fmt x,r,v) ∈ next l (parse d fmt y) a) ↔
    (∃ v, (parse d fmt x,r,v) ∈ l) ∨
      (x = y ∧ (¬ ∃ b, (parse d fmt x,b) ∈ l) ∧ r = a.1) := by
  by_cases h : x = y
  · subst y
    unfold next
    split
    · simp_all
    · rename_i fresh
      rcases a with ⟨v,t⟩
      simp only [fresh, not_false_eq_true, true_and, List.mem_cons, Prod.mk.injEq]
      grind
  · have ne := (distinct d fmt).ne h
    unfold next
    split <;> simp [h,ne]

theorem lookup_mem (z : Trace) (x : Bytes) (r : Digest) (h : z.lookup x = some r) :
    (x,r) ∈ z := by
  induction z with
  | nil => contradiction
  | cons e z ih =>
    obtain ⟨y,v⟩ := e
    by_cases he : x = y
    · subst y
      simp at h
      simp [h]
    · exact List.mem_cons_of_mem _ (ih (by simpa [List.lookup, beq_eq_false_iff_ne.mpr he] using h))

theorem history_lookup (n : ℕ) (hn : n ≤ N) (x : Bytes) (r : Digest) :
    (x,r) ∈ history u w n hn ↔ (history u w n hn).lookup x = some r := by
  induction n with
  | zero => simp [history,byteRun]
  | succ n ih =>
    rw [history_step u w ⟨n,hn⟩]
    generalize genRequest u _ _ = y
    by_cases he : x = y
    · subst y
      simp only [recordByte, List.mem_cons, Prod.mk.injEq, true_and, ih,
        List.lookup, beq_self_eq_true, Option.some.injEq]
      cases (history u w n (by omega)).lookup x <;> simp [eq_comm]
    · simp [recordByte, List.lookup, beq_eq_false_iff_ne.mpr he, he, ih]

theorem history_log (x : Bytes)
    (same : ∀ i : Fin N, genRequest u i (past i w) = x → w i = (calls i).1)
    (n : ℕ) (hn : n ≤ N) (r : Digest) :
    (∃ v, (parse d fmt x,r,v) ∈ logPrefix u w calls d fmt n) ↔
      (x,r) ∈ history u w n hn := by
  induction n generalizing r with
  | zero => simp [logPrefix,logAt,history,byteRun]
  | succ n ih =>
    let i : Fin N := ⟨n,hn⟩
    have old : (∃ b, (parse d fmt x,b) ∈ logPrefix u w calls d fmt n) ↔
        ∃ v, (history u w n i.isLt.le).lookup x = some v := by
      simp only [← history_lookup, ← ih i.isLt.le, Prod.exists]
    have step : logPrefix u w calls d fmt (n+1) =
        next (logPrefix u w calls d fmt n) (parse d fmt (genRequest u i (past i w))) (calls i) :=
      dite_eq_left hn
    rw [step, log_step d fmt, old, ih i.isLt.le, history_step u w i]
    by_cases he : genRequest u i (past i w) = x
    · rw [he, same i he]
      simp only [recordByte, List.mem_cons, Prod.mk.injEq, true_and, history_lookup]
      cases (history u w n i.isLt.le).lookup x <;> simp [eq_comm]
    · simp [recordByte,Ne.symm he]
      rfl

#print axioms history_step
#print axioms history_log
end StarkGen.FiatShamir.Discharge.Rust
