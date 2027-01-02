import StarkGen.FiatShamir.Discharge.LiftLeaves
import StarkGen.FiatShamir.Discharge.Predecessors

/-! The first request for a byte string fixes its answer and its grouped prefix.
The two prefixes can have different lengths because byteRun records repeats. -/
open V2.Sound V2.Sound.RO
open StarkGen.Bytecode
open scoped Classical V2.Sound.Concrete
noncomputable section
namespace StarkGen.FiatShamir.Discharge.Rust

variable {N : ℕ} {u : User} {w : Words N} {i j : Fin N} {x y : Bytes} {a b : Digest}
  {d : Description} {fmt : SeedFormat} {e : Fin orderF ≃ F} {reg : Registered d}
  {z : Trace} {l : Log Bytes (GenRaw (genSchedule d reg e))}

def requestAt (u : User) (w : Words N) (i : Fin N) := genRequest u i (past i w)

def FirstRequest (u : User) (w : Words N) (i : Fin N) (x : Bytes) :=
  requestAt u w i = x ∧ ∀ j < i, requestAt u w j ≠ x

theorem FirstRequest.unique (p : FirstRequest u w i x) (q : FirstRequest u w j x) : i = j := by
  rcases lt_trichotomy i j with h|h|h
  · exact (q.2 i h p.1).elim
  · exact h
  · exact (p.2 j h q.1).elim

theorem requested (n : ℕ) (h : n ≤ N) :
    (∃ r, (x,r) ∈ history u w n h) ↔ ∃ i : Fin N, i.val < n ∧ requestAt u w i = x := by
  induction n with
  | zero => simp [history,byteRun]
  | succ n ih =>
    rw [history_step u w ⟨n,h⟩]
    simp only [recordByte,List.mem_cons,Prod.mk.injEq,exists_or,exists_eq_right,ih]
    constructor
    · rintro (e|⟨i,lt,hi⟩)
      · exact ⟨⟨n,h⟩,Nat.lt_succ_self _,e.symm⟩
      · exact ⟨i,by omega,hi⟩
    · rintro ⟨i,lt,hi⟩
      by_cases he : i.val = n
      · have eq : i = ⟨n,h⟩ := Fin.ext he
        subst i
        exact Or.inl hi.symm
      exact Or.inr ⟨i,by omega,hi⟩

theorem first_reply (n : ℕ) (h : n ≤ N) :
    (history u w n h).lookup x = some a ↔
      ∃ i : Fin N, i.val < n ∧ FirstRequest u w i x ∧ w i = a := by
  induction n with
  | zero => simp [history,byteRun]
  | succ n ih =>
    let i : Fin N := ⟨n,h⟩
    rw [← history_lookup u w (n+1) h]
    rw [history_step u w i]
    simp only [recordByte,List.mem_cons,Prod.mk.injEq]
    rw [history_lookup u w i.val,ih]
    constructor
    · rintro (⟨hx,ha⟩|⟨j,lt,p,eq⟩)
      · change x = requestAt u w i at hx
        subst x
        cases he : (history u w n i.isLt.le).lookup (genRequest u i (past i w)) with
        | none =>
          rw [he,Option.getD_none] at ha
          refine ⟨i,Nat.lt_succ_self _,⟨rfl,fun j lt hj => ?_⟩,ha.symm⟩
          obtain ⟨r,hr⟩ := (requested (u := u) (w := w) n i.isLt.le).mpr ⟨j,lt,hj⟩
          rw [history_lookup] at hr
          rw [requestAt,he] at hr
          contradiction
        | some r =>
          rw [he,Option.getD_some] at ha
          subst r
          obtain ⟨j,lt,p,eq⟩ := ih i.isLt.le |>.mp he
          exact ⟨j,by omega,p,eq⟩
      · exact ⟨j,by omega,p,eq⟩
    · rintro ⟨j,lt,p,eq⟩
      by_cases hj : j.val < n
      · exact Or.inr ⟨j,hj,p,eq⟩
      have ji : j = i := Fin.ext (by change j.val = n; omega)
      subst j
      have hn : (history u w n i.isLt.le).lookup x = none := by
        cases ht : (history u w n i.isLt.le).lookup x with
        | none => rfl
        | some r =>
          obtain ⟨j,hj,hx⟩ := (requested n i.isLt.le).mp ⟨r,lookup_mem _ _ _ ht⟩
          exact (p.2 j hj hx).elim
      have hp : genRequest u i (past i w) = x := p.1
      exact Or.inl ⟨p.1.symm,by rw [hp,hn,Option.getD_none,eq]⟩

#print axioms first_reply

theorem first_of_lookup (v : GenLift d reg fmt e u N z l) (h : z.lookup x = some a) :
    ∃ i, FirstRequest u v.offers i x ∧ v.offers i = a := by
  rw [← v.byteLog, ← history_full,first_reply] at h
  obtain ⟨i,_,p,ha⟩ := h
  exact ⟨i,p,ha⟩

variable {X : Type} (calls : Tape X N)
local notation "prefixLog" => logPrefix u w calls d fmt

theorem prefix_key (n : ℕ) (h : n ≤ N) :
    (∃ a, (parse d fmt x,a) ∈ prefixLog n) ↔
      ∃ j : Fin N, j.val < n ∧ requestAt u w j = x := by
  induction n with
  | zero => simp [logPrefix,logAt]
  | succ n ih =>
    let i : Fin N := ⟨n,h⟩
    have eq : prefixLog (n+1) = next (prefixLog n) (parse d fmt (requestAt u w i)) (calls i) :=
      dite_eq_left h
    have ht : (∃ a, (parse d fmt x,a) ∈ prefixLog (n+1)) ↔
        (∃ a, (parse d fmt x,a) ∈ prefixLog n) ∨ requestAt u w i = x := by
      rw [eq,next]
      split
      · rename_i he
        exact ⟨Or.inl,fun p => p.elim id (fun e => e ▸ he)⟩
      simp only [List.mem_cons,Prod.mk.injEq,exists_or,exists_eq_right,(distinct d fmt).eq_iff]
      exact or_comm.trans (or_congr Iff.rfl eq_comm)
    rw [ht,ih (by omega)]
    constructor
    · rintro (⟨j,hj,p⟩|p)
      · exact ⟨j,by omega,p⟩
      · exact ⟨i,Nat.lt_succ_self _,p⟩
    · rintro ⟨j,hj,p⟩
      by_cases lt : j.val < n
      · exact Or.inl ⟨j,lt,p⟩
      have eq : i = j := Fin.ext (by change n = _; omega)
      exact Or.inr (eq.symm ▸ p)

theorem first_at (p : FirstRequest u w i x) (n : ℕ) (h : i.val < n) (hn : n ≤ N) :
    At (prefixLog n) (prefixLog i.val) (parse d fmt x) (calls i) := by
  induction n with
  | zero => omega
  | succ n ih =>
    let j : Fin N := ⟨n,hn⟩
    have step : prefixLog (n+1) = next (prefixLog n) (parse d fmt (requestAt u w j)) (calls j) :=
      dite_eq_left hn
    rw [step,next]
    by_cases hi : i.val = n
    · subst n
      have eq : j = i := Fin.ext rfl
      have fresh : ¬ ∃ b, (parse d fmt x,b) ∈ prefixLog i.val := by
        intro hb
        obtain ⟨k,hk,he⟩ := (prefix_key calls i.val i.isLt.le).mp hb
        exact p.2 k hk he
      rw [eq,p.1,ite_eq_right fresh]
      exact ⟨[],rfl⟩
    obtain ⟨xs,hx⟩ := ih (by omega) (by omega)
    split
    · exact ⟨xs,hx⟩
    · exact ⟨_ :: xs,by rw [List.cons_append,← hx]⟩

theorem lift_at (v : GenLift d reg fmt e u N z l) (p : FirstRequest u v.offers i x) :
    At l (logPrefix u v.offers v.calls d fmt i.val) (parse d fmt x) (v.calls i) := by
  have h := first_at (d := d) (fmt := fmt) v.calls p N i.isLt le_rfl
  unfold logPrefix at h
  rw [v.groupedLog] at h
  exact h

theorem first_before (v : GenLift d reg fmt e u N z l) (ok : Clean (fun _ _ _ => False) l)
    (p : FirstRequest u v.offers i x) (q : FirstRequest u v.offers j y)
    (hr : (v.calls i).1 ∈ refs (parse d fmt y)) : i < j := by
  obtain ⟨xs,hx⟩ := Exchange.beforeCall (c := ⟨logPrefix u v.offers v.calls d fmt i.val,parse d fmt x,v.calls i⟩) ok (lift_at v q) (lift_at v p) hr
  have mem : ∃ b, (parse d fmt x,b) ∈ logPrefix u v.offers v.calls d fmt j.val :=
    ⟨v.calls i,by rw [hx]; exact List.mem_append_right _ List.mem_cons_self⟩
  obtain ⟨k,hk,he⟩ := (prefix_key v.calls j.val j.isLt.le).mp mem
  by_contra hn
  exact p.2 k (by omega) he

#print axioms first_of_lookup
#print axioms lift_at
#print axioms first_before
end StarkGen.FiatShamir.Discharge.Rust
