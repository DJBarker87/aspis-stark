import StarkGen.Bytecode.Tail

namespace StarkGen.Bytecode
variable {d : Description} {E : Type} [Field E]

def countLU (l : List Instr) := (l.filter fun i => !noLookup i).length

theorem count_append (l k : List Instr) : countLU (l ++ k) = countLU l + countLU k := by
  simp [countLU]

theorem count_eq (d : Description) (l : List Instr) (w : ScopeWalk) :
    (l.foldl (scopeStep d) w).nLogup = w.nLogup + countLU l := by
  induction l generalizing w with
  | nil => rfl
  | cons i l ih =>
    rw [List.foldl_cons, ih]
    cases i <;> simp only [scopeStep, countLU, List.filter_cons, noLookup, Bool.not_true,
      Bool.not_false, Bool.false_eq_true, ite_false, ite_true, List.length_cons]
    · split <;> rfl
    · omega

theorem helpers_eq (l : List Instr) (w : Walk) (h : countLU l = 0) :
    (l.foldl (walkStep d) w).helpers = w.helpers := by
  induction l generalizing w with
  | nil => rfl
  | cons i l ih =>
    rw [show i :: l = [i] ++ l by rfl, count_append] at h
    rw [List.foldl_cons, ih _ (by omega)]
    cases i <;> first | rfl | simp [countLU, noLookup] at h

theorem count_split (l : List Instr) (h : countLU l = 1) :
    ∃ pre post dst tb z hi lo act reps, l = pre ++ .logup dst tb z hi lo act reps :: post ∧
      countLU pre = 0 ∧ countLU post = 0 := by
  have hex : ∃ i ∈ l, (!noLookup i) = true := by
    obtain ⟨i,hi⟩ := List.exists_mem_of_ne_nil (l := l.filter (fun i => !noLookup i))
      (by intro hn; unfold countLU at h; rw [hn] at h; cases h)
    exact ⟨i,List.mem_filter.mp hi⟩
  obtain ⟨i,hi,he⟩ := hex
  obtain ⟨pre,post,rfl⟩ := List.append_of_mem hi
  cases i <;> try cases he
  case logup dst tb z high low act reps =>
    refine ⟨pre,post,dst,tb,z,high,low,act,reps,rfl,?_⟩
    rw [count_append] at h
    simp only [countLU, List.filter_cons, noLookup, Bool.not_false, ite_true, List.length_cons] at h ⊢
    omega

theorem lookup_count (hs : scopeOk d = true) (ht : d.tables.length ≠ 0) : countLU d.code = 1 := by
  simp only [scopeOk, Bool.and_eq_true, ht, beq_iff_eq, Bool.or_eq_true] at hs
  have he : (scopeWalk d).nLogup = 1 := by tauto
  simpa only [scopeWalk, count_eq, ScopeWalk.init, Nat.zero_add] using he

theorem no_lookup (l : List Instr) (h : countLU l = 0) : ∀ i ∈ l, noLookup i = true := by
  intro i hi
  by_contra hf
  have hm : i ∈ l.filter (fun i => !noLookup i) := List.mem_filter.mpr ⟨hi,by simp [hf]⟩
  exact (List.ne_nil_of_mem hm) (List.length_eq_zero_iff.mp h)

def tags (d : Description) (l : List Instr) := l.foldl (scope'Step d) ScopeWalk'.init
def execList (d : Description) (l : List Instr) (e : Env E) := l.foldl (step d e) State.init

/-- A register or lane with a lookup tag contains the corresponding output. -/
structure Captured (s : ScopeWalk') (q : State E) (R : ℕ → E → Prop) : Prop where
  reg : ∀ r j, s.tag r = .logup j → R j (q.regs r)
  len : q.cs.length = s.lanes.length
  lane : ∀ k j, s.lanes[k]? = some (.logup j) → R j (q.cs.getD k 0)

theorem captured_init (R : ℕ → E → Prop) :
    Captured ScopeWalk'.init State.init R := by
  refine ⟨fun r j h => ?_,rfl,fun k j h => ?_⟩
  · simp only [ScopeWalk'.init] at h; split at h <;> contradiction
  · simp [ScopeWalk'.init] at h

theorem lookup_frame (s : ScopeWalk') (i : Instr) (hn : noLookup i = true) (r j : ℕ)
    (ht : (scope'Step d s i).tag r = .logup j) : r ∉ writes i ∧ s.tag r = .logup j := by
  cases i <;> try cases hn
  all_goals
    simp only [scope'Step, setTagC, setTagB, writes, mem_blockList] at ht ⊢
    (try split_ifs at ht)
    all_goals simp_all

theorem capture_step {s : ScopeWalk'} {q : State E} {R : ℕ → E → Prop} (h : Captured s q R)
    (d : Description) (e : Env E) (i : Instr) (hn : noLookup i = true) :
    Captured (scope'Step d s i) (step d e q i) R := by
  refine ⟨fun r j ht => ?_,?_,fun k j hk => ?_⟩
  · obtain ⟨hw,hr⟩ := lookup_frame s i hn _ _ ht
    rw [step_frame _ _ _ _ _ hw]
    exact h.reg _ _ hr
  · rw [lanes_step,cs_step]; cases i <;> simp [h.len]
  · rw [lanes_step] at hk
    rw [cs_step]
    cases i with
    | emit a =>
      simp only at hk ⊢
      rw [List.getD_eq_getElem?_getD]
      by_cases hm : k < s.lanes.length
      · rw [List.getElem?_append_left hm] at hk
        rw [List.getElem?_append_left (by rw [h.len]; exact hm), ← List.getD_eq_getElem?_getD]
        exact h.lane k j hk
      · rw [List.getElem?_append_right (by omega)] at hk
        rw [List.getElem?_append_right (by rw [h.len]; omega), h.len]
        cases he : k - s.lanes.length with
        | zero =>
          simp only [he,List.getElem?_cons_zero,Option.some.injEq] at hk
          exact h.reg a j hk
        | succ m => simp [he] at hk
    | _ => exact h.lane k j hk

theorem capture_fold {s : ScopeWalk'} {q : State E} {R : ℕ → E → Prop} (h : Captured s q R)
    (d : Description) (e : Env E) (l : List Instr) (hn : countLU l = 0) :
    Captured (l.foldl (scope'Step d) s) (l.foldl (step d e) q) R := by
  induction l generalizing s q with
  | nil => exact h
  | cons i l ih =>
    have h0 := no_lookup _ hn i List.mem_cons_self
    rw [show i::l = [i] ++ l by rfl, count_append] at hn
    exact ih (capture_step h d e i h0) (by omega)

structure Site where
  pre : List Instr
  post : List Instr
  dst : ℕ
  tb : ℕ
  z : ℕ
  hi : ℕ
  lo : ℕ
  act : ℕ
  reps : List Rep

namespace Site
variable (a : Site)
def ins : Instr := .logup a.dst a.tb a.z a.hi a.lo a.act a.reps
def recOf (d : Description) : LogupRec :=
  ⟨a.hi,a.lo,a.act,(a.reps.getD 0 default).h,(a.reps.getD 1 default).h,a.tb,a.z,
    (fun k => colOf (tags d a.pre).tag (a.z + k)), helperPair d (tags d a.pre).tag a.reps⟩

def good (d : Description) :=
  logupGood d (tags d a.pre).tag a.tb a.z a.hi a.lo a.act a.reps = true

def out (d : Description) (e : Env E) (j : ℕ) : E :=
  let q := (execList d a.pre e).regs
  let r := a.reps.getD j default
  logupOut (d.table a.tb) e (fun k => q (a.z+k)) (fun k => q (a.hi+k))
    (fun k => q (a.lo+k)) (q a.act) (q r.lam) (q r.chi) (q r.h)

structure Unique (d : Description) : Prop where
  code : d.code = a.pre ++ a.ins :: a.post
  pre : countLU a.pre = 0
  post : countLU a.post = 0

theorem captured (hu : a.Unique d) (e : Env E) :
    Captured (scope'Walk d) (run d e) (fun j v => a.good d ∧ v = a.out d e j) := by
  have h := capture_fold (captured_init (E := E) (fun _ _ => False)) d e a.pre hu.pre
  rw [scope'Walk,run,hu.code,List.foldl_append,List.foldl_append,List.foldl_cons,List.foldl_cons]
  refine capture_fold ?_ _ _ _ hu.post
  refine ⟨fun r j ht => ?_,h.len,fun k j hk => False.elim (h.lane k j hk)⟩
  simp only [ins, scope'Step, setTagB] at ht
  split at ht
  · rename_i hr
    split at ht
    · rename_i hg
      cases ht
      refine ⟨hg,?_⟩
      simp only [ins, step, State.setBlock, hr, ite_true]
      rfl
    · contradiction
  · exact False.elim (h.reg _ _ ht)

theorem record (hu : a.Unique d) : logupRec d = some (a.recOf d) := by
  have aux (l : List Instr) (hn : countLU l = 0) (s : ScopeWalk') :
      (l.foldl (scope'Step d) s).logup = s.logup := by
    induction l generalizing s with
    | nil => rfl
    | cons i l ih =>
      have h0 := no_lookup _ hn i List.mem_cons_self
      rw [show i::l = [i] ++ l by rfl, count_append] at hn
      rw [List.foldl_cons, ih (by omega)]
      cases i <;> first | rfl | cases h0
  rw [logupRec, scope'Walk, hu.code, List.foldl_append, List.foldl_cons, aux _ hu.post]
  rfl

theorem lanes (hu : a.Unique d) (h8 : s8 d = true) (ht : d.tables.length ≠ 0) (e : Env E) :
    let k := (scope'Walk d).lanes.length - 2
    a.good d ∧ (run d e).cs.getD k 0 = a.out d e 0 ∧ (run d e).cs.getD (k+1) 0 = a.out d e 1 := by
  simp only [s8, ht, ite_false, Bool.and_eq_true, beq_iff_eq] at h8
  have h := a.captured hu e
  have hx := congrArg (fun l => l[0]?) h8.2
  have hy := congrArg (fun l => l[1]?) h8.2
  simp only [List.getElem?_drop, Nat.add_zero] at hx hy
  exact ⟨(h.lane _ 0 hx).1, (h.lane _ 0 hx).2, (h.lane _ 1 hy).2⟩

theorem helper_count (hu : a.Unique d) (hg : a.good d) (hv : validOk d = true) :
    (cfgOf d).helpers = 4 := by
  have hlen : a.reps.length = 2 := by
    simp only [good,logupGood,Bool.and_eq_true,beq_iff_eq] at hg
    exact hg.2.1
  have h : d.protocol.helpers = (walk d).helpers := by
    simp only [validOk,Bool.and_eq_true,beq_iff_eq] at hv
    exact hv.1.1.2
  change d.protocol.helpers = 4
  rw [h,walk,hu.code,List.foldl_append,List.foldl_cons,helpers_eq _ _ hu.post]
  change (a.pre.foldl (walkStep d) Walk.init).helpers + 2 * a.reps.length = 4
  rw [helpers_eq _ _ hu.pre, hlen]
  rfl

end Site

#print axioms Site.lanes
end StarkGen.Bytecode
