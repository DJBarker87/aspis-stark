import StarkGen.Bytecode.Program

namespace StarkGen.Bytecode

variable {d : Description} {E : Type} [Field E]

def noSum : Instr → Bool
  | .emitsum _ => false
  | _ => true

def noLookup : Instr → Bool
  | .logup .. => false
  | _ => true

def operands (lr : LogupRec) := [lr.act, lr.h₁, lr.h₂]

def suffix (n : ℕ) (lr : LogupRec) (m m2 na c hc s : ℕ) : List Instr :=
  [.ldch m (n+5), .sqr m2 m, .sub na 1 lr.act, .fma c m2 na m,
    .fma hc m2 lr.h₂ lr.h₁, .mul s c hc, .emitsum s]

structure TailOk (lr : LogupRec) (m m2 na c hc : ℕ) : Prop where
  untouched : ∀ r ∈ operands lr, r ≠ m ∧ r ≠ m2 ∧ r ≠ na ∧ r ≠ c ∧ r ≠ hc
  diff : m2 ≠ m ∧ na ≠ m ∧ na ≠ m2 ∧ c ≠ m2 ∧ hc ≠ c

def body (d : Description) := d.code.take (d.code.length - 7)

theorem tail_shape (h : s9 d = true) (ht : d.tables.length ≠ 0) :
    ∃ lr m m2 na c hc s, logupRec d = some lr ∧
      d.code = body d ++ suffix d.shape.n lr m m2 na c hc s ∧
      TailOk lr m m2 na c hc ∧ (body d).all noSum = true ∧
      ((body d).reverse.takeWhile noLookup).all
        (fun i => disjointL (writes i) (operands lr)) = true := by
  have h := (Bool.and_eq_true _ _ |>.mp h).1
  simp only [tailOk, ht, ite_false] at h
  split at h
  · rename_i high low act h₁ h₂ tbl z col sep m i m2 m' na one act' c m2' na' m'' hc m2'' h₂' h₁' s c' hc' s' hl hd
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hs, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩,
      rfl⟩, rfl⟩, hu⟩, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, hp⟩ := h
    refine ⟨_, m'', m2'', na', c', hc', s', hl, ?_, ⟨?_, ?_⟩, hs, hp⟩
    · exact (List.take_append_drop (d.code.length - 7) d.code).symm.trans (congrArg (body d ++ ·) hd)
    · intro r hr
      have := List.all_eq_true.mp hu r hr
      simp only [Bool.and_eq_true, decide_eq_true_eq] at this
      exact ⟨this.1.1.1.1,this.1.1.1.2,this.1.1.2,this.1.2,this.2⟩
    · exact ⟨h1,h2,h3,h4,h5⟩
  · contradiction

theorem unchanged_ss (d : Description) (e : Env E) (l : List Instr) (h : l.all noSum = true)
    (s : State E) : (l.foldl (step d e) s).ss = s.ss := by
  induction l generalizing s with
  | nil => rfl
  | cons ins l ih =>
    simp only [List.all_cons, Bool.and_eq_true] at h
    rw [List.foldl_cons, ih h.2, ss_step]
    cases ins <;> first | rfl | cases h.1

theorem fixed_one (d : Description) (e : Env E) (l : List Instr) (w : Walk)
    (hw : (l.foldl (walkStep d) w).ok = true) (s : State E) :
    (l.foldl (step d e) s).regs 1 = s.regs 1 := by
  induction l generalizing w s with
  | nil => rfl
  | cons ins l ih =>
    simp only [List.foldl_cons] at hw ⊢
    rw [ih _ hw]
    apply step_frame
    have h := foldl_walk_ok l _ hw
    simp only [walkStep, walkGood, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
    intro h1
    exact (h.2.1.1.1.2 1 h1).2 rfl

theorem suffix_eval (d : Description) (e : Env E) (q : State E) (hone : q.regs 1 = 1)
    (lr : LogupRec) (m m2 na c hc s : ℕ) (h : TailOk lr m m2 na c hc)
    (hm : 1 ≠ m) (hm2 : 1 ≠ m2) :
    ((suffix d.shape.n lr m m2 na c hc s).foldl (step d e) q).ss =
    q.ss ++ [(e.ch (d.shape.n + 5) ^ 2 * (1 - q.regs lr.act) + e.ch (d.shape.n + 5)) *
      (e.ch (d.shape.n + 5) ^ 2 * q.regs lr.h₂ + q.regs lr.h₁)] := by
  obtain ⟨hU,h21,hn1,hn2,hc2,hhc⟩ := h
  obtain ⟨ha1,ha2,_,_,_⟩ := hU lr.act (by simp [operands])
  obtain ⟨hx1,hx2,hxn,hxc,_⟩ := hU lr.h₁ (by simp [operands])
  obtain ⟨hy1,hy2,hyn,hyc,_⟩ := hU lr.h₂ (by simp [operands])
  simp only [suffix, List.foldl_cons, List.foldl_nil, step, State.set, Function.update_self,
    Function.update_of_ne ha1, Function.update_of_ne ha2, Function.update_of_ne hx1,
    Function.update_of_ne hx2, Function.update_of_ne hxn, Function.update_of_ne hxc,
    Function.update_of_ne hy1, Function.update_of_ne hy2, Function.update_of_ne hyn,
    Function.update_of_ne hyc, Function.update_of_ne (Ne.symm h21),
    Function.update_of_ne (Ne.symm hn1), Function.update_of_ne (Ne.symm hn2),
    Function.update_of_ne (Ne.symm hc2), Function.update_of_ne (Ne.symm hhc), Function.update_of_ne hm, Function.update_of_ne hm2, hone]

theorem walk_valid (hv : validOk d = true) : (walk d).ok = true := by
  simp only [validOk, Bool.and_eq_true] at hv
  tauto

theorem prefix_valid (hv : validOk d = true) {l k : List Instr} (e : d.code = l ++ k) :
    (l.foldl (walkStep d) Walk.init).ok = true := by
  have h := walk_valid hv
  rw [walk, e, List.foldl_append] at h
  exact foldl_walk_ok _ _ h

theorem one_free (hv : validOk d = true) {ins : Instr} (hi : ins ∈ d.code) : 1 ∉ writes ins := by
  obtain ⟨l,k,he⟩ := List.append_of_mem hi
  have h := prefix_valid hv (l := l ++ [ins]) (k := k) (by simpa using he)
  rw [List.foldl_append, List.foldl_cons, List.foldl_nil] at h
  simp only [walkStep, walkGood, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  exact fun hw => (h.2.1.1.1.2 1 hw).2 rfl

/-- The actual sum term, allowing the destination of MUL to alias a helper. -/
theorem sum_eval (hv : validOk d = true) (h9 : s9 d = true) (ht : d.tables.length ≠ 0)
    (e : Env E) :
    let μ := e.ch (d.shape.n + 5)
    let f := helperTerm d (beforeTail d e).regs
    (run d e).ss.sum = f 0 * μ + f 1 * μ^2 + f 2 * μ^3 + f 3 * μ^4 := by
  obtain ⟨lr,m,m2,na,c,hc,s,hl,he,h,hs,_⟩ := tail_shape h9 ht
  have hm : 1 ≠ m := fun eq => one_free hv (ins := .ldch m (d.shape.n+5))
    (by rw [he]; simp [suffix]) (by simpa [writes] using eq)
  have hm2 : 1 ≠ m2 := fun eq => one_free hv (ins := .sqr m2 m)
    (by rw [he]; simp [suffix]) (by simpa [writes] using eq)
  have h1 := fixed_one d e _ _ (prefix_valid hv he) State.init
  have es : (beforeTail d e).ss = [] := unchanged_ss d e (body d) hs State.init
  have er : run d e = (suffix d.shape.n lr m m2 na c hc s).foldl (step d e) (beforeTail d e) := by
    rw [run, he, List.foldl_append]; rfl
  intro μ f
  rw [er, suffix_eval d e (beforeTail d e) h1 _ _ _ _ _ _ _ h hm hm2, es]
  simp [f, helperTerm, hl, μ]
  ring

#print axioms sum_eval
end StarkGen.Bytecode
