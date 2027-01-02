import StarkGen.Bytecode.Lookup

namespace StarkGen.Bytecode
variable {d : Description} {E : Type} [Field E]

theorem write_disjoint (hv : validOk d = true) {i : Instr} (hi : i ∈ d.code)
    (hm : multiOut i = true) {x : ℕ} (hx : x ∈ reads d i) : x ∉ writes i := by
  obtain ⟨l,k,he⟩ := List.append_of_mem hi
  have h := prefix_valid hv (l := l ++ [i]) (k := k) (by simpa using he)
  rw [List.foldl_append, List.foldl_cons, List.foldl_nil] at h
  simp only [walkStep,walkGood,hm,Bool.not_true,Bool.false_or,Bool.and_eq_true] at h
  intro hw
  have he' := List.all_eq_true.mp h.2.1.2 x hw
  simp [hx] at he'

theorem preserve_regs (d : Description) (l : List Instr) (e : Env E) (q : State E) (x : ℕ)
    (h : ∀ i ∈ l, x ∉ writes i) : (l.foldl (step d e) q).regs x = q.regs x := by
  induction l generalizing q with
  | nil => rfl
  | cons i l ih =>
    rw [List.foldl_cons, ih _ (fun j hj => h _ (List.mem_cons_of_mem _ hj)),
      step_frame _ _ _ _ _ (h i List.mem_cons_self)]

theorem mem_reverse_tail (l k : List Instr) (hn : countLU l = 0) :
    ∀ i ∈ l, i ∈ (l.reverse ++ k).takeWhile noLookup := by
  have hh : ∀ i ∈ l.reverse, noLookup i = true := by simpa using no_lookup l hn
  have aux (s : List Instr) (h : ∀ i ∈ s, noLookup i = true) :
      ∀ i ∈ s, i ∈ (s ++ k).takeWhile noLookup := by
    induction s with
    | nil => simp
    | cons x s ih =>
      simp only [List.cons_append, List.takeWhile_cons, h x List.mem_cons_self, ite_true]
      intro i hi
      rcases List.mem_cons.mp hi with rfl | hi
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (ih (fun j hj => h j (List.mem_cons_of_mem _ hj)) i hi)
  simpa using aux _ hh

structure Ready (d : Description) (a : Site) : Prop where
  unique : a.Unique d
  good : a.good d
  preserved : ∀ {E : Type} [Field E] (e : Env E) (x : ℕ), x ∈ operands (a.recOf d) →
    (beforeTail d e).regs x = (execList d a.pre e).regs x

theorem ready_site (hv : validOk d = true) (hs : scopeOk d = true)
    (h8 : s8 d = true) (h9 : s9 d = true) (ht : d.tables.length ≠ 0) :
    ∃ a, Ready d a := by
  obtain ⟨lr,m,m2,na,c,hc,s,hl,he,_,_,hp⟩ := tail_shape h9 ht
  let tail := suffix d.shape.n lr m m2 na c hc s
  have ht0 : countLU tail = 0 := rfl
  have count := lookup_count hs ht
  rw [he,count_append,ht0,Nat.add_zero] at count
  obtain ⟨pre,mid,dst,tb,z,hi,lo,act,reps,hm,hpre,hmid⟩ := count_split _ count
  let a : Site := ⟨pre,mid ++ tail,dst,tb,z,hi,lo,act,reps⟩
  have hu : a.Unique d := by
    refine ⟨?_,hpre,?_⟩
    · rw [he,hm,List.append_assoc,List.cons_append]; rfl
    · change countLU (mid ++ tail) = 0
      rw [count_append, hmid, ht0]
  let e0 : Env ℚ := ⟨0,0,fun _ => false,0,0,0⟩
  have hg := (a.lanes hu h8 ht e0).1
  have eq := Option.some.inj (hl.symm.trans (a.record hu))
  have hl2 : reps.length = 2 := by
    have hg' := hg
    simp only [Site.good,logupGood,Bool.and_eq_true,beq_iff_eq] at hg'
    exact hg'.2.1
  refine ⟨a,hu,hg,?_⟩
  intro E _ e x hx
  have hread : x ∈ reads d a.ins := by
    have hrep (j : ℕ) (hj : j < 2) : reps.getD j default ∈ reps := by
      have hj' : j < reps.length := by omega
      rw [List.getD_eq_getElem _ _ hj']; exact List.getElem_mem hj'
    simp only [a,Site.ins,reads,List.mem_append,List.mem_flatMap,List.mem_singleton]
    simp only [a,operands,Site.recOf,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with hx | hx | hx
    · exact Or.inl (Or.inr hx)
    · exact Or.inr ⟨_, hrep 0 (by omega), by simp [hx]⟩
    · exact Or.inr ⟨_, hrep 1 (by omega), by simp [hx]⟩
  have hfree := write_disjoint hv (i := a.ins) (by rw [hu.code]; simp) rfl hread
  have hframe : ∀ i ∈ mid, x ∉ writes i := by
    intro i hi hw
    rw [hm, ← List.singleton_append, ← List.append_assoc, List.reverse_append,eq] at hp
    have hi' := mem_reverse_tail mid (pre ++ [a.ins] |>.reverse) hmid i hi
    have hdis := List.all_eq_true.mp hp i hi'
    have := List.all_eq_true.mp hdis x hw
    simp [hx] at this
  change ((body d).foldl (step d e) State.init).regs x = _
  rw [hm,List.foldl_append,List.foldl_cons,preserve_regs _ _ _ _ _ hframe]
  exact step_frame _ _ _ _ _ hfree

theorem prefix_agree (hv : validOk d = true) (a : Site) (hu : a.Unique d) (e f : Env E)
    (h : EnvAgree d (fun _ => True) (fun _ => False) e f) :
    Inv d (fun _ => True) (fun _ => False) False (tags d a.pre) (execList d a.pre e) (execList d a.pre f) := by
  have hp : ∀ ins ∈ a.pre, posOk d ins := by
    intro ins hi
    have := valid_operand hv ins (by rw [hu.code]; exact List.mem_append_left _ hi)
    cases ins <;> simp_all only [operandOk, posOk, Bool.and_eq_true, decide_eq_true_eq]
  unfold tags execList
  generalize a.pre = l at hp ⊢
  suffices ∀ (w : ScopeWalk') (s t : State E), Inv d (fun _ => True) (fun _ => False) False w s t →
      Inv d (fun _ => True) (fun _ => False) False (l.foldl (scope'Step d) w)
        (l.foldl (step d e) s) (l.foldl (step d f) t) from
    this _ _ _ (inv_init d _ _ _)
  induction l with
  | nil => exact fun _ _ _ h => h
  | cons i l ih =>
    intro w s t hst
    exact ih (fun k hk => hp k (List.mem_cons_of_mem _ hk)) _ _ _
      (inv_step d _ _ _ (fun h => h.elim) _ _ _ h _ _ hst i (hp _ List.mem_cons_self)
        (valid_rowSets hv) (valid_tables hv))

theorem helper_agree (hv : validOk d = true) {a : Site} (ha : Ready d a) (e f : Env E)
    (h : EnvAgree d (fun _ => True) (fun _ => False) e f) (j : ℕ) :
    helperTerm d (beforeTail d e).regs j = helperTerm d (beforeTail d f).regs j := by
  have htag : ∀ r ∈ operands (a.recOf d),
      ((tags d a.pre).tag r).ok d (fun _ => True) (fun _ => False) False := by
    have hg := ha.good
    simp only [Site.good,logupGood,Bool.and_eq_true,List.all_eq_true,List.mem_range] at hg
    obtain ⟨⟨⟨_, hact⟩,_⟩,_,hrep⟩ := hg
    have hh (k : ℕ) (hk : k < 2) :
        ((tags d a.pre).tag (a.reps.getD k default).h).ok d (fun _ => True) (fun _ => False) False := by
      have h1 := (hrep k hk).2
      revert h1; cases (tags d a.pre).tag (a.reps.getD k default).h <;> simp [Tag.ok]
    intro r hr
    simp only [operands,Site.recOf,List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl | rfl | rfl
    · revert hact; cases (tags d a.pre).tag a.act <;> simp [Tag.ok]
    · exact hh 0 (by omega)
    · exact hh 1 (by omega)
  have eq (r : ℕ) (hr : r ∈ operands (a.recOf d)) :
      (beforeTail d e).regs r = (beforeTail d f).regs r := by
    rw [ha.preserved e r hr,ha.preserved f r hr]
    exact (prefix_agree hv _ ha.unique e f h).regs _ (htag _ hr)
  have hf := eq (a.recOf d).act (by simp [operands])
  have h1 := eq (a.recOf d).h₁ (by simp [operands])
  have h2 := eq (a.recOf d).h₂ (by simp [operands])
  simp only [helperTerm,a.record ha.unique,hf,h1,h2]

theorem four_coeff (n : ℕ) (h : n = 4) (f : ℕ → E) (μ : E) :
    (∑ j : Fin n, f j.val * μ ^ (j.val + 1)) =
      f 0 * μ + f 1 * μ^2 + f 2 * μ^3 + f 3 * μ^4 := by
  subst n
  simp [Fin.sum_univ_succ, add_assoc]

theorem no_table_count (hv : validOk d = true) (ht : d.tables.length = 0) :
    (cfgOf d).helpers = 0 := by
  have hn : countLU d.code = 0 := by
    unfold countLU
    rw [List.filter_eq_nil_iff.mpr]
    · rfl
    intro i hi
    have h := valid_operand hv i hi
    cases i <;> simp_all only [operandOk,noLookup,Bool.and_eq_true,decide_eq_true_eq,Nat.not_lt_zero,
      Bool.not_true,Bool.false_eq_true, false_and, not_false_eq_true]
  change d.protocol.helpers = 0
  simp only [validOk,Bool.and_eq_true,beq_iff_eq] at hv
  rw [hv.1.1.2, walk, helpers_eq _ _ hn]; rfl

theorem sum_point (hv : validOk d = true) (hs : scopeOk d = true)
    (h8 : s8 d = true) (h9 : s9 d = true) (e f : Env E)
    (h : EnvAgree d (fun _ => True) (fun _ => False) e f) :
    (run d e).ss.sum = ∑ j : Fin (cfgOf d).helpers,
      helperTerm d (beforeTail d f).regs j.val * e.ch (d.shape.n + 5) ^ (j.val+1) := by
  by_cases ht : d.tables.length = 0
  · have hn : d.code.all noSum = true := by
      have tail := (Bool.and_eq_true _ _ |>.mp h9).1
      simp only [tailOk, ht, ite_true] at tail; exact tail
    rw [run, unchanged_ss _ _ _ hn, no_table_count hv ht]
    simp [State.init]
  · obtain ⟨a, ha⟩ := ready_site hv hs h8 h9 ht
    rw [sum_eval hv h9 ht, four_coeff _ (a.helper_count ha.unique ha.good hv)
      (helperTerm d (beforeTail d f).regs)]
    simp only [helper_agree hv ha e f h]

#print axioms ready_site
#print axioms sum_point
end StarkGen.Bytecode
