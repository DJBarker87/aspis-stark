import StarkGen.Bytecode.Cube

open Finset
noncomputable section
namespace StarkGen.Bytecode
variable {E : Type} [Field E] {d : Description}

def selHi (d : Description) (e : Env E) (nl : ℕ) := selprodAt e.alpha 0 (d.shape.n - nl)
def selLo (d : Description) (e : Env E) (nl : ℕ) := selprodAt e.alpha (d.shape.n - nl) nl

def selSet (d : Description) (e : Env E) (s : RowSet) :=
  (s.groups.map fun g =>
    (g.hi.map (selHi d e s.nl)).sum * (g.lo.map (selLo d e s.nl)).sum).sum

def denotes (d : Description) (e : Env E) (v : E) : Tag → Prop
  | .col c o => v = e.claims o c ∧ o < d.shape.nOpen
  | .ch i => v = e.ch i
  | .selprod f l i => v = selprodAt e.alpha f l i
  | .selsum s => v = selSet d e (d.rowSets.getD s default) ∧ s < d.rowSets.length
  | _ => True

def Tracked (d : Description) (e : Env E) (w : ScopeWalk') (q : State E) :=
  ∀ r, denotes d e (q.regs r) (w.tag r)

theorem tracked_blocks {e : Env E} {w : ScopeWalk'} {q : State E} (h : Tracked d e w q)
    {nl hi lo : ℕ} (hb : blocksOk d w.tag nl hi lo = true) :
    (∀ k < 2^(d.shape.n-nl), q.regs (hi+k) = selHi d e nl k) ∧
    (∀ k < 2^nl, q.regs (lo+k) = selLo d e nl k) := by
  simp only [blocksOk,Bool.and_eq_true,List.all_eq_true,List.mem_range,beq_iff_eq] at hb
  constructor
  · intro k hk; have hm := h (hi+k); rw [hb.1 _ hk] at hm; exact hm
  · intro k hk; have hm := h (lo+k); rw [hb.2 _ hk] at hm; exact hm

theorem tracked_sum (hv : validOk d = true) {e : Env E} {w : ScopeWalk'} {q : State E}
    (h : Tracked d e w q) {s hi lo : ℕ} (hs : s < d.rowSets.length)
    (hb : selectorBlocks d w.tag (d.setNl s) hi lo = true) :
    ((d.rowSets.getD s default).groups.map fun g =>
      (g.hi.map fun k => q.regs (hi+k)).sum * (g.lo.map fun k => q.regs (lo+k)).sum).sum =
      selSet d e (d.rowSets.getD s default) := by
  have hg := valid_rowSets hv (d.rowSets.getD s default)
    (by rw [List.getD_eq_getElem _ _ hs]; exact List.getElem_mem hs)
  simp only [rowSetOk, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hg
  simp only [selectorBlocks, Bool.and_eq_true] at hb
  obtain ⟨hh,hl⟩ := tracked_blocks h hb.2
  refine congrArg List.sum (List.map_congr_left fun g hgm => ?_)
  obtain ⟨⟨⟨⟨⟨_, _⟩, hlo⟩, _⟩, _⟩, hhi⟩ := hg.1.1.2 g hgm
  exact congrArg₂ (· * ·) (congrArg List.sum (List.map_congr_left fun k hk => hh _ (hhi k hk)))
    (congrArg List.sum (List.map_congr_left fun k hk => hl _ (hlo k hk)))

theorem tag_frame (d : Description) (w : ScopeWalk') (i : Instr) (r : ℕ) (hr : r ∉ writes i) :
    (scope'Step d w i).tag r = w.tag r := by
  cases i <;> simp only [scope'Step,setTagB,setTagC,writes,mem_blockList] at hr ⊢ <;>
    simp_all only [ite_false]

set_option maxHeartbeats 500000 in
theorem tracked_step (hv : validOk d = true) {e : Env E} {w : ScopeWalk'} {q : State E}
    (h : Tracked d e w q) (i : Instr) (ho : operandOk d i = true) :
    Tracked d e (scope'Step d w i) (step d e q i) := by
  intro r
  by_cases hr : r ∈ writes i
  · cases i <;> simp only [writes,mem_blockList,List.mem_singleton,List.not_mem_nil] at hr
    all_goals try contradiction
    all_goals simp only [scope'Step,setTagB,setTagC,writes,mem_blockList,List.mem_singleton,hr,ite_true]
    case ldcol =>
      simp only [operandOk,Bool.and_eq_true,decide_eq_true_eq] at ho
      exact ⟨by simp [step, State.set, hr],ho.2⟩
    case ldcols =>
      simp only [operandOk,Bool.and_eq_true,decide_eq_true_eq] at ho
      exact ⟨by simp [step, State.setBlock, hr],ho.2⟩
    case ldch => simp [denotes, step, State.set, hr]
    case ldchs => simp [denotes, step, State.setBlock, hr]
    case selprod => simp [denotes, step, State.setBlock, hr]
    case selsum t s hi lo =>
      have hs : s < d.rowSets.length := by simpa [operandOk] using ho
      split_ifs
      · exact ⟨by simp only [step,State.set,hr,Function.update_self]; exact tracked_sum hv h hs ‹_›,hs⟩
      all_goals trivial
    all_goals split_ifs <;> trivial
  · rw [tag_frame _ _ _ _ hr,step_frame _ _ _ _ _ hr]
    exact h r

theorem tracked (hv : validOk d = true) (e : Env E) (l : List Instr) (hl : ∀ i ∈ l, i ∈ d.code) :
    Tracked d e (tags d l) (execList d l e) := by
  suffices ∀ w q, Tracked d e w q →
      Tracked d e (l.foldl (scope'Step d) w) (l.foldl (step d e) q) from
    this _ _ (fun r => by simp only [ScopeWalk'.init]; split <;> trivial)
  induction l with
  | nil => exact fun _ _ h => h
  | cons i l ih =>
    intro w q h
    exact ih (fun k hk => hl _ (List.mem_cons_of_mem _ hk)) _ _
      (tracked_step hv h i (valid_operand hv i (hl _ List.mem_cons_self)))

#print axioms tracked
end StarkGen.Bytecode
