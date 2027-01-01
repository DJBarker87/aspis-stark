import StarkGen.Bytecode.Registered

/-! Semantics of version 2 after decoding. -/
namespace StarkGen.Bytecode

variable {F : Type} [CommRing F] (d : Description) (e : Env F) (s : State F)

/-- Expand each term to a selection between a register and zero, followed
by scalar multiplication. Every source is read before the destination write. -/
def selected (q : ℕ × SRef × Gate) : F :=
  match q.2.2 with
  | .always => s.regs q.1
  | .ifOne p => if e.bit p then s.regs q.1 else 0
  | .ifZero p => if e.bit p then 0 else s.regs q.1

theorem lanes_expansion (dst : ℕ) (ts : List (ℕ × SRef × Gate)) :
    step d e s (.lanes dst ts) =
      s.set dst (ts.map fun q => sref e q.2.1 * selected e s q).sum := by
  unfold step
  refine congrArg (s.set dst) (congrArg List.sum (List.map_congr_left ?_))
  rintro ⟨r,a,g⟩ _
  cases g with
  | always => rfl
  | ifOne p => cases h : e.bit p <;> simp [selected,gateOpen,h]
  | ifZero p => cases h : e.bit p <;> simp [selected,gateOpen,h]

theorem lanes_sum (dst : ℕ) (rs : List ℕ) :
    step d e s (.lanes dst (rs.map (fun r => (r,.const 1,.always)))) =
    step d e s (.sum dst rs) := by
  simp [step,List.map_map,Function.comp_def,gateOpen,sref]

theorem lanes_linc (dst : ℕ) (ts : List (ℕ × SRef)) :
    step d e s (.lanes dst (ts.map (fun q => (q.1,q.2,.always)))) =
    step d e s (.linc dst ts) := by
  simp [step,List.map_map,Function.comp_def,gateOpen]

def RunKey.entry (k : RunKey) (v : ℕ × ℕ) : Entry :=
  ⟨k.side,v.1,k.lo,v.2,k.window,k.cond,k.condPub⟩

def CopyRun.expand (r : CopyRun) := r.items.map r.key.entry

theorem expand_push (u : Entry) (rs : List CopyRun) :
    (pushEntry u rs).flatMap CopyRun.expand = u :: rs.flatMap CopyRun.expand := by
  cases rs with
  | nil => rfl
  | cons r rs =>
    simp only [pushEntry]
    split
    · rename_i h
      simp only [List.flatMap_cons,CopyRun.expand,List.map_cons, List.cons_append,← h]
      rfl
    · rfl

theorem compile_entries (tb : Table) :
    ((compileRuns tb).flatMap CopyRun.expand).Perm tb.entries := by
  have h (xs : List Entry) : (xs.foldr pushEntry []).flatMap CopyRun.expand = xs := by
    induction xs with
    | nil => rfl
    | cons u xs ih => rw [List.foldr_cons,expand_push,ih]
  rw [compileRuns,h]
  exact List.mergeSort_perm _ _

theorem registered_schedule (h : Registered d) (hr : d.runs = true) :
    d.schedule = d.tables.map compileRuns := by
  have hv := h.1
  simp only [validOk,formatOk,Bool.and_eq_true,hr,ite_true,decide_eq_true_eq] at hv
  tauto

theorem tampered_schedule (hr : d.runs = true) (bad : d.schedule ≠ d.tables.map compileRuns) :
    ¬ Registered d := fun h => bad (registered_schedule d h hr)

def runSide (rs : List CopyRun) (f : Entry → F) (side : ℕ) :=
  (rs.map (fun r => ((r.expand.filter (fun u => u.side = side)).map f).sum)).sum

theorem side_eq (tb : Table) (side : ℕ) (f : Entry → F) :
    runSide (compileRuns tb) f side = sideV tb f side := by
  have eq (rs : List CopyRun) : runSide rs f side =
      (((rs.flatMap CopyRun.expand).filter (fun u => u.side = side)).map f).sum := by
    induction rs with
    | nil => simp [runSide]
    | cons r rs ih =>
      unfold runSide at *
      simp only [List.flatMap_cons,List.filter_append,List.map_append,List.map_cons,
        List.sum_cons,List.sum_append,ih]
  rw [eq]
  exact (((compile_entries tb).filter _).map f).sum_eq

theorem registered_logup {tb : Table} {rs : List CopyRun} {j : ℕ}
    (h : Registered d) (hr : d.runs = true) (ht : d.tables[j]? = some tb)
    (hs : d.schedule[j]? = some rs) (z hi lo : ℕ → F) (act lam chi v : F) :
    logupFinal tb (runSide rs (entryVal tb z hi lo lam))
      (runSide rs (fun a => hi a.block * lo a.lo * condVal e a)) act chi v =
      logupOut tb e z hi lo act lam chi v := by
  rw [registered_schedule d h hr,List.getElem?_map,ht,Option.map_some] at hs
  cases hs
  have eq : runSide (F := F) (compileRuns tb) = sideV tb :=
    funext fun f => funext fun i => side_eq tb i f
  rw [eq]; rfl

#print axioms lanes_expansion
#print axioms lanes_sum
#print axioms lanes_linc
#print axioms compile_entries
#print axioms registered_schedule
#print axioms tampered_schedule
#print axioms registered_logup
end StarkGen.Bytecode
