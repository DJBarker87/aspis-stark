import StarkGen.Bytecode.PaymentCopy
namespace StarkGen.Bytecode.Payment
noncomputable section
variable {E : Type} [Field E] (e : Env E)
local notation "pay" => payment_description

/-- Ordered packed-lane destinations in payment_air. -/
def destinations : List ℕ :=
  [346,193,195,198,199,202,256,257,259,260,261,263,
   325,326,327,328,329,330,331,332,341,416,419,438]

def packedLanes := destinations.map (middle e).regs
def lanes := List.ofFn (posLanes e) ++ packedLanes e ++ [copyLane e 0,copyLane e 1]

private def outputs := List.ofFn (fun i : Fin 7 => 160+i.val) ++ destinations ++ [444,445]
private theorem emits : emit = outputs.map Instr.emit := by rfl

private theorem emit_fold (xs : List ℕ) (q : State E) :
    (xs.map Instr.emit).foldl (step pay e) q = {q with cs := q.cs ++ xs.map q.regs} := by
  induction xs generalizing q with
  | nil => simp
  | cons i xs ih => simp only [List.map_cons,List.foldl_cons,ih,step,List.append_assoc,
      List.singleton_append]

private theorem before : beforeTail pay e = emit.foldl (step pay e) (finish e) := by
  let front := loads ++ poseidon ++ packed ++ lookup ++ emit
  have h : payment_description.code = front ++ tail := rfl
  have he : payment_description.code.length - 7 = front.length := by
    rw [h,List.length_append,show tail.length = 7 by rfl,Nat.add_sub_cancel]
  rw [beforeTail,he,h,List.take_left]
  unfold front
  rw [List.foldl_append,List.foldl_append,List.foldl_append]
  rfl

theorem payment_helpers (reg : Registered pay) (j : ℕ) :
    helperTerm pay (beforeTail pay e).regs j =
      if j = 0 then e.claims 0 27 else if j = 1 then (1-active e) * e.claims 0 27
      else if j = 2 then e.claims 0 28 else if j = 3 then (1-active e) * e.claims 0 28 else 0 := by
  rw [before,emits,emit_fold,helperTerm,site.record unique]
  simp only [Site.recOf,site,List.getD,List.getElem?_cons_zero,List.getElem?_cons_succ,Option.getD_some]
  rw [finish_reg _ 77 (by omega),finish_reg _ 78 (by omega),finish_reg _ 439 (by omega),
    helper₁,helper₂,loaded_act e reg]

private theorem out_packed : destinations.map (finish e).regs = packedLanes e := by
  have h : destinations.all (fun x => x < 439) = true := rfl
  refine List.map_congr_left fun i hi => ?_
  have lt : i < 439 := of_decide_eq_true (List.all_eq_true.mp h _ hi)
  rw [finish_reg _ _ (by omega),loaded_reg _ _ lt]

theorem payment_lanes (reg : Registered pay) : (run pay e).cs = lanes e := by
  have h : run pay e = tail.foldl (step pay e) (beforeTail pay e) := by
    rw [before,run,show payment_description.code = (loads ++ poseidon ++ packed ++ lookup ++ emit) ++ tail by rfl,
      List.foldl_append,List.foldl_append,List.foldl_append,List.foldl_append]
    rfl
  have same (q : State E) : (tail.foldl (step pay e) q).cs = q.cs := rfl
  have empty : (finish e).cs = [] := by
    simp only [finish,lookup,List.foldl_cons,List.foldl_nil,cs_step]
    exact (middle_outputs e).1
  have pos : (fun i : Fin 7 => (finish e).regs (160+i.val)) = posLanes e := by
    funext i
    rw [finish_reg e _ (by omega),loaded_reg e _ (by omega),pos_lane]
  rw [h,same,before,emits,emit_fold]
  simp only [empty,List.nil_append,outputs,List.map_append,List.map_ofFn,List.map_cons,
    List.map_nil,out_packed,(copy_lanes e reg).1,(copy_lanes e reg).2,Function.comp_def,pos,lanes]

theorem payment_result (reg : Registered pay) (scope : Scope pay) :
    result pay e = eqZeta pay e * combine (e.ch 4) (lanes e) +
      (e.claims 0 27 * e.ch 15 + (1-active e) * e.claims 0 27 * e.ch 15^2 +
       e.claims 0 28 * e.ch 15^3 + (1-active e) * e.claims 0 28 * e.ch 15^4) := by
  rw [result,payment_lanes e reg,sum_eval reg.1 scope.2.1 (by change 1 ≠ 0; omega)]
  simp only [payment_helpers e reg]
  rfl

#print axioms payment_helpers
#print axioms payment_lanes
#print axioms payment_result
end
end StarkGen.Bytecode.Payment
