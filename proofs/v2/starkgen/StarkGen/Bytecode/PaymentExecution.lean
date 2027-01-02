import StarkGen.Bytecode.PaymentFusion

noncomputable section
namespace StarkGen.Bytecode.Payment.Fusion
local notation "pay" => payment_description
variable {E : Type} [Field E] (reg : Registered pay) (e : Env E)

theorem sameStep : step paymentV2 e = step pay e := by
  funext s i
  cases i <;> rfl

include reg in
theorem sameBlock (xs : List Instr) (hx : xs.all independent = true)
    {s t : State E} (h : Same s t) :
    Same (xs.foldl (step pay e) s) (xs.foldl (step pay e) t) := by
  induction xs generalizing s t with
  | nil => exact h
  | cons i xs ih =>
    simp only [List.all_cons,Bool.and_eq_true] at hx
    exact ih hx.2 (ordinary reg e i hx.1 h)

include reg in
theorem sameLookup {s t : State E} (h : Same s t) :
    Same (step pay e s site.ins) (step pay e t site.ins) := by
  refine ⟨?_,h.cs,h.ss⟩
  intro r hr
  by_cases hw : r ∈ writes site.ins
  · have eq (l c v : E) :
        logupOut table e (fun i => s.regs (2+i)) (fun i => s.regs (79+i))
          (fun i => s.regs (143+i)) (s.regs 439) l c v =
        logupOut table e (fun i => t.regs (2+i)) (fun i => t.regs (79+i))
          (fun i => t.regs (143+i)) (t.regs 439) l c v := by
      rw [h.regs 439 (by omega)]
      apply logupOut_congr (valid_tables reg.1 table List.mem_cons_self)
      · intro i hi; change i < 24 at hi; exact h.regs _ (by omega)
      · intro i hi; change i < 64 at hi; exact h.regs _ (by omega)
      · intro i hi; change i < 16 at hi; exact h.regs _ (by omega)
    have casesR : r = 444 ∨ r = 445 := by
      simp only [site,Site.ins,writes,mem_blockList,List.length_cons,List.length_nil] at hw
      omega
    rcases casesR with rfl | rfl
    · have v := eq (s.regs 440) (s.regs 441) (s.regs 77)
      exact v.trans (by rw [h.regs 440 (by omega),h.regs 441 (by omega),h.regs 77 (by omega)]; rfl)
    · have v := eq (s.regs 442) (s.regs 443) (s.regs 78)
      exact v.trans (by rw [h.regs 442 (by omega),h.regs 443 (by omega),h.regs 78 (by omega)]; rfl)
  · rw [step_frame _ _ _ _ _ hw,step_frame _ _ _ _ _ hw,h.regs _ hr]

private theorem before_eq (d : Description) (front : List Instr) (h : d.code = front ++ tail) :
    beforeTail d e = front.foldl (step d e) State.init := by
  rw [beforeTail,h,List.length_append,show tail.length = 7 by rfl,Nat.add_sub_cancel,List.take_left]

include reg in
theorem before_same : Same (beforeTail pay e) (beforeTail paymentV2 e) := by
  rw [before_eq e pay (loads ++ poseidon ++ packed ++ lookup ++ emit) rfl,
    before_eq e paymentV2 (loads ++ poseidon ++ packedV2 ++ lookup ++ emit) rfl,sameStep]
  simp only [List.foldl_append]
  apply sameBlock reg e emit (Eq.refl true)
  have h := sameBlock reg e [.selsum 439 0 79 143,.ldchs 440 0 4] (Eq.refl true)
    (packed_eq reg e)
  exact sameLookup reg e h

private theorem tail_eq (d : Description) (front : List Instr) (h : d.code = front ++ tail) :
    run d e = tail.foldl (step d e) (beforeTail d e) := by
  rw [before_eq e d front h,run,h,List.foldl_append]

include reg in
theorem run_same : Same (run pay e) (run paymentV2 e) := by
  rw [tail_eq e pay (loads ++ poseidon ++ packed ++ lookup ++ emit) rfl,
    tail_eq e paymentV2 (loads ++ poseidon ++ packedV2 ++ lookup ++ emit) rfl,sameStep]
  exact sameBlock reg e tail (Eq.refl true) (before_same reg e)

#print axioms run_same
end StarkGen.Bytecode.Payment.Fusion
