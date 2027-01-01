import StarkGen.Bytecode.PaymentFrame

namespace StarkGen.Bytecode.Payment
noncomputable section
variable {E : Type} [Field E] (e : Env E)
local notation "pay" => payment_description

def input := execList pay loads e
def hi := selprodAt e.alpha 0 6
def lo := selprodAt e.alpha 6 4

private theorem reads_at (i : ℕ) :
    (input e).regs i =
      if 143 ≤ i ∧ i < 159 then lo e (i-143)
      else if 79 ≤ i ∧ i < 143 then hi e (i-79)
      else if i = 78 then e.claims 0 28
      else if i = 77 then e.claims 0 27
      else if 53 ≤ i ∧ i < 77 then e.claims 2 (0+(i-53))
      else if 29 ≤ i ∧ i < 53 then e.claims 1 (0+(i-29))
      else if 26 ≤ i ∧ i < 29 then e.claims 0 (24+(i-26))
      else if 2 ≤ i ∧ i < 26 then e.claims 0 (0+(i-2))
      else (State.init : State E).regs i := by
  simp only [input,execList,loads,List.foldl_cons,List.foldl_nil,step,State.setBlock,State.set,
    Function.update_apply,hi,lo]
  rfl

def blockWeight := ((List.range 57).map (hi e)).sum
def posLanes := pos2Out params e.xi (fun i => e.claims 0 i) (fun i => e.claims 1 i)
  (fun i => e.claims 2 i) (fun i => e.claims 0 (24+i.val)) (blockWeight e) (fun i => lo e i) 14

private def weighted := (input e).set 159 (((List.range 57).map fun j => (input e).regs (79+j)).sum)

private theorem original (r : ℕ) (hr : r < 159) : (weighted e).regs r = (input e).regs r :=
  Function.update_of_ne (by omega : r ≠ 159) _ _

private theorem pos_state : start e = (weighted e).setBlock 160 7
    (fun i => if h : i < 7 then posLanes e ⟨i,h⟩ else 0) := by
  have h (i : ℕ) (h : i < 159) := (original e i h).trans (reads_at e i)
  have z : (fun i : Fin 24 => (weighted e).regs (2+i.val)) = fun i : Fin 24 => e.claims 0 i := by
    funext i; rw [h _ (by omega)]; split_ifs <;> first | omega | simp only [Nat.add_sub_cancel_left,Nat.zero_add]
  have s : (fun i : Fin 24 => (weighted e).regs (29+i.val)) = fun i : Fin 24 => e.claims 1 i := by
    funext i; rw [h _ (by omega)]; split_ifs <;> first | omega | simp only [Nat.add_sub_cancel_left,Nat.zero_add]
  have x : (fun i : Fin 24 => (weighted e).regs (53+i.val)) = fun i : Fin 24 => e.claims 2 i := by
    funext i; rw [h _ (by omega)]; split_ifs <;> first | omega | simp only [Nat.add_sub_cancel_left,Nat.zero_add]
  have u : (fun i : Fin 3 => (weighted e).regs (26+i.val)) = fun i : Fin 3 => e.claims 0 (24+i.val) := by
    funext i; rw [h _ (by omega)]; split_ifs <;> first | omega | simp only [Nat.add_sub_cancel_left]
  have l : (fun i : Fin 16 => (weighted e).regs (143+i.val)) = fun i : Fin 16 => lo e i := by
    funext i; rw [h _ (by omega),ite_eq_left (by omega)]; rw [Nat.add_sub_cancel_left]
  have b : (weighted e).regs 159 = blockWeight e := by
    simp only [weighted,State.set,Function.update_self,blockWeight]
    refine congrArg List.sum (List.map_congr_left fun i hi' => ?_)
    have := List.mem_range.mp hi'
    rw [reads_at,ite_eq_right (by omega),ite_eq_left (by omega)]; rw [Nat.add_sub_cancel_left]
  change (weighted e).setBlock 160 7 (fun g => if h : g < 7 then
    pos2Out params e.xi (fun i => (weighted e).regs (2+i.val)) (fun i => (weighted e).regs (29+i.val))
      (fun i => (weighted e).regs (53+i.val)) (fun i => (weighted e).regs (26+i.val))
      ((weighted e).regs 159) (fun i => (weighted e).regs (143+i.val)) 14 ⟨g,h⟩ else 0) = _
  rw [z,s,x,u,l,b]; rfl

theorem pos_lane (i : Fin 7) : (middle e).regs (160+i.val) = posLanes e i := by
  rw [low _ _ (by omega),pos_state]
  simp only [State.setBlock]
  rw [ite_eq_left (by omega),
    Nat.add_sub_cancel_left,dite_eq_left i.isLt]

theorem untouched (i : ℕ) (h : i < 159) : (middle e).regs i = (input e).regs i := by
  rw [low _ _ (by omega),pos_state]
  simp only [State.setBlock]
  rw [ite_eq_right (by omega),original e i h]

theorem high_at (i : ℕ) (h : i < 64) : (middle e).regs (79+i) = hi e i := by
  rw [untouched _ _ (by omega),reads_at,ite_eq_right (by omega),ite_eq_left (by omega)]
  rw [Nat.add_sub_cancel_left]

theorem low_at (i : ℕ) (h : i < 16) : (middle e).regs (143+i) = lo e i := by
  rw [untouched _ _ (by omega),reads_at,ite_eq_left (by omega)]
  rw [Nat.add_sub_cancel_left]

theorem state_at (i : ℕ) (h : i < 24) : (middle e).regs (2+i) = e.claims 0 i := by
  rw [untouched _ _ (by omega),reads_at]
  split_ifs <;> first | omega | simp only [Nat.add_sub_cancel_left,Nat.zero_add]

#print axioms pos_lane
#print axioms untouched
end
end StarkGen.Bytecode.Payment
