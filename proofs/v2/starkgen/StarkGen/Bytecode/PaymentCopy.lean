import StarkGen.Bytecode.PaymentPos
namespace StarkGen.Bytecode.Payment
noncomputable section
variable {E : Type} [Field E] (e : Env E)
local notation "pay" => payment_description

def active := ((sets.getD 0 default).groups.map fun g =>
  (g.hi.map (hi e)).sum * (g.lo.map (lo e)).sum).sum
def copyLane (j : ℕ) := logupOut table e (e.claims 0) (hi e) (lo e)
  (active e) (e.ch (2*j)) (e.ch (2*j+1)) (e.claims 0 (27+j))

def loaded := (step pay e (step pay e (middle e) (.selsum 439 0 79 143)) (.ldchs 440 0 4))

theorem loaded_reg (i : ℕ) (h : i < 439) : (loaded e).regs i = (middle e).regs i := by
  simp only [loaded,step,State.setBlock,State.set]
  rw [ite_eq_right (by omega),Function.update_of_ne (by omega)]

theorem finish_reg (i : ℕ) (h : i < 444) : (finish e).regs i = (loaded e).regs i := by
  change (step pay e (loaded e) site.ins).regs i = _
  apply step_frame
  simp only [site,Site.ins,writes,mem_blockList]
  omega

private theorem group_bounds {r : RowSet} {n : ℕ} (h : rowSetOk n r = true)
    (g : Group) (hg : g ∈ r.groups) :
    (∀ x ∈ g.hi, x < 2^(n-r.nl)) ∧ (∀ x ∈ g.lo, x < 2^r.nl) := by
  simp only [rowSetOk,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at h
  have hh := h.1.1.2 g hg
  exact ⟨hh.2,hh.1.1.1.2⟩

theorem loaded_act (reg : Registered pay) : (loaded e).regs 439 = active e := by
  have hr := valid_rowSets reg.1 (sets.getD 0 default) (List.mem_cons_self)
  change (((sets.getD 0 default).groups.map fun g =>
    (g.hi.map fun i => (middle e).regs (79+i)).sum *
    (g.lo.map fun i => (middle e).regs (143+i)).sum)).sum = _
  refine congrArg List.sum (List.map_congr_left fun g hg => ?_)
  obtain ⟨hh,hl⟩ := group_bounds hr g hg
  exact congrArg₂ (· * ·)
    (congrArg List.sum (List.map_congr_left fun x hx => high_at e x (hh x hx)))
    (congrArg List.sum (List.map_congr_left fun x hx => low_at e x (hl x hx)))

theorem helper₁ : (loaded e).regs 77 = e.claims 0 27 := by
  rw [loaded_reg e _ (by omega),untouched e _ (by omega)]; rfl

theorem helper₂ : (loaded e).regs 78 = e.claims 0 28 := by
  rw [loaded_reg e _ (by omega),untouched e _ (by omega)]; rfl

private theorem copy_value (reg : Registered pay) (j : ℕ) :
    logupOut table e (fun i => (loaded e).regs (2+i)) (fun i => (loaded e).regs (79+i))
      (fun i => (loaded e).regs (143+i)) ((loaded e).regs 439)
      (e.ch (2*j)) (e.ch (2*j+1)) (e.claims 0 (27+j)) = copyLane e j := by
  rw [loaded_act e reg]
  apply logupOut_congr (valid_tables reg.1 table List.mem_cons_self)
  · intro i h
    change i < 24 at h
    exact (loaded_reg e _ (by omega)).trans (state_at e i h)
  · intro i h
    change i < 64 at h
    exact (loaded_reg e _ (by omega)).trans (high_at e i h)
  · intro i h
    change i < 16 at h
    exact (loaded_reg e _ (by omega)).trans (low_at e i h)

theorem copy_lanes (reg : Registered pay) :
    (finish e).regs 444 = copyLane e 0 ∧ (finish e).regs 445 = copyLane e 1 := by
  have a := copy_value e reg 0
  have b := copy_value e reg 1
  rw [show e.claims 0 (27+0) = _ from (helper₁ e).symm] at a
  rw [show e.claims 0 (27+1) = _ from (helper₂ e).symm] at b
  exact ⟨a,b⟩

#print axioms copy_lanes
#print axioms loaded_act
end
end StarkGen.Bytecode.Payment
