import StarkGen.FiatShamir.Discharge.FrameLocate

/-! The row tags and counters below select one coordinate at each
scalar draw and two adjacent coordinates at each extension draw. -/
open V2.Sound V2.Sound.RO
open StarkGen.Bytecode
open scoped Classical V2.Sound.Concrete
noncomputable section
namespace StarkGen.FiatShamir.Discharge.Rust

variable {d : Description} {reg : Registered d} {e : Fin orderF ≃ F}

theorem slot_at {o : Bool} {r n : ℕ} {s : Bytes} {t : Test}
    {i : Fin (genSchedule d reg e t).count} {j : Fin (genWidth d t)}
    (stage : (if o then (openStage r).1 else (semStage d r).1) = t)
    (pos : position d o r s n = some (i.val,j.val)) :
    genSlotAt d reg e o r s n = some ⟨t,i,j⟩ := by
  subst t
  unfold genSlotAt
  rw [pos]
  simp only [Option.bind_eq_bind,Option.bind_some,dite_eq_left (And.intro i.isLt j.isLt)]

theorem copy_slot (i : Fin 4) :
    genSlotAt d reg e false i.val [1] 0 = some ⟨.copy,i,(0 : Fin 1)⟩ := by
  apply slot_at
  · simp [semStage,show i.val ≤ 3 by omega]
  · delta position
    simp [show i.val ≤ 3 by omega]

theorem equality_slot (i : Fin d.shape.n) :
    genSlotAt d reg e false (5+i.val) [1] 0 = some ⟨.equality,i,(0 : Fin 1)⟩ := by
  apply slot_at
  · simp [semStage,show ¬ 5+i.val ≤ 3 by omega,show 5+i.val ≠ 4 by omega,
      show 5+i.val ≤ d.shape.n+4 by omega]
  · delta position
    simp [show ¬ 5+i.val ≤ 3 by omega,show 5+i.val ≤ d.shape.n+4 by omega]

theorem masked_slot (i : Fin d.shape.n) :
    genSlotAt d reg e false (d.shape.n+7+i.val) [1] 0 = some ⟨.masked,i,(0 : Fin 1)⟩ := by
  apply slot_at
  · unfold semStage
    simp only [Bool.false_eq_true, ite_false]
    split_ifs <;> first | rfl | omega
  · delta position
    simp only [Bool.not_false,ite_true]
    split_ifs <;> first | omega | simp

theorem theta_slot :
    genSlotAt d reg e false 4 [1] 0 = some ⟨.theta,(0 : Fin 1),(0 : Fin 1)⟩ := by
  apply slot_at
  · rfl
  · delta position
    simp only [Bool.not_false,ite_true,true_or]
    split_ifs <;> first | rfl | omega

theorem mu_slot :
    genSlotAt d reg e false (d.shape.n+5) [1] 0 = some ⟨.mu,(0 : Fin 1),(0 : Fin 1)⟩ := by
  apply slot_at
  · unfold semStage
    simp only [Bool.false_eq_true, ite_false]
    split_ifs <;> first | rfl | omega
  · delta position
    simp only [Bool.not_false,ite_true,true_or,or_true]
    split_ifs <;> first | rfl | omega

theorem eta_slot :
    genSlotAt d reg e false (d.shape.n+6) [1] 0 = some ⟨.eta,(0 : Fin 1),(0 : Fin 1)⟩ := by
  apply slot_at
  · unfold semStage
    simp only [Bool.false_eq_true, ite_false]
    split_ifs <;> first | rfl | omega
  · delta position
    simp only [Bool.not_false,ite_true,or_true]
    split_ifs <;> first | rfl | omega

theorem ood_slot_at (lim : d.protocol.oodMaxAttempts ≤ 255) (i : Fin d.protocol.oodPoints)
    (j : Fin d.protocol.oodMaxAttempts) :
    genSlotAt d reg e false (2*d.shape.n+7) [1,i.val.toUInt8,j.val.toUInt8] 0 =
      some ⟨.ood,i,j⟩ := by
  have hv := reg.1
  simp only [validOk,protocolOk,Bool.and_eq_true,decide_eq_true_eq] at hv
  apply slot_at
  · unfold semStage
    simp only [Bool.false_eq_true, ite_false]
    split_ifs <;> first | rfl | omega
  · delta position
    simp only [Bool.not_false,ite_true]
    rw [show i.val.toUInt8.toNat = i.val from Nat.mod_eq_of_lt (by omega),
      show j.val.toUInt8.toNat = j.val from Nat.mod_eq_of_lt (by omega)]

theorem final_slot (i : Fin (d.shape.n-4)) :
    genSlotAt d reg e true (50+i.val) [1] 0 = some ⟨.finalRounds,i,(0 : Fin 1)⟩ := by
  apply slot_at
  · delta openStage
    simp only [ite_true,ite_eq_left (show 50 ≤ 50+i.val by omega)]
  · delta position
    simp only [Bool.not_true,Bool.false_eq_true,ite_false]
    rw [ite_eq_right (show 50+i.val ≠ 34 by omega),
      ite_eq_left (show 50 ≤ 50+i.val ∧ 50+i.val < 50+(d.shape.n-4) by omega),
      Nat.add_sub_cancel_left]
    rfl

theorem query_slot (j : Fin d.protocol.queryBlocks) :
    genSlotAt d reg e true 34 [1] j.val = some ⟨.queries,(0 : Fin 1),j⟩ := by
  apply slot_at <;> rfl

theorem affine_slot (i : Fin ((cfgOf d).cols-1)) (b : Fin 2) :
    genSlotAt d reg e true 30 [1,(i.val+1).toUInt8,b.val.toUInt8] 0 = some
      ⟨.affineBatch,⟨2*i.val+b.val,by change _ < 2*((cfgOf d).cols-1); omega⟩,(0 : Fin 1)⟩ := by
  have hv := reg.1
  simp only [validOk,shapeOk,Bool.and_eq_true,decide_eq_true_eq] at hv
  have hc : (cfgOf d).cols ≤ 255 := by change d.shape.nCols ≤ 255; omega
  apply slot_at
  · rfl
  · delta position
    simp only [Bool.not_true,Bool.false_eq_true,ite_false]
    rw [show (i.val+1).toUInt8.toNat = i.val+1 from Nat.mod_eq_of_lt (by omega),
      show b.val.toUInt8.toNat = b.val from Nat.mod_eq_of_lt (by omega),
      ite_eq_left ⟨True.intro,by omega,b.isLt⟩]
    rfl

#print axioms slot_at
#print axioms theta_slot
#print axioms mu_slot
#print axioms eta_slot
#print axioms copy_slot
#print axioms equality_slot
#print axioms masked_slot
#print axioms ood_slot_at
#print axioms affine_slot
#print axioms final_slot
#print axioms query_slot
end StarkGen.FiatShamir.Discharge.Rust
