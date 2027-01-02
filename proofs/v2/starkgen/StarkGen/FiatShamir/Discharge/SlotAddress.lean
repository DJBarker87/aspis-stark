import StarkGen.FiatShamir.Discharge.Producer

/-! Decode the row and the suffix from a proposed reservoir coordinate.
Only the query row permits a positive number of state advances. -/
open V2.Sound V2.Sound.RO
open StarkGen.Bytecode
open scoped Classical V2.Sound.Concrete
noncomputable section
namespace StarkGen.FiatShamir.Discharge.Rust

def address (d : Description) (i j : ℕ) : Test → Bool × ℕ × Bytes × ℕ
  | .copy => (false,i,[1],0)
  | .theta => (false,4,[1],0)
  | .equality => (false,5+i,[1],0)
  | .mu => (false,d.shape.n+5,[1],0)
  | .eta => (false,d.shape.n+6,[1],0)
  | .masked => (false,d.shape.n+7+i,[1],0)
  | .ood => (false,2*d.shape.n+7,[1,i.toUInt8,j.toUInt8],0)
  | .affineBatch => (true,30,[1,(i/2+1).toUInt8,(i%2).toUInt8],0)
  | .kappa => (true,31,[1],0)
  | .fold₀ => (true,32,[1,i.toUInt8],0)
  | .fold₁ => (true,33,[1,i.toUInt8],0)
  | .queries => (true,34,[1],j)
  | .residual => (true,35,[1],0)
  | .finalBatch => (true,49,[1],0)
  | .finalRounds => (true,50+i,[1],0)

variable {d : Description} {o : Bool} {r n i j : ℕ} {s : Bytes}

private theorem semantic_address (h : position d false r s 0 = some (i,j)) :
    address d i j (semStage d r).1 = (false,r,s,0) := by
  delta position at h
  simp only [Bool.not_false,ite_true] at h
  split at h
  · split_ifs at h
    all_goals
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj h)
      unfold semStage
      dsimp only
      split_ifs <;> simp only [address,Prod.mk.injEq,true_and,and_true] <;> omega
  · split at h
    · rename_i he
      subst r
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj h)
      unfold semStage
      dsimp only
      split_ifs <;> first | omega | simp [address]
    · contradiction
  · contradiction

private theorem opening_address (scan : n = 0 ∨ r = 34)
    (h : position d true r s n = some (i,j)) :
    address d i j (openStage r).1 = (true,r,s,n) := by
  delta position at h
  simp only [Bool.not_true,Bool.false_eq_true,ite_false] at h
  split at h
  · split at h
    · rename_i he
      subst r
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj h)
      rfl
    · split at h
      · rename_i hr
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj h)
        delta openStage
        rw [ite_eq_left hr.1]
        simp only [address,show n = 0 by omega,show 50+(r-50) = r by omega]
      · split at h
        · rename_i hr
          obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj h)
          rw [show n = 0 by omega]
          rcases hr with rfl|rfl|rfl <;> rfl
        · contradiction
  · split at h
    · rename_i hr
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj h)
      rw [show n = 0 by omega]
      rcases hr with rfl|rfl <;> simp [openStage,address]
    · contradiction
  · rename_i a b
    split at h
    · rename_i hr
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj h)
      rw [show n = 0 by omega,hr.1]
      simp only [openStage,show ¬ 50 ≤ 30 by decide,ite_false,address]
      rw [show (2*(a.toNat-1)+b.toNat)/2+1 = a.toNat by omega,
        show (2*(a.toNat-1)+b.toNat)%2 = b.toNat by omega]
      simp
    · contradiction
  · contradiction

def slotAddress {reg : Registered d} {e : Fin orderF ≃ F} (k : GenSlot d reg e) :=
  address d k.2.1.val k.2.2.val k.1

theorem slot_address {reg : Registered d} {e : Fin orderF ≃ F} {k : GenSlot d reg e}
    (scan : n = 0 ∨ o = true ∧ r = 34) (h : genSlotAt d reg e o r s n = some k) :
    slotAddress k = (o,r,s,n) := by
  unfold genSlotAt at h
  obtain ⟨⟨i,j⟩,hp,h⟩ := Option.bind_eq_some_iff.mp h
  cases o <;> simp only [Bool.false_eq_true,ite_false,ite_true] at h
  · split at h
    · cases Option.some.inj h
      have hn : n = 0 := scan.resolve_right (by simp)
      subst n
      exact semantic_address hp
    · contradiction
  · split at h
    · cases Option.some.inj h
      exact opening_address (scan.imp_right And.right) hp
    · contradiction

#print axioms slot_address
end StarkGen.FiatShamir.Discharge.Rust
