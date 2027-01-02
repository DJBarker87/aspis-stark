import StarkGen.Bytecode.SeededDirect

/-! Explicit slot permutation for Attempt.split. Reserve 256 counters
per cell in write order, then the three salt vectors, then hash labels,
then four pre-C2 words and 508 other public words. -/
noncomputable section
namespace StarkGen.Zk.Prefix.Seeded.Slots
open Bytecode V2.ZK.Hybrid
open V2.Sound.RO (Digest radix)
open scoped Classical V2.Sound.Concrete

def cut (m n : ℕ) : Words (m+n) ≃ Words m × Words n :=
  Equiv.ofBijective (fun w => (fun i => w (Fin.castAdd n i), fun i => w (Fin.natAdd m i))) (by
    apply (Fintype.bijective_iff_injective_and_card _).mpr
    constructor
    · intro x y e
      funext i
      by_cases h : i.val < m
      · exact congrFun (congrArg Prod.fst e) ⟨i.val,h⟩
      · let j : Fin n := ⟨i.val-m,by omega⟩
        have eq : Fin.natAdd m j = i := Fin.ext (by simp [j]; omega)
        rw [← eq]
        exact congrFun (congrArg Prod.snd e) j
    · simp [Words,Labels,pow_add])

def stream (n : ℕ) : Words (n+4) ≃ Stream (Words n) :=
  (uncons (n+3)).trans (Equiv.prodCongr (Equiv.refl _)
    ((uncons (n+2)).trans (Equiv.prodCongr (Equiv.refl _)
      ((uncons (n+1)).trans (Equiv.prodCongr (Equiv.refl _) (uncons n))))))

variable {d : Description} {b l : ℕ} (nc : cells d = number b)

def regroup : Words (number b*256) ≃ Private (cells d) where
  toFun w i t := w (finProdFinEquiv (Fin.cast nc i,t))
  invFun v j := v (Fin.cast nc.symm (finProdFinEquiv.symm j).1) (finProdFinEquiv.symm j).2
  left_inv w := by
    funext j
    simp only [Fin.cast_cast,Fin.cast_refl,id_eq,Prod.mk.eta,Equiv.apply_symm_apply]
  right_inv v := by funext i t; simp only [Equiv.symm_apply_apply,Fin.cast_cast,Fin.cast_refl,id_eq]

def rearrange (nc : cells d = number b) (l : ℕ) :
    Words (slots b l) ≃ Blocks d Rest × Words (labels l) :=
  let eq : slots b l = number b*256 + labels l + 512 := by unfold slots labels; omega
  let cast : Words (slots b l) ≃ Words (number b*256 + labels l + 512) :=
    Equiv.arrowCongr (finCongr eq) (Equiv.refl _)
  let reorder : ((Private (cells d) × Words (labels l)) × Stream Rest) ≃
      Blocks d Rest × Words (labels l) :=
    ⟨fun x => ((x.1.1,x.2),x.1.2),fun y => ((y.1.1,y.2),y.1.2),fun _ => rfl,fun _ => rfl⟩
  cast.trans ((cut _ _).trans ((Equiv.prodCongr
    ((cut _ _).trans (Equiv.prodCongr (regroup nc) (Equiv.refl _))) (stream 508)).trans reorder))

variable (hb : b ≤ 253) (hl : l ≤ 2^32)
    (v : Words (4+slots b l)) (f : Oracle)

theorem counters (i : Fin (cells d)) (t : Fin 256) :
    (rearrange nc l (supply (padded hb hl) v f)).1.1 i t =
      cellAt f (v (seedPin 0)) (location hb (Fin.cast nc i)) t := by
  let u : Fin (number b*256) := finProdFinEquiv (Fin.cast nc i,t)
  let j : Fin (slots b l) := ⟨u.val, by unfold slots; omega⟩
  have spec : (padded hb hl).slot j = some (.inl (location hb (Fin.cast nc i),t)) := by
    have eq : u.val = t.val + 256*i.val := rfl
    have a : (⟨j.val/256, by dsimp [j]; omega⟩ : Fin (number b)) = Fin.cast nc i :=
      Fin.ext (by dsimp [j]; omega)
    have k : (⟨j.val%256, by omega⟩ : Fin 256) = t := Fin.ext (by dsimp [j]; omega)
    simp only [padded,schedule,dite_eq_left (show j.val < number b*256 from u.isLt),a,k]
  change supply (padded hb hl) v f j = _
  rw [supply,spec]
  rfl

theorem salts (tree : Tree) (i : Fin l) :
    let u : Fin (3*l) := finProdFinEquiv (tree,i)
    let j : Fin (labels l) := ⟨u.val,by unfold labels; omega⟩
    (rearrange nc l (supply (padded hb hl) v f)).2 j =
      saltAt f (v (seedPin 0)) tree ⟨i.val,lt_of_lt_of_le i.isLt hl⟩ := by
  intro u j
  let p : Fin (slots b l) := ⟨number b*256+u.val,by unfold slots; omega⟩
  have lo : ¬p.val < number b*256 := by dsimp [p]; omega
  have hi : p.val < number b*256 + 3*l := by dsimp [p]; omega
  have eq : (⟨p.val-number b*256, by omega⟩ : Fin (3*l)) = u := Fin.ext (by dsimp [p]; omega)
  change supply (padded hb hl) v f p = _
  simp only [supply,padded,schedule,dite_eq_right lo,dite_eq_left hi,eq,u,Equiv.symm_apply_apply]
  rfl

/-- The first component of the split agrees with all direct counter
scans, including exhaustion. -/
theorem selected (i : Fin (cells d)) :
    counter decodeF 256 ((rearrange nc l (supply (padded hb hl) v f)).1.1 i) =
      counter decodeF 256 (cellAt f (v (seedPin 0)) (location hb (Fin.cast nc i))) :=
  congrArg _ (funext (counters nc hb hl v f i))

#print axioms rearrange
#print axioms counters
#print axioms salts
#print axioms selected
end StarkGen.Zk.Prefix.Seeded.Slots
