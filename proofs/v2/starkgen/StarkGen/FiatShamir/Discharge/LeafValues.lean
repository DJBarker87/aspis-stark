import StarkGen.FiatShamir.Discharge.Encoded
import StarkGen.FiatShamir.Discharge.SemanticRows

/-! Values read by joint_base_g and line_sums_and_cubic_g from
the three tagged leaf inputs. -/
open V2.Sound V2.Sound.RO
open V2.Sound.RO.Exchange.Payload (word quinticBasis limbs)
open V2.Sound.RO.Exchange.Strict.Sequential (readF readG)
open StarkGen.Bytecode StarkGen.Domain
open scoped Classical V2.Sound.Concrete
noncomputable section
namespace StarkGen.FiatShamir.Discharge.Rust

private theorem word_drop (x : Bytes) (a i : ℕ) :
    word (x.drop a) i = word x (a+i) := by simp [word,add_assoc]

private theorem at_leaf (q salt : Bytes) (i n : ℕ) (bound : i+4 ≤ n)
    (size : n ≤ q.length) :
    word (q.take n ++ salt) i = word q i := by
  rw [word_append _ _ _ (by rw [List.length_take]; omega)]
  simp [word,show i < n by omega,show i+1 < n by omega,
    show i+2 < n by omega,show i+3 < n by omega]

private theorem f_leaf (q salt : Bytes) (i n : ℕ) (bound : i+20 ≤ n)
    (size : n ≤ q.length) :
    readF ((q.take n ++ salt).drop i) 0 = readF (q.drop i) 0 := by
  apply congrArg quinticBasis.symm
  funext k
  simp only [Nat.mul_zero,zero_add,word_drop]
  rw [at_leaf q salt _ n (by omega) size]

private theorem f_shift (q : Bytes) (i j : ℕ) :
    readF (q.drop i) j = readF (q.drop (i+20*j)) 0 := by
  apply congrArg quinticBasis.symm
  funext k
  simp only [Nat.mul_zero,zero_add,word_drop,add_assoc]

theorem folded_leaf (l : Layout) (x : Bytes) (i : ℕ) (k : Fin 4)
    (stride : l.opening = l.c1Leaf+l.c2Leaf+256) :
    readG ((leafInput l 2 (slice x (i*l.opening) l.opening)).drop 2) k.val =
      readG (x.drop (i*l.opening+l.c1Leaf+l.c2Leaf+64)) k.val := by
  let off := l.c1Leaf+l.c2Leaf+64
  change readG (slice (slice x (i*l.opening) l.opening) off 192) k.val = _
  have cell (m : ℕ) (h : m < 160) :
      (slice (slice x (i*l.opening) l.opening) off 192)[m]? =
        (x.drop (i*l.opening+l.c1Leaf+l.c2Leaf+64))[m]? := by
    have lt : off+m < l.opening := by unfold off; omega
    simp [slice,show m < 192 by omega,lt]
    simp [off,add_assoc]
  apply congrArg limbs.symm
  funext j b
  simp only [word,cell (40*k.val+20*j.val+4*b.val) (by omega),
    cell (40*k.val+20*j.val+4*b.val+1) (by omega),
    cell (40*k.val+20*j.val+4*b.val+2) (by omega),
    cell (40*k.val+20*j.val+4*b.val+3) (by omega)]

variable (d : Description) (reg : Registered d)
local notation "c" => cfgOf d
local notation "I" => Last (depthOf d reg)
local notation "D₀" => geometry (cfgOf d) (depthOf d reg)

theorem leaf_extents (l : Layout) (hl : layout d = some l) :
    l.c1Point = 4*d.shape.nBase+20*d.shape.nC1 ∧ l.c2Point = 20*d.shape.nC2 ∧
    l.c1Leaf = 4*l.c1Point ∧ l.c2Leaf = 4*l.c2Point ∧
    l.opening = l.c1Leaf+l.c2Leaf+256 ∧ l.slot 0 = l.openings+d.protocol.queries*l.opening := by
  unfold layout at hl
  simp only [Option.bind_eq_bind,Option.bind_eq_some_iff] at hl
  obtain ⟨_,_,_,_,he⟩ := hl
  cases Option.some.inj he
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem circle_leaf (l : Layout) (hl : layout d = some l) (q : Bytes) (size : q.length = l.opening)
    (u : First (depthOf d reg)) (k : Fin 4) (j : Fin (cfgOf d).cols)
    (T : StarkGen.IOP.Messages c I M F G) (leaves : GenLeaves I Bytes)
    (base : leaves.first u = leafInput l 0 q) (helpers : leaves.second u = leafInput l 1 q) :
    StarkGen.IOP.word c D₀ (genFill (leafLayout d reg) T leaves) (u,k) j =
      toF (factorAt d.shape.n u k) * colValue d l q j.val k.val := by
  obtain ⟨p₁,p₂,b₁,b₂,stride,_⟩ := leaf_extents d l hl
  have c1 : d.shape.nC1 = 1 := by
    have h := reg.2.1
    simp only [scopeOk,Bool.and_eq_true,beq_iff_eq] at h
    tauto
  have limit := Nat.mul_le_mul_right l.c1Point (show k.val+1 ≤ 4 from k.isLt)
  have limit' := Nat.mul_le_mul_right l.c2Point (show k.val+1 ≤ 4 from k.isLt)
  rw [Nat.succ_mul] at limit limit'
  have hj : j.val < d.shape.nBase+d.shape.nC2+d.shape.nC1 := j.isLt
  have B : (cfgOf d).base = d.shape.nBase := rfl
  have C : (cfgOf d).cols - 1 = d.shape.nBase+d.shape.nC2 := by
    change d.shape.nBase+d.shape.nC2+d.shape.nC1-1 = _
    omega
  have size₁ : l.c1Leaf ≤ q.length := by omega
  have size₂ : l.c2Leaf ≤ (q.drop l.c1Leaf).length := by rw [List.length_drop]; omega
  have root : (leafInput l 0 q).drop 2 =
      q.take l.c1Leaf ++ slice q (l.c1Leaf+l.c2Leaf) 32 := rfl
  unfold StarkGen.IOP.word colValue
  dsimp only
  by_cases bj : j.val < (cfgOf d).base
  · have jb : j.val < d.shape.nBase := bj
    rw [dite_eq_left bj,ite_eq_left jb]
    simp only [genFill,leafLayout,base]
    rw [← p₁,add_assoc 2, ← word_drop,root,at_leaf _ _ _ _ (by omega) size₁]
    exact map_mul toF _ _
  have jb : ¬ j.val < d.shape.nBase := bj
  rw [dite_eq_right bj,ite_eq_right jb]
  by_cases gj : j.val < (cfgOf d).cols-1
  · have lt : j.val < d.shape.nBase+d.shape.nC2 := by omega
    rw [dite_eq_left gj,ite_eq_left lt]
    simp only [genFill,leafLayout,helpers,B]
    apply congrArg (toF (factorAt d.shape.n u k) * ·)
    let offset := k.val*d.shape.nC2+(j.val-d.shape.nBase)
    have le : 20*offset+20 ≤ l.c2Leaf := by
      unfold offset
      rw [p₂] at limit'
      rw [mul_left_comm k.val] at limit'
      omega
    have shift := f_shift ((leafInput l 1 q).drop 2) 0 offset
    rw [List.drop_zero,zero_add] at shift
    rw [shift,f_shift _ _ (j.val-d.shape.nBase)]
    rw [show l.c1Leaf+k.val*l.c2Point+20*(j.val-d.shape.nBase) =
      l.c1Leaf+20*offset by unfold offset; rw [p₂]; ring,← List.drop_drop]
    exact f_leaf (q.drop l.c1Leaf) (slice q (l.c1Leaf+l.c2Leaf+32) 32) _ _ le size₂
  · have ge : ¬ j.val < d.shape.nBase+d.shape.nC2 := by omega
    rw [dite_eq_right gj,ite_eq_right ge,show j.val-(d.shape.nBase+d.shape.nC2) = 0 by omega]
    simp only [genFill,leafLayout,base]
    rw [← p₁,add_assoc 2,← List.drop_drop,root,f_leaf _ _ _ _ (by omega) size₁]

#print axioms folded_leaf
#print axioms leaf_extents
#print axioms circle_leaf
end StarkGen.FiatShamir.Discharge.Rust
