import StarkGen.Bytecode.SeededTrace

/-! A binary commitment in level order. For L = 2^depth, the first L
words are salts, the next L are leaf hashes, and the last L-1 are
parents in the order of Tree::from_leaves. Each child has one parent.
Use the same L for the folded tree, including its salted zero leaves. -/
noncomputable section
namespace StarkGen.Zk.Prefix.Seeded.Merkle
open V2.ZK.Hybrid
open V2.Sound.RO (Digest radix)
open scoped Classical

abbrev count (l : ℕ) := 3*l-1
abbrev Slot (l : ℕ) := Fin (count l)
variable {l : ℕ}

structure Data (l : ℕ) where
  tree : Tree
  payload : Fin l → Bytes
  wide : ∀ i, 32 < (payload i).length

def folded (active : Fin l → Bytes) (len : ∀ i, (active i).length = 160) : Data l where
  tree := 2
  payload i := if i.val < l/4 then active i else List.replicate 160 0
  wide i := by split <;> simp only [len,List.length_replicate] <;> decide

def left (i : Slot l) : Slot l :=
  if h : i.val < l then i
  else if h' : i.val < 2*l then ⟨i.val-l,by omega⟩
  else ⟨l+2*(i.val-2*l),by have lt : i.val < 3*l-1 := i.isLt; unfold count; omega⟩

def right (i : Slot l) : Slot l :=
  if h : i.val < 2*l then left i else ⟨l+2*(i.val-2*l)+1,by have lt : i.val < 3*l-1 := i.isLt; unfold count; omega⟩

theorem earlier (i : Slot l) (h : l ≤ i.val) : left i < i ∧ right i < i := by
  have lt : i.val < 3*l-1 := i.isLt
  simp only [Fin.lt_def,right,left]
  split_ifs <;> (try dsimp only) <;> omega

variable (d : Data l)
def input (i : Slot l) (x : Words (count l)) : Option Bytes :=
  if h : i.val < l then none
  else if h' : i.val < 2*l then
    some (leafHash d.tree (d.payload ⟨i.val-l,by omega⟩) (x (left i)))
  else some (parentHash (x (left i)) (x (right i)))

theorem dependencies (i : Slot l) (x y : Words (count l))
    (a : x (left i) = y (left i)) (b : x (right i) = y (right i)) :
    input d i x = input d i y := by simp only [input,a,b]

def hashes : Lazy.Program Bytes radix (count l) where
  input := input d
  causal i x y e := by
    by_cases h : i.val < l
    · simp [input,h]
    exact dependencies d i x y (e _ (earlier i (by omega)).1) (e _ (earlier i (by omega)).2)

theorem typed (i : Slot l) (x : Words (count l)) (k : Bytes) (e : input d i x = some k) :
    ∃ c : Call, key c = k := by
  unfold input at e
  split at e
  · contradiction
  split at e
  next h g =>
    let u : Fin l := ⟨i.val-l,by omega⟩
    exact ⟨.leaf d.tree (d.payload u) (x (left i)) (d.wide u),Option.some.inj e⟩
  · exact ⟨.parent (x (left i)) (x (right i)),Option.some.inj e⟩

theorem recover (i : Slot l) (x y : Words (count l)) (k : Bytes)
    (a : input d i x = some k) (b : input d i y = some k) :
    x (left i) = y (left i) ∧ x (right i) = y (right i) := by
  unfold input at a b
  split_ifs at a b
  · have e := (leaf_inj (Option.some.inj (a.trans b.symm))).2.2
    simp [right,show i.val < 2*l by assumption,e]
  · exact parent_inj (Option.some.inj (a.trans b.symm))

theorem unique (x : Words (count l)) (inj : Function.Injective x) (i j : Slot l) (k : Bytes)
    (a : input d i x = some k) (b : input d j x = some k) : i = j := by
  unfold input at a b
  split_ifs at a b
  · have e := inj (leaf_inj (Option.some.inj (a.trans b.symm))).2.2
    have p := congrArg Fin.val e
    simp only [left] at p
    split_ifs at p
    apply Fin.ext
    dsimp only at p
    omega
  · have e := Option.some.inj (a.trans b.symm)
    simp [leafHash,parentHash] at e
  · have e := Option.some.inj (a.trans b.symm)
    simp [leafHash,parentHash] at e
  · have e := inj (parent_inj (Option.some.inj (a.trans b.symm))).1
    have p := congrArg Fin.val e
    simp only [left] at p
    split_ifs at p
    apply Fin.ext
    dsimp only at p
    omega

#print axioms typed
#print axioms recover
#print axioms unique
end StarkGen.Zk.Prefix.Seeded.Merkle
