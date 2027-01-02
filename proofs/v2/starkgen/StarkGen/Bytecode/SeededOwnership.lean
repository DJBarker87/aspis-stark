import StarkGen.Bytecode.SeededExecute

/-! An operand below the transcript interval is a salt, a Merkle child
or the first root. Each has one position as the first input to a hash. -/
noncomputable section
namespace StarkGen.Zk.Prefix.Seeded
open Bytecode V2.ZK V2.ZK.Hybrid
open V2.Sound (M F)
open V2.Sound.RO (Digest radix)
open scoped Classical V2.Sound.Concrete
set_option synthInstance.maxSize 1024

namespace SourceModel
open V2.Sound.RO (reduce)

namespace Variable
open Layouts
variable {d : Description}
local notation "cfg" => cfgOf d

open Future.Format

def owner (l r k : ℕ) :=
  if k < l then k
  else if k < 2*l then 2*l+13+(k-l)
  else if k < 3*l then 4*l+13+2*r+(k-2*l)
  else if k < 5*l then
    if k = 5*l-2 then 2*l else l+(k-3*l)/2
  else if k < 7*l then 3*l+13+(k-5*l)/2
  else 5*l+13+2*r+(k-7*l)/2

def Own (d : Description) (j : ℕ) (e : Entry (n d)) :=
  e.on = true →
    (e.left.val < state d → owner (leaves d) (mid d) e.left.val = j) ∧
    (∀ r, e.right = some r → r.val < state d ∧
      (e.left.val < state d → e.left.val < r.val))

theorem inactive (j : ℕ) : Own d j (off d) := by simp [Own,off]

theorem label_bound : state d + 9 + mid d + last d = n d := rfl

theorem position {k : ℕ} (h : k < n d) : (pin d k).val = k := Nat.mod_eq_of_lt h

theorem own_single {k : ℕ} (lo : state d ≤ k) (hi : k < n d) (j : ℕ) (s p : Bytes) :
    Own d j (one d k s p) := by
  simp [Own,one,position hi,not_lt.mpr lo]

theorem own_root {k u : ℕ} (lo : state d ≤ k) (hi : k < n d) (root : u < state d)
    (j : ℕ) (s p t : Bytes) : Own d j (two d k u s p t) := by
  have hu : u < n d := lt_of_lt_of_le root
    (by rw [← label_bound]; omega)
  simp [Own,two,position hi,position hu,not_lt.mpr lo,root]

theorem top_lt (d : Description) (b : Tree) : top d b < state d := by
  have pos : 0 < leaves d := Nat.two_pow_pos _
  have h : b.val = 0 ∨ b.val = 1 ∨ b.val = 2 := by omega
  unfold top treeStart state
  rcases h with h|h|h <;> rw [h] <;> omega

def offset (l r : ℕ) (b : Tree) :=
  if b.val = 0 then 0 else if b.val = 1 then 2*l+13 else 4*l+13+2*r

private theorem leaf_owner (l r j : ℕ) (b : Tree) (lo : j < l) :
    b.val*l+j < 9*l ∧ owner l r (b.val*l+j) = offset l r b + j := by
  have h : b.val = 0 ∨ b.val = 1 ∨ b.val = 2 := by omega
  unfold offset owner
  rcases h with h|h|h <;> rw [h] <;> norm_num <;> split_ifs <;> omega

private theorem child_owner (l r j : ℕ) (b : Tree) (lo : l ≤ j) (hi : j+1 < 2*l) :
    let k := 3*l+b.val*(2*l)+2*(j-l)
    k+1 < 9*l ∧ owner l r k = offset l r b + j := by
  intro k
  dsimp only [k]
  have h : b.val = 0 ∨ b.val = 1 ∨ b.val = 2 := by omega
  unfold offset owner
  rcases h with h|h|h <;> rw [h] <;> norm_num <;> split_ifs <;> omega

theorem own_tree (b : Tree) (f : ℕ → Bytes) (j : ℕ) :
    Own d (offset (leaves d) (mid d) b+j) (tree d b f j) := by
  have le : state d ≤ n d := by rw [← label_bound]; omega
  unfold tree
  dsimp only
  split
  next lo =>
    obtain ⟨lt,own⟩ := leaf_owner (leaves d) (mid d) j b lo
    have h : saltIndex (leaves d) b j < n d := lt_of_lt_of_le lt le
    unfold saltIndex at h
    simp [Own,one,position h,saltIndex,own]
  next lo =>
    split
    next hi =>
      obtain ⟨lt,own⟩ := child_owner (leaves d) (mid d) j b (le_of_not_gt lo) hi
      let k := treeStart d b+2*(j-leaves d)
      have e : k+1 < state d := lt
      have h : k+1 < n d := lt_of_lt_of_le e le
      have a : k < n d := Nat.lt_of_succ_lt h
      have eq : owner (leaves d) (mid d) k = offset (leaves d) (mid d) b+j := own
      dsimp only [k] at h a eq e
      simp [Own,two,position h,position a,eq,e]
    · exact inactive _

theorem own_first (h : Binding) (j : ℕ) (hj : j < 13) :
    Own d (2*leaves d+j) (first d h j) := by
  unfold first
  split
  next he =>
    subst j
    have lt := top_lt d 0
    have hi : top d 0 < n d := by rw [← label_bound]; omega
    have own : owner (leaves d) (mid d) (top d 0) = 2*leaves d := by
      have pos : 0 < leaves d := Nat.two_pow_pos _
      norm_num [owner,top,treeStart]
      split_ifs <;> omega
    simp [Own,one,position hi,own]
  · dsimp only
    split <;> apply own_single <;> (try rw [← label_bound]) <;> omega

#print axioms own_tree
#print axioms own_first
end Variable
end SourceModel
end StarkGen.Zk.Prefix.Seeded
