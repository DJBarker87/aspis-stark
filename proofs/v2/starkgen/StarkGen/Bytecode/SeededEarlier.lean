import StarkGen.Bytecode.SeededRouting

/-! Every enabled instruction reads earlier physical slots. -/
noncomputable section
namespace StarkGen.Zk.Prefix.Seeded
open Bytecode V2.ZK V2.ZK.Hybrid
open V2.Sound (M F)
open V2.Sound.RO (Digest radix)
open scoped Classical V2.Sound.Concrete
set_option synthInstance.maxSize 1024

namespace SourceModel
namespace Variable
open Layouts Future.Format
variable {d : Description}
local notation "cfg" => cfgOf d


namespace Earlier

def behind (d : Description) (j k : ℕ) :=
  k < n d ∧ (3*leaves d ≤ k →
    place (mid d) (last d) (leaves d) (k-3*leaves d) < j)

def Safe (d : Description) (j : ℕ) (e : Entry (n d)) :=
  e.on = true → behind d j e.left.val ∧ ∀ k, e.right = some k → behind d j k.val

theorem toPrior {i : Fin (m d)} {e : Entry (n d)} (lo : startAt d ≤ i.val)
    (h : Safe d (i.val-startAt d) e) (on : e.on = true) : prior (d := d) i e := by
  have lt (k : Fin (n d)) (a : behind d (i.val-startAt d) k.val) :
      physical (d := d) k < i := by
    change (physical (d := d) k).val < i.val
    unfold physical address
    dsimp only
    have cut : startAt d = cells d*256+3*leaves d := rfl
    split
    · dsimp only; omega
    · dsimp only
      rw [show cells d*256 + k.val - (cells d*256+3*leaves d) = k.val-3*leaves d by omega]
      have := a.2 (by omega)
      omega
  exact ⟨lt _ (h on).1,fun k e => lt _ ((h on).2 _ e)⟩

theorem single {j k : ℕ} {s p : Bytes} (a : behind d j k) : Safe d j (one d k s p) := by
  simp [Safe,one,position a.1,a]

theorem both {j k t : ℕ} {s p u : Bytes} (a : behind d j k) (b : behind d j t) :
    Safe d j (two d k t s p u) := by
  simp [Safe,two,position a.1,position b.1,a,b]

theorem branch {j : ℕ} {P : Prop} [Decidable P] {e f : Entry (n d)}
    (a : P → Safe d j e) (b : ¬P → Safe d j f) : Safe d j (if P then e else f) := by
  split
  · apply a; assumption
  · apply b; assumption

theorem skip (j : ℕ) : Safe d j (off d) := by simp [Safe,off]

set_option maxHeartbeats 600000 in
theorem child (b : Tree) (j k : ℕ) (h : k < j) (hi : k < 2*leaves d) :
    behind d (offset (leaves d) (mid d) b+j) (treeStart d b+k) := by
  have bound := label_bound (d := d)
  unfold behind treeStart offset
  unfold state at bound
  have e : b.val = 0 ∨ b.val = 1 ∨ b.val = 2 := by omega
  rcases e with e|e|e <;> rw [e] <;> constructor <;> try omega
  all_goals intro; dsimp only [place]; repeat' split
  all_goals omega

theorem tree_ok (b : Tree) (f : ℕ → Bytes) (j : ℕ) :
    Safe d (offset (leaves d) (mid d) b+j) (tree d b f j) := by
  have bound := label_bound (d := d)
  unfold state at bound
  unfold tree
  dsimp only
  split
  · apply single; unfold behind saltIndex
    have e : b.val = 0 ∨ b.val = 1 ∨ b.val = 2 := by omega
    rcases e with e|e|e <;> rw [e] <;> omega
  split
  · apply both
    · apply child <;> omega
    · rw [Nat.add_assoc]; apply child <;> omega
  exact skip _

theorem root_ok (b : Tree) (j : ℕ) (h : offset (leaves d) (mid d) b+2*leaves d ≤ j) :
    behind d j (top d b) := by
  have pos : 0 < leaves d := Nat.two_pow_pos _
  have a := child (d := d) b (2*leaves d) (2*leaves d-2) (by omega) (by omega)
  exact ⟨a.1,fun x => lt_of_lt_of_le (a.2 x) h⟩

private theorem beforeFirst (r t l j k : ℕ) (hj : j < 13) (pos : 0 < j)
    (a : k = 9*l + 2*((j-1)/3) ∧ (j-1)%3 = 0 ∨
       k = 9*l + 2*((j-1)/3) + 1 ∧ (j-1)%3 ≠ 0) :
    place r t l (k-3*l) < 2*l+j := by
  dsimp only [place]
  repeat' split
  all_goals omega

theorem first_ok (h : Binding) (j : ℕ) (hj : j < 13) :
    Safe d (2*leaves d+j) (first d h j) := by
  have bound := label_bound (d := d)
  unfold state at bound
  unfold first
  split
  · apply single; apply root_ok; simp [offset]
  dsimp only
  have cases3 : (j-1)%3 = 0 ∨ (j-1)%3 = 1 ∨ (j-1)%3 = 2 := by omega
  rcases cases3 with he|he|he <;> rw [he] <;> apply single <;> unfold behind state <;> constructor <;> try omega
  all_goals intro; apply beforeFirst <;> omega

theorem mid_state (j k : ℕ) (hj : j < 2*mid d) (lo : a0 d ≤ k+1)
    (lt : 2*k < 2*a0 d+j) : behind d (4*leaves d+13+j) k := by
  have bound := label_bound (d := d)
  unfold a0 state at *
  constructor
  · omega
  intro
  dsimp only [place]
  repeat' split
  all_goals omega

theorem end_state (j k : ℕ) (hj : j < 2*last d) (lo : a1 d ≤ k+1)
    (lt : 2*k < 2*a1 d+j) : behind d (6*leaves d+13+2*mid d+j) k := by
  have bound := label_bound (d := d)
  have pos : 0 < mid d := by unfold mid; omega
  unfold a1 a0 state at *
  constructor
  · omega
  intro
  dsimp only [place]
  repeat' split
  all_goals omega

set_option maxHeartbeats 1400000 in
theorem mid_ok (reg : Registered d) (hm : d.masked = true) (h : Binding) (x : X d) (v : Msg d) (j : ℕ) (hj : j < 2*mid d) :
    Safe d (4*leaves d+13+j) (stage h x v j) := by
  obtain ⟨_,adv,aff,k,_⟩ := Routing.lengths reg hm
  have pos : 0 < a0 d := by unfold a0; omega
  unfold stage
  dsimp only [chain]
  repeat' first
    | (apply branch <;> intro)
    | exact skip _
    | apply single
    | apply both
    | (apply mid_state _ _ hj <;> omega)
    | (apply root_ok; norm_num [offset] <;> omega)

set_option maxHeartbeats 850000 in
theorem end_ok (reg : Registered d) (x : X d) (v : Msg d) (j : ℕ) (hj : j < 2*last d) :
    Safe d (6*leaves d+13+2*mid d+j) (endStage reg x v j) := by
  have cnt : queryCount d (scanQueries d (blocks x)) ≤ d.protocol.queryBlocks := min_le_left _ _
  have rho : rhoAt d = 4+d.protocol.queryBlocks := rfl
  have pos : 0 < a1 d := by unfold a1 a0; omega
  unfold endStage
  dsimp only [chain]
  repeat' first
    | (apply branch <;> intro)
    | exact skip _
    | apply single
    | apply both
    | (apply end_state _ _ hj <;> omega)
    | (apply root_ok; norm_num [offset] <;> omega)
    | split

theorem safe_body (reg : Registered d) (hm : d.masked = true) (h : Binding) (x : X d) (v : Msg d)
    (f : Tree → ℕ → Bytes) (a b : Bool) (i : Fin (m d)) :
    Safe d (i.val-startAt d) (body reg h x v f a b i) := by
  have hi : i.val < startAt d+(6*leaves d+13+2*mid d+2*last d) := i.isLt
  unfold body
  dsimp only
  split
  · exact skip _
  split
  · exact skip _
  split
  · simpa [offset] using tree_ok (d := d) 0 (f 0) (i.val-startAt d)
  split
  · have e := first_ok (d := d) h (i.val-startAt d-2*leaves d) (by omega)
    rw [Nat.add_sub_of_le (by omega)] at e
    exact e
  split
  · exact skip _
  split
  · have e := tree_ok (d := d) 1 (f 1) (i.val-startAt d-(2*leaves d+13))
    rw [show offset (leaves d) (mid d) 1 = 2*leaves d+13 by rfl,Nat.add_sub_of_le (by omega)] at e
    exact e
  split
  · have e := mid_ok reg hm h x v (i.val-startAt d-(4*leaves d+13)) (by omega)
    rw [Nat.add_sub_of_le (by omega)] at e
    exact e
  split
  · exact skip _
  split
  · have e := tree_ok (d := d) 2 (f 2) (i.val-startAt d-(4*leaves d+13+2*mid d))
    rw [show offset (leaves d) (mid d) 2 = 4*leaves d+13+2*mid d by rfl,
      Nat.add_sub_of_le (by omega)] at e
    exact e
  · have e := end_ok reg x v (i.val-startAt d-(4*leaves d+13+2*mid d+2*leaves d)) (by omega)
    rw [show 6*leaves d+13+2*mid d = 4*leaves d+13+2*mid d+2*leaves d by omega,
      Nat.add_sub_of_le (by omega)] at e
    exact e

#print axioms safe_body
end Earlier

end Variable
end SourceModel
end StarkGen.Zk.Prefix.Seeded
