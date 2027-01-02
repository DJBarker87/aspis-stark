import StarkGen.Bytecode.SeededAgreement

/-! Recover the position of a state read from its label and suffix. Three states have only one consumer, independent of the suffix. -/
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


namespace Routing

def routeFirst (k : ℕ) (s : Bytes) :=
  1 + 3*(k/2) + if s.headD 0 = 1 then 1 else 2*(k%2)

def routeMid (d : Description) (k : ℕ) (s : Bytes) :=
  if s.headD 0 = 1 then
    let delta := if k = rowEnd d then s[1]?.getD 0 * d.protocol.oodMaxAttempts + s[2]?.getD 0
      else if k = affineAt d then 2*(s[1]?.getD 0 - 1) + s[2]?.getD 0
      else if k = kappaAt d+2 then s[1]?.getD 0 else 0
    2*(k+delta)+1
  else if k = rowEnd d then 2*advanceAt d
  else if k = affineAt d then 2*(kappaAt d-1)
  else if k = kappaAt d+2 then 2*(kappaAt d+4)
  else 2*(k+1)

def routeEnd (d : Description) (k : ℕ) (s : Bytes) :=
  if s.headD 0 = 1 then 2*(if k = 0 then s[1]?.getD 0 else k)+1
  else if k = 0 then 4
  else if s.headD 0 = 0 ∧ 3 ≤ k ∧ k < rhoAt d then 2*rhoAt d
  else 2*(k+1)

def route (d : Description) (k : ℕ) (s : Bytes) :=
  if k+1 < a0 d then 2*leaves d + routeFirst (k-state d) s
  else if k+1 < a1 d then 4*leaves d+13 +
    (if k+1 = a0 d then 0 else routeMid d (k-a0 d) s)
  else 6*leaves d+13+2*mid d +
    (if k+1 = a1 d then 0 else routeEnd d (k-a1 d) s)

def Exclusive (d : Description) (k : ℕ) :=
  k+1 = a0 d ∨ k+1 = a1 d ∨ k = a0 d + advanceAt d

def Routed (d : Description) (j : ℕ) (e : Entry (n d)) :=
  e.on = true → state d ≤ e.left.val →
    j = route d e.left.val e.tail ∧
    (if Exclusive d e.left.val then j = route d e.left.val []
     else e.pre = [] ∧ e.right = none)

theorem skip (j : ℕ) : Routed d j (off d) := by simp [Routed,off]

theorem tree_skip (j u : ℕ) (b : Tree) (f : ℕ → Bytes) :
    Routed d j (tree d b f u) := by
  have bound := label_bound (d := d)
  have h : b.val = 0 ∨ b.val = 1 ∨ b.val = 2 := by omega
  have low {k : ℕ} (lt : k < state d) : (pin d k).val < state d := by
    rw [position (by omega : k < n d)]; exact lt
  unfold tree
  dsimp only
  split
  · have a : saltIndex (leaves d) b u < state d := by
      unfold saltIndex state; rcases h with h|h|h <;> rw [h] <;> omega
    exact fun _ ge => (not_lt_of_ge ge (low a)).elim
  split
  · have a : treeStart d b + 2*(u-leaves d) < state d := by
      unfold treeStart state; rcases h with h|h|h <;> rw [h] <;> omega
    exact fun _ ge => (not_lt_of_ge ge (low a)).elim
  exact skip _

theorem initial (h : Binding) (j : ℕ) (hj : j < 13) :
    Routed d (2*leaves d+j) (first d h j) := by
  have bound := label_bound (d := d)
  unfold first
  split
  · have topLow := top_lt d 0
    have a := position (d := d) (k := top d 0) (by omega)
    exact fun _ ge => (by change state d ≤ (pin d (top d 0)).val at ge; omega)
  dsimp only
  have cases3 : (j-1)%3 = 0 ∨ (j-1)%3 = 1 ∨ (j-1)%3 = 2 := by omega
  rcases cases3 with he|he|he <;> rw [he] <;> simp only [Routed,one,position (d := d) (k := state d + 2*((j-1)/3)) (by omega),
    position (d := d) (k := state d + 2*((j-1)/3)+1) (by omega),route,Exclusive,
    a1,a0, routeFirst,List.cons_append,List.headD_cons] <;>
    split_ifs <;> simp <;> first | contradiction | omega

theorem decomposed (d : Description) (j : ℕ) :
    j / d.protocol.oodMaxAttempts * d.protocol.oodMaxAttempts +
      j % d.protocol.oodMaxAttempts = j := by
  rw [Nat.mul_comm,Nat.div_add_mod]

theorem lengths (reg : Registered d) (hm : d.masked = true) :
    0 < rowEnd d ∧ rowEnd d < advanceAt d ∧ advanceAt d + 2 = affineAt d ∧
    affineAt d + 2 < kappaAt d ∧ kappaAt d+5 = mid d := by
  have nr := (rows_at reg).2
  have v := reg.1
  simp only [validOk,Bool.and_eq_true] at v
  have p : protocolOk d.shape d.protocol = true := by tauto
  simp only [protocolOk,Bool.and_eq_true,decide_eq_true_eq] at p
  have pos : 0 < d.protocol.oodPoints*d.protocol.oodMaxAttempts :=
    Nat.mul_pos (by omega) (by omega)
  have col := (Prefix.reserved reg hm).1
  exact ⟨by unfold rowEnd; omega, by unfold advanceAt; omega,rfl,
    by unfold kappaAt; omega,rfl⟩

end Routing

end Variable
end SourceModel
end StarkGen.Zk.Prefix.Seeded
