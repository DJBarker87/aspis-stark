import StarkGen.Bytecode.SeededMiddle

/-! Shared transcript states have distinct suffixes at different active positions. -/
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

set_option maxHeartbeats 1800000 in
theorem final (reg : Registered d) (x : X d) (v : Msg d) (j : ℕ) (hj : j < 2*last d) :
    Routed d (6*leaves d+13+2*mid d+j) (endStage reg x v j) := by
  have lo : a0 d = state d + 9 := rfl
  have hi : a1 d = a0 d + mid d := rfl
  have span : advanceAt d+3 < mid d := by unfold mid kappaAt affineAt; omega
  have bound := label_bound (d := d)
  have cnt : queryCount d (scanQueries d (blocks x)) ≤ d.protocol.queryBlocks := min_le_left _ _
  have rho : rhoAt d = 4+d.protocol.queryBlocks := rfl
  have simple {k : ℕ} {s : Bytes} (hk : a1 d ≤ k) (hk' : k < n d)
      (r : j = routeEnd d (k-a1 d) s) :
      Routed d (6*leaves d+13+2*mid d+j) (one d k s) := by
    have ex : ¬ Exclusive d k := by unfold Exclusive; omega
    simp only [Routed,one,position hk',route,ite_eq_right (by omega : ¬ k+1 < a0 d),
      ite_eq_right (by omega : ¬ k+1 < a1 d),ite_eq_right (by omega : k+1 ≠ a1 d),r,ite_eq_right ex]
    simp
  have init (s p : Bytes) (hj0 : j = 0) :
      Routed d (6*leaves d+13+2*mid d+j) (two d (a1 d-1) (top d 2) s [] p) := by
    have ex : Exclusive d (a1 d-1) := Or.inr (Or.inl (by omega))
    have e : ∀ t, route d (a1 d-1) t = 6*leaves d+13+2*mid d := by
      intro t; unfold route
      rw [ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_left (by omega)]
      rfl
    simp [Routed,two,position (d := d) (k := a1 d-1) (by omega),ex,e,hj0]
  have lastEq : last d = rhoAt d + 4 + 2*((cfg).n-4) := rfl
  have width : n d = a1 d + last d := by unfold n size a1 a0 state; omega
  unfold endStage
  dsimp only [chain]
  repeat' first
    | (apply branch <;> intro)
    | exact skip _
    | (apply init; omega)
    | (apply simple <;> [omega; omega; skip])
    | split
  all_goals
    simp only [routeEnd,List.cons_append,List.headD_cons,List.getElem?_cons_succ,
        List.getElem?_cons_zero,Option.getD_some,show (2:ℕ) ≠ 0 by decide,false_and,true_and,show (0:ℕ) ≠ 1 by decide,show (2:ℕ) ≠ 1 by decide,ite_true,ite_false]
    repeat' split
    all_goals omega

theorem routed (reg : Registered d) (hm : d.masked = true) (h : Binding)
    (x : X d) (v : Msg d) (f : Tree → ℕ → Bytes) (a b : Bool) (i : Fin (m d)) :
    Routed d (i.val-startAt d) (body reg h x v f a b i) := by
  have hi : i.val < startAt d+(6*leaves d+13+2*mid d+2*last d) := i.isLt
  unfold body
  dsimp only
  split
  · exact skip _
  split
  · exact skip _
  split
  · exact tree_skip _ _ _ _
  split
  · have e := initial (d := d) h (i.val-startAt d-2*leaves d) (by omega)
    rw [Nat.add_sub_of_le (by omega)] at e
    exact e
  split
  · exact skip _
  split
  · exact tree_skip _ _ _ _
  split
  · have e := middle reg hm h x v (i.val-startAt d-(4*leaves d+13)) (by omega)
    rw [Nat.add_sub_of_le (by omega)] at e
    exact e
  split
  · exact skip _
  split
  · exact tree_skip _ _ _ _
  · have e := final reg x v (i.val-startAt d-(4*leaves d+13+2*mid d+2*leaves d)) (by omega)
    rw [show 6*leaves d+13+2*mid d = 4*leaves d+13+2*mid d+2*leaves d by omega,
      Nat.add_sub_of_le (by omega)] at e
    exact e
end Routing

variable {I K : Type} [Field K] (c : Context d I K) (w : IOP.Witness (cfgOf d) M)
  (b : Blocks d (R d))
open Routing

theorem fanout : Fanout c w b := by
  have get (i : Fin (m d)) : Routed d (i.val-startAt d) (instruction c w b i) := by
    unfold instruction
    dsimp only
    split
    · exact routed c.reg c.hm _ _ _ _ _ _ _
    · exact skip _
  intro i j ne on on' lo eq
  have different : i.val-startAt d ≠ j.val-startAt d := by
    have := above c w b i on
    have h := above c w b j on'
    intro e
    exact ne (Fin.ext (by omega))
  obtain ⟨a,p⟩ := get i on lo
  obtain ⟨a',p'⟩ := get j on' (eq ▸ lo)
  rw [eq] at a p
  split at p <;> rename_i h
  · rw [ite_eq_left h] at p'
    exact (different (p.trans p'.symm)).elim
  rw [ite_eq_right h] at p'
  refine ⟨p.1.trans p'.1.symm,p.2,p'.2,fun e => different ?_⟩
  rw [a,a',e]

#print axioms fanout

end Variable
end SourceModel
end StarkGen.Zk.Prefix.Seeded
