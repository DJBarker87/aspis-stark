import StarkGen.Bytecode.SeededRouting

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

theorem branch {j : ℕ} {P : Prop} [Decidable P] {e f : Entry (n d)}
    (a : P → Routed d j e) (b : ¬P → Routed d j f) :
    Routed d j (if P then e else f) := by
  split
  · apply a; assumption
  · apply b; assumption

set_option maxHeartbeats 3500000 in
theorem middle (reg : Registered d) (hm : d.masked = true) (h : Binding)
    (x : X d) (v : Msg d) (j : ℕ) (hj : j < 2*mid d) :
    Routed d (4*leaves d+13+j) (stage h x v j) := by
  obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := lengths reg hm
  have lo : a0 d = state d+9 := rfl
  have hi : a1 d = a0 d + mid d := rfl
  have bound := label_bound (d := d)
  have recov := decomposed d (j/2-rowEnd d)
  have simple {k : ℕ} {s : Bytes} (hk : a0 d ≤ k) (hk' : k+1 < a1 d)
      (ne : k ≠ a0 d + advanceAt d) (r : j = routeMid d (k-a0 d) s) :
      Routed d (4*leaves d+13+j) (one d k s) := by
    have up : k < n d := by omega
    have ex : ¬ Exclusive d k := by unfold Exclusive; omega
    simp only [Routed,one,position up,route,ite_eq_right (by omega : ¬ k+1 < a0 d),
      ite_eq_left hk',ite_eq_right (by omega : k+1 ≠ a0 d),r,ite_eq_right ex]
    simp
  have init (s : Bytes) (hj0 : j = 0) :
      Routed d (4*leaves d+13+j) (two d (a0 d-1) (top d 1) s [] []) := by
    have ex : Exclusive d (a0 d-1) := Or.inl (by omega)
    have e : ∀ t, route d (a0 d-1) t = 4*leaves d+13 := by
      intro t; unfold route
      rw [ite_eq_right (by omega),ite_eq_left (by omega),ite_eq_left (by omega)]
    simp [Routed,two,position (d := d) (k := a0 d-1) (by omega),ex,e,hj0]
  have opening (p : Bytes) (hj0 : j = 2*(advanceAt d+1)) :
      Routed d (4*leaves d+13+j) (one d (a0 d+j/2-1) [] p) := by
    have ex : Exclusive d (a0 d+j/2-1) := Or.inr (Or.inr (by omega))
    have e : route d (a0 d+j/2-1) [] = 4*leaves d+13+j := by
      unfold route
      rw [ite_eq_right (by omega),ite_eq_left (by omega),ite_eq_right (by omega)]
      simp only [routeMid,List.headD_nil]
      split_ifs <;> first | contradiction | omega
    simp [Routed,one,position (d := d) (k := a0 d+j/2-1) (by omega),ex,e]
  unfold stage
  dsimp only [chain]
  repeat' first
    | (apply branch <;> intro)
    | exact skip _
    | (apply init; omega)
    | (apply opening; omega)
    | (apply simple <;> [omega; omega; omega; skip])
  all_goals
    simp only [routeMid,List.cons_append,List.headD_cons,List.getElem?_cons_succ,
        List.getElem?_cons_zero,Option.getD_some,show (0:ℕ) ≠ 1 by decide,show (2:ℕ) ≠ 1 by decide,ite_true,ite_false]
    repeat' split
    all_goals first | contradiction | omega

end Routing
end Variable
end SourceModel
end StarkGen.Zk.Prefix.Seeded
