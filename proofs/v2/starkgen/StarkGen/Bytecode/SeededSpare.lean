import StarkGen.Bytecode.SeededIndexed

/-! A transcript reservation in the secret batch is an independent
word. Changing it affects neither secret requests nor saved answers. -/
noncomputable section
namespace StarkGen.Zk.Prefix.Seeded
open Bytecode V2.ZK V2.ZK.Hybrid
open V2.Sound (M F)
open V2.Sound.RO (Digest radix)
open scoped Classical V2.Sound.Concrete

namespace Shared
variable {m a : ℕ} (h : Lazy.History Bytes radix a) (s : Schedule m)

theorem resumed_initial (g : Lazy.Program Bytes radix m) (v : Words m) (n : ℕ) :
    resume g v (Lazy.initial h) n = Lazy.run h g v n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [resume,Lazy.run,ih]

theorem packet_free (u : Words (4+m)) (i : Fin m) (z : Digest) (j : Fin (4+m)) :
    (batch s).input j (Function.update u (Fin.natAdd 4 i) z) = (batch s).input j u := by
  have e (b : Fin 4) : seedPin b ≠ Fin.natAdd 4 i := by
    intro eq; have := congrArg Fin.val eq; simp only [seedPin,Fin.val_natAdd] at this; omega
  have eq : later (Function.update u (Fin.natAdd 4 i) z) = later u := by
    funext r
    rcases r with ⟨x,k⟩|⟨b,k⟩ <;> simp only [later,Function.update_of_ne (e _)]
  simp only [batch,packet,Function.update_of_ne (e _),eq]

theorem spare (i : Fin m) (hi : s.slot i = none) (w : Words (4+m)) (z : Digest) :
    (expanded h s (Function.update w (Fin.natAdd 4 i) z)).2 = (expanded h s w).2 ∧
    emit (expanded h s (Function.update w (Fin.natAdd 4 i) z)).1 =
      Function.update (emit (expanded h s w).1) i z := by
  let p := Fin.natAdd 4 i
  let g := (batch s).toProgram
  let run := Lazy.run h g
  have idle (u) : g.input p u = none := by
    have eq : (⟨4+i.val-4, by omega⟩ : Fin m) = i := Fin.ext (by dsimp; omega)
    simp only [g,batch,p,packet,Fin.val_natAdd,dite_eq_right (show ¬4+i.val < 4 by omega),
      eq,hi,Option.map_none]
  have update (t : ℕ) (lo : p.val < t) (le : t ≤ 4+m) :
      run (Function.update w p z) t =
        (Function.update (run w t).1 p z,(run w t).2) := by
    induction t with
    | zero => omega
    | succ t ih =>
      let j : Fin (4+m) := ⟨t,le⟩
      unfold run at ih ⊢
      rw [Lazy.run,Lazy.run,dite_eq_left (show t < 4+m from le),
        dite_eq_left (show t < 4+m from le)]
      rcases lt_or_eq_of_le (Nat.le_of_lt_succ lo) with lt|eq
      · have ne : j ≠ p := ne_of_gt (show p < j from lt)
        have e (u) : g.input j (Function.update u p z) = g.input j u :=
          packet_free s u i z j
        rw [ih lt (by omega)]
        dsimp only [j] at ne e
        simp only [Lazy.step,e,Function.update_of_ne ne]
        cases he : g.input (⟨t,le⟩ : Fin (4+m)) (Lazy.run h g w t).1 <;>
          simp only <;> exact Prod.ext (Function.update_comm ne.symm _ _ _) rfl
      · have same := untouched g (Lazy.initial h) w p z t eq.ge
        rw [resumed_initial,resumed_initial] at same
        have hj : (⟨t,le⟩ : Fin (4+m)) = p := Fin.ext eq.symm
        rw [same,hj]
        simp only [Lazy.step,idle,Function.update_self,Function.update_idem]
  change (run (Function.update w p z) (4+m)).2 = (run w (4+m)).2 ∧
    emit (run (Function.update w p z) (4+m)).1 = Function.update (emit (run w (4+m)).1) i z
  rw [update _ p.isLt le_rfl]
  refine ⟨rfl,?_⟩
  funext j
  by_cases e : j = i
  · subst j; simp [emit,p]
  · have ne : Fin.natAdd 4 j ≠ p := by
      intro a; apply e; apply Fin.ext
      have := congrArg Fin.val a; simp only [p,Fin.val_natAdd] at this; omega
    simp only [emit,Function.update_of_ne e,Function.update_of_ne ne]

#print axioms spare
end Shared
end StarkGen.Zk.Prefix.Seeded
