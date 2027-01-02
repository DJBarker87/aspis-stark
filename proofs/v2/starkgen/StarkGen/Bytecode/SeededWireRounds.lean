import StarkGen.Bytecode.SeededAssembly

/-! Separate the dependence of the ordinary columns, batch and sumcheck messages on the public draws. -/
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


namespace Parts
open Tapes Arrays
variable {I K : Type} [Field K] (c : Context d I K) (w : IOP.Witness (cfgOf d) M)
    (v : Input d) (x : X d)

theorem slice_eq {F : Type} [Field F] {n : ℕ} (f : (Fin n → F) → F) (u z : Fin n → F) (i : Fin n)
    (e : ∀ j : Fin n, j.val < i.val → u j = z j) :
    slice f u i = slice f z i := by
  funext t
  unfold slice Prefix.level
  apply congrArg (· / (2:F)^(i.val+1))
  apply Finset.sum_congr rfl
  intro b _
  apply congrArg f
  funext j
  split
  · by_cases h : j = i
    · subst j; simp
    rw [Function.update_of_ne h,Function.update_of_ne h,e _ (by omega)]
  · rfl

theorem wire_eq {D : Config} {L : Type} [Field L] (a b : RoundsOf D L) (u t : Fin D.n → L)
    (i : Fin D.n) (e : ∀ j : Fin D.n, j.val < i.val → u j = t j)
    (eq : a.1 = b.1) (per : ∀ j : Fin D.n, j.val ≤ i.val → a.2 j = b.2 j) :
    wireRounds u a i = wireRounds t b i := by
  have runEq (m : ℕ) (h : m ≤ i.val) :
      running u a m = running t b m := by
    induction m with
    | zero => exact eq
    | succ m ih =>
      have hm : m < D.n := by omega
      rw [running,running,dite_eq_left hm,dite_eq_left hm,ih (by omega),
        e ⟨m,hm⟩ h,per ⟨m,hm⟩ (by dsimp; omega)]
  unfold wireRounds
  rw [runEq _ le_rfl,per i le_rfl]

theorem round_eq (z : Coins cfg F) (eta : F) (u t : Fin (cfg).n → F) (i : Fin (cfg).n)
    (e : ∀ j : Fin (cfg).n, j.val < i.val → u j = t j) :
    wireRounds u (rounds c w v z eta u) i = wireRounds t (rounds c w v z eta t) i := by
  have per (j : Fin (cfg).n) (h : j.val ≤ i.val) :
      (rounds c w v z eta u).2 j = (rounds c w v z eta t).2 j := by
    unfold rounds
    dsimp only
    rw [slice_eq _ u t j (fun l hl => e l (by omega))]
  apply wire_eq _ _ _ _ _ e _ per
  rfl

#print axioms round_eq
end Parts
end Variable
end SourceModel
end StarkGen.Zk.Prefix.Seeded
