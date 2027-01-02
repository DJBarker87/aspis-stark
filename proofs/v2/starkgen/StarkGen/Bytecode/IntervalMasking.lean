import StarkGen.Bytecode.PrefixPlacement
import StarkGen.Bytecode.PrefixFrequency
import StarkGen.Bytecode.PrefixDraws

/-! solmath-stark-prover/src/prefix.rs at 9f251841626.
`padding` excludes the active runs plus the successor reserve.
`Mask::guard` tests the determinant and both column ranks in `ranks`.
These statements use the mathematical ranks of those columns on a
common draw. Column order and pivot selection disappear in the span. -/
noncomputable section
namespace StarkGen.Zk.Prefix
open Bytecode Finset Module
open V2.Sound (M F)
open V2.Sound.RO (radix)
open scoped Classical V2.Sound.Concrete
variable {d : Description} {A : ℕ} (reg : Registered d) (a : Draw (cfgOf d) M F)
local notation "cfg" => cfgOf d

theorem free_interval (layout : intervals d = [(0,A)]) (j : ℕ) :
    freeRow d j ↔ A + (reserveNext d).toNat ≤ j := by
  simp [freeRow,layout]

def rankGuard (available : ℕ → Prop) : Prop :=
  basisTest a.uv ∧
  finrank M (Submodule.span M ((fun j => baseObservations reg a (Pi.single (order reg j) 1)) ''
      {j | available (rowIdx (order reg j))})) =
    5*((cfg).openings-1+(cfg).k+1) + 4*(cfg).q ∧
  finrank F (Submodule.span F (Set.range fun i : Fin (2^(cfg).n-(cfg).n*((cfg).dR+1)) =>
    (observations reg a (Pi.single (order reg ⟨i.val,lt_of_lt_of_le i.isLt (Nat.sub_le _ _)⟩) 1)).1)) =
      (cfg).openings-1+(cfg).k + 4*(cfg).q

theorem runs_columns : rankGuard reg a (freeRow d) ↔ columnGuard reg a := by
  unfold rankGuard columnGuard
  have image (f : Fin (2^(cfg).n) → BaseObs cfg M F) :
      f '' Set.range (freeIndex reg) = Set.range (fun i => f (freeIndex reg i)) := by
    ext y
    constructor
    · rintro ⟨_,⟨i,rfl⟩,rfl⟩
      exact ⟨i,rfl⟩
    rintro ⟨i,rfl⟩
    exact ⟨_,⟨i,rfl⟩,rfl⟩
  rw [← free_indices reg,image]

def intervalGuard (A : ℕ) := rankGuard reg a (fun j => A + (reserveNext d).toNat ≤ j)

theorem interval_columns (layout : intervals d = [(0,A)]) :
    intervalGuard reg a A ↔ columnGuard reg a := by
  unfold intervalGuard
  rw [← show freeRow d = (fun j => A + (reserveNext d).toNat ≤ j) from
    funext fun j => propext (free_interval layout j)]
  exact runs_columns reg a

theorem interval_guard (layout : intervals d = [(0,A)]) :
    intervalGuard reg a A ↔ (tape reg a).toMaps.Guard :=
  (interval_columns reg a layout).trans ((columns_iff reg a).trans (guard_iff reg a))

theorem interval_masking {I K : Type} [Field K]
    (reg : Registered d) (sc : Scope d) (hm : d.masked = true)
    (input : ℕ → F) (bit : ℕ → Bool) (ξ : F) (D : IOP.Geometry cfg I M F K)
    (a : Draw cfg M F) (z : Coins cfg F) (layout : intervals d = [(0,A)])
    (ok : intervalGuard reg a A)
    (pub : Public cfg M F) (w w' : IOP.Witness cfg M)
    (hw : IOP.Valid cfg (relOf d input bit ξ D (verifierZk d)) w)
    (hw' : IOP.Valid cfg (relOf d input bit ξ D (verifierZk d)) w')
    (safe : d.tables.length ≠ 0 →
      noPoles d bit (IOP.liftTrace cfg D w) z.copy ∧
      noPoles d bit (IOP.liftTrace cfg D w') z.copy) :
    let pass := (interval_guard reg a layout).mp ok
    let b := proverOf d input bit ξ (tape reg a) z (builder bit z D (checkedPlan reg sc hm))
    distribution (tape reg a) pass pub b w = distribution (tape reg a) pass pub b w' := by
  exact checked_masking reg sc hm input bit ξ D a z ((interval_columns reg a layout).mp ok)
    pub w w' hw hw' safe

theorem interval_guard_count (layout : intervals d = [(0,A)]) {Ω B : Type} [Fintype Ω] [Fintype B]
    (reg : Registered d) (read : Ω → B) (draw : B → Draw (cfgOf d) M F)
    {f : ℕ} [NeZero f] (e : Fin f ≃ F) :
    count (fun x : Ω × Blocks4 => ¬ intervalGuard reg { draw (read x.1) with uv := multipliers e x.2 } A) =
      Fintype.card Ω * radix^4 -
        (∑ a, if rankTest reg (draw a) then frequency read a else 0) *
        (∑ u : UV, if basisTest u then
          (multiplicity e u.1.1 * multiplicity e u.1.2) *
          (multiplicity e u.2.1 * multiplicity e u.2.2) else 0) := by
  simp_rw [interval_columns reg _ layout,columns_iff]
  exact weighted_guard_count reg read draw e

#print axioms free_interval
#print axioms runs_columns
#print axioms interval_columns
#print axioms interval_guard
#print axioms interval_masking
#print axioms interval_guard_count
end StarkGen.Zk.Prefix
