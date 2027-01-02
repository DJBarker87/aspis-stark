import StarkGen.Bytecode.IntervalMasking

/-! Restriction of the two observation maps to selected columns, and a
root bound with a separate conditional atom at each variable. -/
noncomputable section
namespace StarkGen.Zk.Prefix.Minors
open Bytecode Polynomial Finset
open V2.Sound (M F Fresh prob adaptive root_count cover)
open scoped Classical V2.Sound.Concrete
variable {d : Description} {Ω : Type} [Fintype Ω]

structure Selection (d : Description) where
  base : BaseObs (cfgOf d) M F →ₗ[M] Free d M
  spare : Direct (cfgOf d) F →ₗ[F] Spare (cfgOf d) F

def product (reg : Registered d) (s : Selection d) (v : Draw (cfgOf d) M F) : F :=
  let t := (tape reg v).toMaps
  algebraMap M F (LinearMap.det (t.basePad.comp s.base)) *
    LinearMap.det (t.sparePad.comp s.spare) *
    (v.uv.1.1 * v.uv.2.2 - v.uv.1.2 * v.uv.2.1)

private theorem onto {L X Y : Type} [Field L] [AddCommGroup X] [AddCommGroup Y]
    [Module L X] [Module L Y] [FiniteDimensional L Y] (f : X →ₗ[L] Y) (s : Y →ₗ[L] X)
    (h : LinearMap.det (f.comp s) ≠ 0) : LinearMap.range f = ⊤ := by
  have u := (LinearMap.isUnit_iff_isUnit_det (f.comp s)).mpr (isUnit_iff_ne_zero.mpr h)
  apply LinearMap.range_eq_top.mpr
  exact Function.Surjective.of_comp ((Module.End.isUnit_iff _).mp u).2

theorem pass (reg : Registered d) (s : Selection d) (v : Draw (cfgOf d) M F)
    (h : product reg s v ≠ 0) : columnGuard reg v := by
  simp only [product,ne_eq,mul_eq_zero,not_or,map_eq_zero,sub_eq_zero] at h
  exact (columns_iff reg v).mpr ((guard_iff reg v).mpr
    ⟨onto _ _ h.1.1,onto _ _ h.1.2,h.2⟩)

/-- Read backwards from the product of cleared minors. At a step the
previous function can be a coefficient of the univariate polynomial.
The history for the conditional atom excludes that step's draw. -/
inductive Descent (Ω : Type) [Fintype Ω] : (Ω → F) → ℚ → Prop
  | start (g : Ω → F) (ok : ∀ x, g x ≠ 0) : Descent Ω g 0
  | step {g : Ω → F} {c : ℚ} (prev : Descent Ω g c)
      {I : Type} [Fintype I] (past : Ω → I) (draw : Ω → F)
      (p : I → F[X]) (degree : ℕ) (atom : ℚ) (pos : 0 ≤ atom)
      (law : Fresh past draw atom)
      (bound : ∀ i, (p i).natDegree ≤ degree)
      (nz : ∀ x, g x ≠ 0 → p (past x) ≠ 0) :
      Descent Ω (fun x => (p (past x)).eval (draw x)) (c + degree * atom)

def zeros (g : Ω → F) := univ.filter fun x => g x = 0

theorem roots [Nonempty Ω] {g : Ω → F} {c : ℚ} (cert : Descent Ω g c) :
    prob (zeros g) ≤ c := by
  induction cert with
  | start g ok => simp [zeros,prob,ok]
  | @step g c prev I _ past draw p degree atom pos law bound nz ih =>
    let bad (i : I) := if p i = 0 then (∅ : Finset F) else
      univ.filter fun y => (p i).eval y = 0
    let e := univ.filter fun x => draw x ∈ bad (past x)
    have small : prob e ≤ degree * atom := by
      apply adaptive pos law bad _ (fun _ h => (mem_filter.mp h).2)
      intro i
      unfold bad
      split
      · simp
      · exact root_count ‹_› (bound i) _ (fun _ h => (mem_filter.mp h).2)
    have sub : zeros (fun x => (p (past x)).eval (draw x)) ⊆ zeros g ∪ e := by
      intro x hx
      by_cases h : g x = 0
      · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,h⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,by
          unfold bad; rw [ite_eq_right (nz x h)]; exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hx).2⟩⟩)
    refine (V2.Sound.prob_mono sub).trans (le_trans ?_ (add_le_add ih small))
    unfold prob
    rw [← add_div, ← Nat.cast_add]
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (card_union_le ..)) (by positivity)

theorem failure [Nonempty Ω] (reg : Registered d) (s : Selection d)
    (v : Ω → Draw (cfgOf d) M F) (clear : Ω → F) {c : ℚ}
    (cert : Descent Ω (fun x => clear x * product reg s (v x)) c) :
    prob (univ.filter fun x => ¬columnGuard reg (v x)) ≤ c := by
  apply le_trans _ (roots cert)
  apply V2.Sound.prob_mono
  intro x hx
  have e := not_imp_comm.mp (pass reg s (v x)) (mem_filter.mp hx).2
  exact mem_filter.mpr ⟨mem_univ _,mul_eq_zero_of_right _ e⟩

#print axioms pass
#print axioms roots
#print axioms failure
end StarkGen.Zk.Prefix.Minors
