import StarkGen.Bytecode.PrefixOrder
import StarkGen.StrategyDefs

/-! A circle coefficient has a logical AIR row. The two coordinates
agree only for descriptions whose digit permutation is the identity.
The OOD slots are evaluations of the circle polynomial itself. -/
open scoped Classical
noncomputable section
namespace StarkGen.FiatShamir
open Bytecode IOP

def logicalRows {d : Description} (reg : Registered d) :
    Equiv.Perm (Row (cfgOf d)) :=
  let number : Row (cfgOf d) ≃ Fin (2^(cfgOf d).n) :=
    ⟨fun r => ⟨rowIdx r, row_lt (dim reg.1) r⟩, fun i => rowOf i.val,
      row_inverse, fun i => Fin.ext (index_inverse (dim reg.1) i.isLt)⟩
  number.trans (Equiv.ofBijective _ (Zk.Prefix.coefficient_permutation reg))

theorem logicalRows_apply {d : Description} (reg : Registered d) (r : Row (cfgOf d)) :
    logicalRows reg r = rowOf (logicalIndex d (rowIdx r)) := rfl

variable {c : Config} {B E K I : Type} [Field B] [Field E] [Field K]
variable (p : Equiv.Perm (Row c))

def logicalTrace {J V : Type} (t : J → Row c → V) : J → Row c → V :=
  fun j r => t j (p.symm r)

def coefficientAir (A : Air c I E K) : Air c I E K :=
  { A with
    weight := fun x pts j r =>
      A.weight x pts j (if j.val < c.openings then p r else r)
    inactive := fun r => A.inactive (p r)
    rows := fun z t r => A.rows z (logicalTrace p t) (p r)
    sums := fun t => A.sums (logicalTrace p t)
    maskTotal := fun t => A.maskTotal (logicalTrace p t)
    link := fun t => A.link (logicalTrace p t) }

variable (D : Geometry c I B E K) (A : Air c I E K)
  (bits : Bits c ≃ Row c) (L : BaseTrace c E → Links c E)

theorem coefficient_claims (t : IOP.Trace c E) (x : Fin c.n → E) (pts : Fin c.k → E) :
    claimsAt c D (coefficientAir p A) t x pts = claimsAt c D A (logicalTrace p t) x pts := by
  funext o j
  apply congrArg (Function.invFun D.e)
  unfold V2.Sound.IOP.dot
  rw [← Equiv.sum_comp p (fun r => D.e (logicalTrace p t j r) *
    A.weight x pts (Fin.castLE (openings_le c) o) r)]
  simp only [coefficientAir, Fin.val_castLE, o.isLt, ite_true, logicalTrace, Equiv.symm_apply_apply]

theorem coefficient_sumchecks (laws : SumcheckLaws c D A bits) :
    SumcheckLaws c D (coefficientAir p A) (bits.trans p.symm) := by
  refine ⟨laws.evaluation, laws.finalEval, ?_, ?_⟩
  · intro x pts i
    have h : ¬ (slot c i).val < c.openings := Nat.not_lt.mpr (Nat.le_add_right _ _)
    simp only [coefficientAir, h, ite_false, laws.oodWeight]
  · intro t z θ ζ μ η
    obtain ⟨f,h⟩ := laws.semantic (logicalTrace p t) z θ ζ μ η
    refine ⟨f, ?_, ?_, h.degree⟩
    · intro x pts
      rw [coefficient_claims]
      exact h.terminal x pts
    · rw [h.total]
      simp only [booleanTotal, coefficientAir, Equiv.trans_apply, Equiv.apply_symm_apply]

theorem coefficient_laws {slots : LogUpSlots c} (laws : AirLaws c D A bits L slots) :
    AirLaws c D (coefficientAir p A) (bits.trans p.symm) (fun t => L (logicalTrace p t)) slots := by
  have s := coefficient_sumchecks p D A bits laws.sumchecks
  refine ⟨s.evaluation, s.finalEval, s.oodWeight, s.semantic, laws.char,
    fun t => laws.links (logicalTrace p t), fun t => laws.linkDegree (logicalTrace p t), ?_⟩
  intro t z
  have base : baseOf c (logicalTrace p t) = logicalTrace p (baseOf c t) := by
    funext j r
    simp only [logicalTrace, baseOf]
    split <;> rfl
  have h := laws.logUp (logicalTrace p t) z
  rw [base] at h
  constructor
  · intro zero
    exact h.1 (fun i => by simpa only [coefficientAir, Equiv.apply_symm_apply] using zero (p.symm i))
  · intro zero
    exact h.2 (fun i => by simpa only [coefficientAir, Equiv.apply_symm_apply] using zero (p.symm i))

theorem coefficient_rows {R : Relation c B E} (rows : RowLayout c D A (Equiv.refl _) R) :
    RowLayout c D (coefficientAir p A) p.symm R := by
  constructor
  · intro z t a ha i j
    have base : ∀ k r, baseOf c (logicalTrace p t) k r = D.b (logicalTrace p a k r) := by
      intro k r
      change _ = D.b (a k (p.symm r))
      rw [← ha k (p.symm r)]
      simp only [baseOf, logicalTrace]
      split <;> rfl
    simp only [coefficientAir, Equiv.apply_symm_apply]
    exact rows.rows z _ _ base i j
  · intro a
    exact rows.copies (logicalTrace p a)

#print axioms logicalRows_apply
#print axioms coefficient_claims
#print axioms coefficient_sumchecks
#print axioms coefficient_laws
#print axioms coefficient_rows
end StarkGen.FiatShamir
