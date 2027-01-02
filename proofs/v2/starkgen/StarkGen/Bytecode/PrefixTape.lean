import StarkGen.Bytecode.PrefixWrites
import StarkGen.Bytecode.PrefixMessages

/-! Observation columns of solmath-stark-prover/src/prefix.rs::ranks.
The query inputs here are the line nodes after domain correction. -/
noncomputable section
namespace StarkGen.Zk.Prefix
open Bytecode Finset
open scoped Classical
variable {d : Description} {M F : Type} [Field M] [Field F] [Algebra M F]
local notation "cfg" => cfgOf d

structure Draw (c : Config) (M F : Type) where
  alpha : Fin c.n → F
  eta : F
  ood : Fin c.k → F × F
  node : Fin c.q → M
  uv : (F × F) × (F × F)
  weights : Weights c F × Weights c F

def factors {L : Type} [Field L] (x : L) (width j : ℕ) :=
  ∏ i ∈ range width, if j.testBit i then (fun t : L => 2*t*t-1)^[i] x else 1

variable (reg : Registered d) (a : Draw (cfgOf d) M F)

def pointWeight (i : Fin ((cfg).openings-1+(cfg).k)) (r : IOP.Row cfg) : F :=
  if h : i.val < d.shape.nOpen then openW (d.openingAt i.val) a.alpha r
  else
    let j := ((order reg).symm r).val
    let z := a.ood ⟨i.val-d.shape.nOpen,by
      have hi := i.isLt
      change i.val < d.shape.nOpen + (if d.protocol.zk then 1 else 0) - 1 + (cfg).k at hi
      split at hi <;> omega⟩
    factors z.1 ((cfg).n-1) (j/2) * (if j%2 = 0 then 1 else z.2)

def fibreWeight (i : Fin (4*(cfg).q)) (r : IOP.Row cfg) : M :=
  let j := ((order reg).symm r).val
  if j%4 = i.val%4 then factors (a.node ⟨i.val/4,by omega⟩) ((cfg).n-2) (j/4) else 0

def observations : Column cfg F →ₗ[F] Obs cfg F where
  toFun x := ((fun i => ∑ r, x r * pointWeight reg a i r,
    fun i => ∑ r, x r * algebraMap M F (fibreWeight reg a i r)),
    ∑ r, x r * (verifierZk d (K := F)).weight a.alpha r)
  map_add' := by intros; ext <;> simp [add_mul,sum_add_distrib]
  map_smul' := by intros; ext <;> simp [mul_sum,mul_assoc]

def baseObservations : Column cfg M →ₗ[M] BaseObs cfg M F where
  toFun x := ((fun i => ∑ r, algebraMap M F (x r) * pointWeight reg a i r,
    fun i => ∑ r, x r * fibreWeight reg a i r),
    ∑ r, algebraMap M F (x r) * (verifierZk d (K := F)).weight a.alpha r)
  map_add' := by intros; ext <;> simp [add_mul,sum_add_distrib]
  map_smul' := by intros; ext <;> simp [mul_sum,mul_assoc] <;> simp [Algebra.smul_def,mul_sum]

def tape : Tape d M F where
  x := a.alpha
  eta := a.eta
  constraint := 0
  selected := writeMask reg
  weights := a.weights
  base := baseObservations reg a
  observe := observations reg a
  compatible := by
    intro x
    ext <;> simp [observations,baseObservations,liftObs,liftBase,map_sum]
  spare := writeSpare reg
  uv := a.uv

theorem packing (hm : d.masked = true) : Packing d (tape reg a) where
  zero := spare_zero reg hm
  constant m i := by change writeMask reg m _ = _; rw [mask_write reg hm]; rfl
  positive m i j := by change writeMask reg m _ = _; rw [mask_write reg hm]; rfl
  last _ := rfl

theorem semantic : Semantic d reg (tape reg a) := by
  intro x i hi
  change (∑ r, x r * pointWeight reg a ⟨i,_⟩ r) = _
  simp only [pointWeight,hi,dite_true]
  rfl

#print axioms packing
#print axioms semantic
end StarkGen.Zk.Prefix
