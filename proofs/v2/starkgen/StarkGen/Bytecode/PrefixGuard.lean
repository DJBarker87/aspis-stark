import StarkGen.Bytecode.ActiveRows
import StarkGen.Bytecode.Prefix
import StarkGen.Zk.Basis

/-! Direct observation spaces of one fixed prefix tape. Keep the base
fibres over M. The last scalar in each observation is the mask opening. -/
noncomputable section
namespace StarkGen.Zk.Prefix
open Bytecode Finset
open scoped Classical

abbrev Column (c : Config) (F : Type) := IOP.Row c → F
abbrev FreeIndex (d : Description) := {r : IOP.Row (cfgOf d) // freeRow d (rowIdx r)}
instance (d : Description) : Fintype (FreeIndex d) := Fintype.ofFinite _
abbrev Free (d : Description) (F : Type) := FreeIndex d → F
abbrev Spare (c : Config) (F : Type) := Fin (2^c.n-c.n*(c.dR+1)) → F
abbrev Points (c : Config) (F : Type) := Fin (c.openings-1+c.k) → F
abbrev Fibres (c : Config) (F : Type) := Fin (4*c.q) → F
abbrev Direct (c : Config) (F : Type) := Points c F × Fibres c F
abbrev Obs (c : Config) (F : Type) := Direct c F × F
abbrev BaseObs (c : Config) (M F : Type) := (Points c F × Fibres c M) × F
abbrev Bases (c : Config) := Fin c.base
abbrev Helpers (c : Config) := Fin (c.cols-c.base-3)
abbrev Pads (d : Description) (M F : Type) := (Bases (cfgOf d) → Free d M) × (Helpers (cfgOf d) → Free d F)
abbrev Readings (c : Config) (M F : Type) :=
  (Bases c → BaseObs c M F) × (Helpers c → Obs c F)

variable {c : Config} {M F : Type} [Field M] [Field F] [Algebra M F]

variable {d : Description}

/-- Extend by zero across each active run and its reserved successor, if any. -/
def free (d : Description) (L : Type) [Field L] : Free d L →ₗ[L] Column (cfgOf d) L where
  toFun p r := if h : freeRow d (rowIdx r) then p ⟨r,h⟩ else 0
  map_add' := by intros; funext i; simp only [Pi.add_apply]; split <;> simp
  map_smul' := by intros; funext i; simp only [RingHom.id_apply,Pi.smul_apply]; split <;> simp

def liftBase (v : Column c M) : Column c F := fun r => algebraMap M F (v r)

def liftObs (v : BaseObs c M F) : Obs c F :=
  ((v.1.1,fun j => algebraMap M F (v.1.2 j)),v.2)

theorem free_cast (p : Free d M) :
    free d F (fun j => algebraMap M F (p j)) = liftBase (free d M p) := by
  funext r
  simp only [free,liftBase,LinearMap.coe_mk,AddHom.coe_mk]
  split <;> simp

structure Maps (d : Description) (M F : Type) [Field M] [Field F] [Algebra M F] where
  base : Column (cfgOf d) M →ₗ[M] BaseObs (cfgOf d) M F
  observe : Column (cfgOf d) F →ₗ[F] Obs (cfgOf d) F
  compatible : ∀ x, observe (liftBase x) = liftObs (base x)
  spare : Spare (cfgOf d) F →ₗ[F] Column (cfgOf d) F
  uv : (F × F) × (F × F)

namespace Maps
variable (t : Maps d M F)

def basePad := t.base.comp (free d M)
def extPad := t.observe.comp (free d F)
def sparePad := (LinearMap.fst F (Direct (cfgOf d) F) F).comp (t.observe.comp t.spare)

/-- Full row rank means the linear map has range equal to the entire
codomain. The base codomain has 5(o+k+1)+4q coordinates when [F:M]=5. -/
structure Guard : Prop where
  baseRank : LinearMap.range t.basePad = ⊤
  spareRank : LinearMap.range t.sparePad = ⊤
  det : t.uv.1.1 * t.uv.2.2 ≠ t.uv.1.2 * t.uv.2.1

def basis (ok : t.Guard) : Column (cfgOf d) F × Column (cfgOf d) F ≃+ Column (cfgOf d) F × Column (cfgOf d) F :=
  uvBasis _ _ _ _ ok.det

/-- Base surjectivity supplies the extension rows and each individual
unit fibre. The F-span of the latter gives arbitrary extension fibres. -/
theorem ext_onto (ok : t.Guard) : Function.Surjective t.extPad := by
  have mem (a : BaseObs (cfgOf d) M F) : liftObs a ∈ LinearMap.range t.extPad := by
    obtain ⟨p,rfl⟩ := LinearMap.range_eq_top.mp ok.baseRank a
    refine ⟨fun j => algebraMap M F (p j),?_⟩
    change t.observe (free d F _) = liftObs (t.base (free d M p))
    rw [free_cast,t.compatible]
  rintro ⟨⟨x,y⟩,z⟩
  change ((x,y),z) ∈ LinearMap.range t.extPad
  let unit := fun i : Fin (4*(cfgOf d).q) => (((0,fun j => if i = j then 1 else 0),0) : BaseObs (cfgOf d) M F)
  have eq : ((x,y),z) = liftObs (((x,0),z) : BaseObs (cfgOf d) M F) +
      ∑ i, y i • liftObs (unit i) := by
    ext j <;> simp [liftObs,unit,Prod.fst_sum,Prod.snd_sum,Finset.sum_apply]
  rw [eq]
  exact Submodule.add_mem _ (mem _) (Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (mem _))

def pad : Pads d M F →+ Readings (cfgOf d) M F where
  toFun p := (fun i => t.basePad (p.1 i),fun i => t.extPad (p.2 i))
  map_zero' := by ext <;> simp
  map_add' := by intros; ext <;> simp

theorem padding_onto (ok : t.Guard) : Function.Surjective t.pad := by
  rintro ⟨a,b⟩
  choose p hp using fun i => LinearMap.range_eq_top.mp ok.baseRank (a i)
  choose q hq using fun i => t.ext_onto ok (b i)
  exact ⟨(p,q),Prod.ext (funext hp) (funext hq)⟩

#print axioms ext_onto
#print axioms padding_onto
end Maps
end StarkGen.Zk.Prefix
