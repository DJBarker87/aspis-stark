import StarkGen.Bytecode.PrefixGuard
import StarkGen.Bytecode.PrefixRounds

noncomputable section
namespace StarkGen.Zk.Prefix
open Bytecode Finset
open scoped Classical

abbrev Ordinary (c : Config) (M F : Type) :=
  (Bases c → Column c M) × (Helpers c → Column c F)
abbrev Weights (c : Config) (F : Type) := (Bases c → F) × (Helpers c → F) × F

variable {d : Description} {c : Config} {M F : Type} [Field M] [Field F] [Algebra M F]

/-- Insert the independent uniform padding in each ordinary column. -/
def fill (a : Ordinary (cfgOf d) M F) (p : Pads d M F) : Ordinary (cfgOf d) M F :=
  (fun i => free d M (p.1 i) + a.1 i,fun i => free d F (p.2 i) + a.2 i)

def active (t : Maps d M F) (a : Ordinary (cfgOf d) M F) : Readings (cfgOf d) M F :=
  (fun i => t.base (a.1 i),fun i => t.observe (a.2 i))

theorem read_fill (t : Maps d M F) (a : Ordinary (cfgOf d) M F) (p : Pads d M F) :
    active t (fill a p) = t.pad p + active t a := by
  apply Prod.ext <;> funext i <;> exact map_add _ _ _

/-- One component of the batch in the basis of the U,V multipliers. -/
def mix (w : Weights c F) (a : Ordinary c M F) (z : Column c F) : Column c F :=
  (∑ i, w.1 i • liftBase (a.1 i)) + (∑ i, w.2.1 i • a.2 i) + w.2.2 • z

def mixObs (w : Weights c F) (a : Readings c M F) (z : Obs c F) : Obs c F :=
  (∑ i, w.1 i • liftObs (a.1 i)) + (∑ i, w.2.1 i • a.2 i) + w.2.2 • z

theorem observe_mix (t : Maps d M F) (w : Weights (cfgOf d) F) (a : Ordinary (cfgOf d) M F) (z : Column (cfgOf d) F) :
    t.observe (mix w a z) = mixObs w (active t a) (t.observe z) := by
  simp only [mix,mixObs,active,map_add,map_sum,map_smul,t.compatible]

abbrev Mask (c : Config) (F : Type) := Coeff F c.n c.dR
abbrev RoundsOf (c : Config) (F : Type) := Transcript F c.n c.dR

structure Tape (d : Description) (M F : Type) [Field M] [Field F] [Algebra M F] extends Maps d M F where
  x : Fin (cfgOf d).n → F
  eta : F
  constraint : Readings (cfgOf d) M F → F
  selected : Mask (cfgOf d) F → Column (cfgOf d) F
  weights : Weights (cfgOf d) F × Weights (cfgOf d) F

namespace Tape
variable (t : Tape d M F)

def maskCol (m : Mask (cfgOf d) F) (s : Spare (cfgOf d) F) := t.spare s + t.selected m

def nonMask (m : Mask (cfgOf d) F) := (t.observe (t.selected m)).1

def other (ok : t.toMaps.Guard) (a : Ordinary (cfgOf d) M F) (p : Pads d M F) (m : Mask (cfgOf d) F)
    (s : Spare (cfgOf d) F) :=
  t.toMaps.basis ok (mix t.weights.1 (fill a p) (t.maskCol m s),
    mix t.weights.2 (fill a p) (t.maskCol m s))

def aggregate (a : Readings (cfgOf d) M F) (r : Direct (cfgOf d) F) (z : F) :=
  (mixObs t.weights.1 a (r,z),mixObs t.weights.2 a (r,z))

def terminal (a : Readings (cfgOf d) M F) (r : RoundsOf (cfgOf d) F) :=
  finish t.x r - t.eta * t.constraint a

end Tape

/-- The spare injection leaves the final h positions alone, and the selected
injection packs constants first. The last row of T is the mask opening. -/
structure Packing (d : Description) (t : Tape d M F) : Prop where
  zero : ∀ s i j, t.spare s (maskIndex d i j) = 0
  constant : ∀ m i, t.selected m (maskIndex d i 0) = m.1 i
  positive : ∀ m i (j : Fin (cfgOf d).dR), t.selected m (maskIndex d i j.succ) = m.2 i j
  last : ∀ col, (t.observe col).2 = ∑ r, col r * (verifierZk d (K := F)).weight t.x r

variable (t : Tape d M F)
local notation "cfg" => cfgOf d

theorem observe_mask (hm : d.masked = true) (pack : Packing d t)
    (m : Mask cfg F) (s : Spare cfg F) :
    t.observe (t.maskCol m s) =
      (t.toMaps.sparePad s + t.nonMask m,evaluate t.x m) := by
  apply Prod.ext
  · rw [Tape.maskCol,map_add]; rfl
  · rw [pack.last,verifierZk,ite_eq_left hm]
    apply packed_eval
    · intro i; simp only [Tape.maskCol,Pi.add_apply,pack.zero,pack.constant,zero_add]
    · intro i j; simp only [Tape.maskCol,Pi.add_apply,pack.zero,pack.positive,zero_add]

theorem batch (hm : d.masked = true) (pack : Packing d t) (ok : t.toMaps.Guard)
    (a : Ordinary cfg M F) (p : Pads d M F) (m : Mask cfg F) (s : Spare cfg F) :
    project t.observe.toAddMonoidHom (t.toMaps.basis ok) (t.other ok a p m s) =
      t.aggregate (t.toMaps.pad p + active t.toMaps a) (t.toMaps.sparePad s + t.nonMask m)
        (evaluate t.x m) := by
  unfold project Tape.other
  rw [AddMonoidHom.comp_apply,AddEquiv.coe_toAddMonoidHom,AddEquiv.symm_apply_apply]
  apply Prod.ext
  · exact (observe_mix t.toMaps t.weights.1 (fill a p) (t.maskCol m s)).trans
      (by rw [read_fill,observe_mask t hm pack]; rfl)
  · exact (observe_mix t.toMaps t.weights.2 (fill a p) (t.maskCol m s)).trans
      (by rw [read_fill,observe_mask t hm pack]; rfl)

#print axioms observe_mask
#print axioms batch
end StarkGen.Zk.Prefix
