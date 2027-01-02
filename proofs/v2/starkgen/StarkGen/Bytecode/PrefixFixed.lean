import StarkGen.Bytecode.PrefixTable
import P4.Exact

noncomputable section
namespace StarkGen.Zk.Prefix
open Bytecode
open V2.Sound (M F card_f)
open scoped Classical V2.Sound.Concrete
variable {d : Description} {K I : Type} [Field K]
local notation "cfg" => cfgOf d
variable (reg : Registered d) (input : ℕ → F) (bit : ℕ → Bool) (ξ : F)
    (a : Draw (cfgOf d) M F) (z : Coins (cfgOf d) F)
local notation "t" => tape reg a

def simulator (ok : (t).toMaps.Guard) (pub : Public cfg M F) :=
  simulate (t).observe.toAddMonoidHom ((t).toMaps.basis ok)
    (fun x r => finish a.alpha r - a.eta * equation d reg input bit ξ t z x)
    (t).aggregate (render a.alpha pub)

theorem simulate_balanced (sc : Scope d) (hm : d.masked = true)
    (ok : (t).toMaps.Guard) (pub : Public cfg M F)
    (build : IOP.Witness cfg M → Helpers cfg → Column cfg F) (w : IOP.Witness cfg M)
    (bal : Balanced d input bit ξ t z build w) :
    distribution t ok pub (proverOf d input bit ξ t z build) w =
      simulator reg input bit ξ a z ok pub := by
  let u := { (t) with constraint := equation d reg input bit ξ t z }
  have p := packing reg a hm
  have pu : Packing d u := ⟨p.zero,p.constant,p.positive,p.last⟩
  have two : (2:F) ≠ 0 := by simpa using natCast_ne_zero card_f 2 (by decide) (by decide)
  rw [distribution_eq hm card_f t ok p]
  apply simulated reg hm card_f u ok pu
  intro pad
  exact ⟨_,honest_levels two ⟨bal pad,interpolate input bit ξ t z reg sc build w pad,
    endpoint reg input bit ξ t z (semantic reg a) (fill (w,build w) pad)⟩⟩

variable (D : IOP.Geometry (cfgOf d) I M F K)
local notation "R" => relOf d input bit ξ D (verifierZk d)

inductive Plan (d : Description) where
  | empty (h : d.tables.length = 0)
  | table (u : Placement d)

def builder (plan : Plan d) : IOP.Witness cfg M → Helpers cfg → Column cfg F :=
  match plan with
  | .empty _ => 0
  | .table u => helpers bit D u z.copy

def safeAt (plan : Plan d) (w : IOP.Witness cfg M) : Prop :=
  match plan with
  | .empty _ => True
  | .table _ => noPoles d bit (IOP.liftTrace cfg D w) z.copy

theorem registered_simulation (sc : Scope d) (hm : d.masked = true)
    (ok : (t).toMaps.Guard) (pub : Public cfg M F) (plan : Plan d)
    (w : IOP.Witness cfg M) (hw : IOP.Valid cfg R w) (safe : safeAt bit z D plan w) :
    distribution t ok pub (proverOf d input bit ξ t z (builder bit z D plan)) w =
      simulator reg input bit ξ a z ok pub := by
  apply simulate_balanced reg input bit ξ a z sc hm
  have emb : D.b = algebraMap M F := Subsingleton.elim _ _
  cases plan with
  | empty h => exact balanced_empty input bit ξ D reg sc hm emb h _ _ w hw
  | table u => exact balanced_table input bit ξ D u w card_f reg sc hm emb _ z safe hw

theorem masking_empty (sc : Scope d) (hm : d.masked = true) (ht : d.tables.length = 0)
    (ok : (t).toMaps.Guard) (pub : Public cfg M F) (w w' : IOP.Witness cfg M)
    (hw : IOP.Valid cfg R w) (hw' : IOP.Valid cfg R w') :
    distribution t ok pub (proverOf d input bit ξ t z 0) w =
      distribution t ok pub (proverOf d input bit ξ t z 0) w' :=
  (registered_simulation reg input bit ξ a z D sc hm ok pub (.empty ht) w hw trivial).trans
    (registered_simulation reg input bit ξ a z D sc hm ok pub (.empty ht) w' hw' trivial).symm

#print axioms simulate_balanced
#print axioms registered_simulation
#print axioms masking_empty
end StarkGen.Zk.Prefix
