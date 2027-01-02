import StarkGen.Bytecode.SeededMerged

/-! The two local satisfaction tests on the masked polynomial. -/
noncomputable section
namespace StarkGen.Zk.Prefix.Seeded
open Bytecode V2.ZK V2.ZK.Hybrid
open V2.Sound (M F)
open V2.Sound.RO (Digest radix)
open scoped Classical V2.Sound.Concrete
set_option synthInstance.maxSize 1024

namespace SourceModel
open V2.Sound.RO (reduce)

open Finset
open V2.Sound (card_f)
variable {d : Description} {K I : Type} [Field K]
local notation "cfg" => cfgOf d

theorem self_checks (reg : Registered d) (sc : Scope d) (hm : d.masked = true)
    (input : ℕ → F) (bit : ℕ → Bool) (ξ : F) (a : Draw cfg M F) (z : Coins cfg F)
    (D : IOP.Geometry cfg I M F K) (w : IOP.Witness cfg M)
    (valid : IOP.Valid cfg (relOf d input bit ξ D (verifierZk d)) w)
    (plan : Plan d) (safe : safeAt bit z D plan w)
    (p : Pads d M F) (m : Mask cfg F) (s : Spare cfg F) :
    let t := tape reg a
    let b := proverOf d input bit ξ t z (builder bit z D plan)
    let cols := fill (ordinary b w) p
    let g := fun x => evaluate x m + constraintAt d input bit ξ t z.copy z.theta z.zeta z.mu cols x
    let u : RoundsOf cfg F := sampleRounds m + (0,b.offset w p)
    (∀ i : Fin (cfg).n, running a.alpha u i.val = slice g a.alpha i 0 + slice g a.alpha i 1) ∧
      running a.alpha u (cfg).n = (t.observe (t.maskCol m s)).2 +
        a.eta * equation d reg input bit ξ t z (active t.toMaps cols) := by
  intro t b cols g u
  have two : (2:F) ≠ 0 := by simpa using natCast_ne_zero card_f 2 (by decide) (by decide)
  have bal : Balanced d input bit ξ t z (builder bit z D plan) w := by
    have emb : D.b = algebraMap M F := Subsingleton.elim _ _
    cases plan with
    | empty h => exact balanced_empty input bit ξ D reg sc hm emb h _ _ w valid
    | table v => exact balanced_table input bit ξ D v w card_f reg sc hm emb _ z safe valid
  have last := endpoint reg input bit ξ t z (Prefix.semantic reg a) cols
  have honest := (wire_honest (c := cfg) two a.alpha g u
    (masked_slices card_f t.x m _ _ _ ⟨bal p,
      interpolate input bit ξ t z reg sc (builder bit z D plan) w p,last⟩)).1
  constructor
  · intro i
    rw [honest _ i.isLt.le,split_level two]
  · have hn (v : Fin (cfg).n → Bool) :
        (fun j : Fin (cfg).n => if j.val < (cfg).n then a.alpha j else boolPt v j) = a.alpha := by
      funext j; simp [j.isLt]
    have eq : Prefix.level g a.alpha (cfg).n = g a.alpha := by
      simp only [Prefix.level,hn,sum_const,card_univ,Fintype.card_fun,Fintype.card_bool,
        Fintype.card_fin,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat]
      field_simp
    rw [honest _ le_rfl,eq,observe_mask t hm (packing reg a hm)]
    exact congrArg (evaluate t.x m + ·) last

#print axioms self_checks
end SourceModel
end StarkGen.Zk.Prefix.Seeded
