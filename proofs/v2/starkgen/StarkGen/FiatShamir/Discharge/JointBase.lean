import StarkGen.FiatShamir.Discharge.LeafValues
import StarkGen.FiatShamir.Discharge.Projection

/-! Commute the sum over columns in joint_base_g with the four
channels and the weighted sum over sampled fibres. -/
open V2.Sound V2.Sound.RO Finset
open V2.Sound.Record (excluded)
open StarkGen.Bytecode StarkGen.Domain
open scoped Classical V2.Sound.Concrete
noncomputable section
namespace StarkGen.FiatShamir.Discharge.Rust

def axis {K : Type} [Field K] (v : Fin 4 → K) (k : Fin 4) :=
  channels4 (v 0) (v 1) (v 2) (v 3) 1 1 k

private theorem axis_sum {J : Type} [Fintype J] (v : J → Fin 4 → F) (g : J → G)
    (k : Fin 4) (p : F) :
    (∑ j, g j * toG (axis (v j) k * p)) =
      axis (fun i => ∑ j, g j * toG (v j i)) k * toG p := by
  fin_cases k <;> simp [axis,channels4,map_mul,mul_add,mul_sub,
    add_mul,sub_mul,sum_add_distrib,sum_sub_distrib,sum_mul,mul_assoc]

private theorem scale_channel (x y r : F) (k : Fin 4) :
    toG (r/4 * circleScale x y k) =
      ([1,(toG y)⁻¹,(toG x)⁻¹,(toG x)⁻¹*(toG y)⁻¹].getD k.val 0 / 4) * toG r := by
  fin_cases k <;> simp [circleScale,List.getD,map_ofNat] <;> ring

private theorem merge_columns (cfg : StarkGen.Config) (pos : 0 < cfg.cols)
    (g : List G) (v : ℕ → F) :
    toG (v 0) + ∑ j ∈ range (cfg.cols-1), g.getD (j+1) 0 * toG (v (j+1)) =
      StarkGen.IOP.batch cfg (fun j => g.getD (j.val+1) 0) (fun j => toG (v j.val)) := by
  rw [StarkGen.IOP.batch_split _ pos,← Fin.sum_univ_eq_sum_range]
  rfl

variable (d : Description) (reg : Registered d)
local notation "c" => cfgOf d
local notation "I" => Last (depthOf d reg)
local notation "D₀" => geometry (cfgOf d) (depthOf d reg)
local instance : Nonempty (StarkGen.Sample c I) := sample_exists d reg

def fibreData (d : Description) (l : Layout) (q : Bytes) (j : Fin (cfgOf d).cols)
    (i : Fin 4) := colValue d l q j.val i.val

include reg in
theorem joint_channels (l : Layout) (hl : layout d = some l)
    (openings : Bytes) (g : List G) (circle : List F) (k : Fin 4) :
    jointBaseG d l openings g circle k =
      ∑ i : Fin (cfgOf d).q, axis (fun s =>
        StarkGen.IOP.batch c (fun j => g.getD (j.val+1) 0) (fun j => toG
          (fibreData d l (slice openings (i.val*l.opening) l.opening) j s))) k *
          toG (circle.getD (k.val*(cfgOf d).q+i.val) 0) := by
  have pos : 0 < (cfgOf d).cols :=
    lt_of_le_of_lt (Nat.zero_le _) (StarkGen.Config.ok128_sound reg.2.2).1.base_lt
  have cols : l.cols = (cfgOf d).cols := (layout_rows reg hl).1
  let v := fun j => ∑ i ∈ range (cfgOf d).q,
    let a := colValue d l (slice openings (i*l.opening) l.opening) j
    channels4 (a 0) (a 1) (a 2) (a 3) 1 1 k * circle.getD (k.val*(cfgOf d).q+i) 0
  unfold jointBaseG
  dsimp only
  rw [cols]
  refine (merge_columns c pos g v).trans ?_
  simp only [StarkGen.IOP.batch, smul_eq_mul,v,map_sum,mul_sum]
  rw [sum_comm,← Fin.sum_univ_eq_sum_range]
  exact sum_congr rfl fun i _ =>
    axis_sum (fibreData d l (slice openings (i.val*l.opening) l.opening)) _ k _

theorem circle_value (l : Layout) (hl : layout d = some l) (q : Bytes) (size : q.length = l.opening)
    (u : First (depthOf d reg)) (T : StarkGen.IOP.Messages c I M F G) (leaves : GenLeaves I Bytes)
    (base : leaves.first u = leafInput l 0 q) (helpers : leaves.second u = leafInput l 1 q)
    (w : StarkGen.IOP.Coins c D₀ excluded) (k : Fin 4) (r : F) :
    axis (fun s => StarkGen.IOP.batch c (StarkGen.IOP.γ c D₀ excluded w)
      (fun j => toG (fibreData d l q j s))) k *
        toG (r/4 * circleScale (toF (fibrePt u).1) (toF (fibrePt u).2) k) =
    StarkGen.IOP.U c D₀ excluded (genFill (leafLayout d reg) T leaves) w k u * toG r := by
  let a := fun s => StarkGen.IOP.batch c (StarkGen.IOP.γ c D₀ excluded w)
    (fun j => toG (fibreData d l q j s))
  let v := fun s => StarkGen.IOP.Bword c D₀ excluded (genFill (leafLayout d reg) T leaves) w (u,s)
  let den := fun s => (1+Geom.toG (tNode (u,s))^2)^(lineDegree (d.shape.n-4)*2+2)
  have cancel (s : Fin 4) : v s / den s = a s := by
    have scale : v s = Geom.toG (factorAt d.shape.n u s) * a s := by
      change StarkGen.IOP.batch c _ (fun j => toG (StarkGen.IOP.word c D₀
        (genFill (leafLayout d reg) T leaves) (u,s) j)) = _
      simp only [a,StarkGen.IOP.batch,smul_eq_mul,mul_sum]
      refine sum_congr rfl fun j _ => ?_
      rw [circle_leaf d reg l hl q size u s j T leaves base helpers,map_mul,mul_left_comm]
      rfl
    rw [scale]
    exact factor_cancel d.shape.n u s (a s)
  rw [scale_channel,← mul_assoc]
  exact congrArg (· * toG r) (circle_channel (toG (toF (fibrePt u).1))
    (toG (toF (fibrePt u).2)) den v a cancel k).symm

#print axioms joint_channels
#print axioms circle_value
end StarkGen.FiatShamir.Discharge.Rust
