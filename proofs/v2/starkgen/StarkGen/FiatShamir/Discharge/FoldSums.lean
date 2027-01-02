import StarkGen.FiatShamir.Discharge.JointBase

/-! The two cubics and the middle sum of line_sums_and_cubic_g.
All sums are over query positions in order of first occurrence. -/
open V2.Sound V2.Sound.RO Finset
open V2.Sound.Record (excluded)
open V2.Sound.RO.Exchange.Strict.Sequential (readG)
open StarkGen.Bytecode StarkGen.Domain
open scoped Classical V2.Sound.Concrete
noncomputable section
namespace StarkGen.FiatShamir.Discharge.Rust

def lineTerm (l : Layout) (x : Bytes) (geo : Geometry) (line : List (F × F))
    (k : Fin 4) (i : ℕ) :=
  let v := readG (x.drop (i*l.opening+l.c1Leaf+l.c2Leaf+64))
  let scale := fun j => toG (toF ((geo.inverses.getD i []).getD j 0))
  let r := line.getD i (0,0)
  channels4 (v 0) (v 1) (v 2) (v 3) (scale 2) (scale 3) k *
    toG (if k.val < 2 then r.1 else r.2)

private theorem line_scale (v : Fin 4 → G) (x y z r : F) (k : Fin 4) :
    channels4 (v 0) (v 1) (v 2) (v 3) (toG (x⁻¹)) (toG (y⁻¹)) k *
      toG (if k.val < 2 then r/4 else r/4*z⁻¹) =
    Geom.inv₁Fun (toG x) (toG y) (toG z) v k * toG r := by
  rw [line_channel,map_inv₀,map_inv₀,mul_assoc]
  split <;> simp [map_ofNat] <;> ring_nf <;> simp

variable (d : Description) (reg : Registered d)
local notation "c" => cfgOf d
local notation "I" => Last (depthOf d reg)
local notation "D₀" => geometry (cfgOf d) (depthOf d reg)
local instance : Nonempty (StarkGen.Sample c I) := sample_exists d reg

theorem line_value (l : Layout) (hl : layout d = some l) (x : Bytes)
    {qs : List ℕ} {hints : Bytes} {geo : Geometry} (ok : checkedGeometry d qs hints = some geo)
    (j : Fin (cfgOf d).q) (u : First (depthOf d reg)) (hq : qs.getD j.val 0 = idx u)
    (T : StarkGen.IOP.Messages c I M F G) (leaves : GenLeaves I Bytes)
    (fold : leaves.folded u.1 = leafInput l 2 (slice x (j.val*l.opening) l.opening))
    (r : F) :
    let W := genFill (leafLayout d reg) T leaves
    let w := powersF r (cfgOf d).q
    readG (x.drop (j.val*l.opening+l.c1Leaf+l.c2Leaf+64)) (qs.getD j.val 0 % 4) *
      toG (w.getD j.val 0) = W.V u * toG (r^j.val) ∧
    ∀ k, lineTerm l x geo (projected w geo).line k j.val =
      StarkGen.IOP.Vchan c D₀ W k u.1 * toG (r^j.val) := by
  intro W w
  have val (k : Fin 4) :
      readG (x.drop (j.val*l.opening+l.c1Leaf+l.c2Leaf+64)) k.val = W.V (u.1,k) := by
    change _ = readG ((leaves.folded u.1).drop 2) k.val
    rw [fold,folded_leaf l x j.val k (leaf_extents d l hl).2.2.2.2.1]
  constructor
  · have mod : idx u % 4 = u.2.val := by unfold idx; have := u.2.isLt; omega
    rw [hq,mod,val u.2]
    exact congrArg (W.V u * ·) (congrArg toG (power_at r _ j))
  · intro k
    let v := fun s => W.V (u.1,s)
    unfold lineTerm
    dsimp only [w]
    rw [line_projection d reg ok j u hq r,(geometry_row d reg qs hints geo ok j u hq).1]
    have atK (s : Fin 4) := val s
    change channels4 (readG _ (0 : Fin 4).val) (readG _ (1 : Fin 4).val)
      (readG _ (2 : Fin 4).val) (readG _ (3 : Fin 4).val)
      (toG (toF (lineX u.1)⁻¹)) (toG (toF (lineY u.1)⁻¹)) k * _ = _
    rw [atK 0,atK 1,atK 2,atK 3,map_inv₀ toF,map_inv₀ toF]
    exact line_scale v (toF (lineX u.1)) (toF (lineY u.1)) (toF (lineZ u.1)) (r^j.val) k

theorem joint_base (l : Layout) (hl : layout d = some l) (x : Bytes)
    (len : x.length = (cfgOf d).q*l.opening)
    {qs : List ℕ} {hints : Bytes} {geo : Geometry} (ok : checkedGeometry d qs hints = some geo)
    (w : StarkGen.IOP.Coins c D₀ excluded) (g : List G)
    (coin : w .affineBatch = (fun j : Fin ((cfgOf d).cols-1) => g.getD (j.val+1) 0))
    (order : qs = List.ofFn (fun j => idx (d := depthOf d reg)
      (StarkGen.IOP.index c D₀ excluded w j)))
    (T : StarkGen.IOP.Messages c I M F G) (leaves : GenLeaves I Bytes)
    (reads : ∀ j : Fin (cfgOf d).q,
      let u := StarkGen.IOP.index c D₀ excluded w j
      let q := slice x (j.val*l.opening) l.opening
      leaves.first u = leafInput l 0 q ∧ leaves.second u = leafInput l 1 q)
    (r : F) (k : Fin 4) :
    jointBaseG d l x g (projected (powersF r (cfgOf d).q) geo).circle k =
      ∑ j : Fin (cfgOf d).q, StarkGen.IOP.U c D₀ excluded
        (genFill (leafLayout d reg) T leaves) w k (StarkGen.IOP.index c D₀ excluded w j) *
        toG (r^j.val) := by
  rw [joint_channels d reg l hl]
  refine sum_congr rfl fun j _ => ?_
  let u := StarkGen.IOP.index c D₀ excluded w j
  have hq : qs.getD j.val 0 = idx (d := depthOf d reg) u := by
    rw [order]; simp [List.getD,j.isLt,u]
  rw [circle_projection d reg ok j u hq]
  have e : (fun j : Fin ((cfgOf d).cols-1) => g.getD (j.val+1) 0) =
      StarkGen.IOP.γ c D₀ excluded w := coin.symm
  rw [e]
  have bound := Nat.mul_le_mul_right l.opening j.isLt
  rw [Nat.succ_mul] at bound
  have size : (slice x (j.val*l.opening) l.opening).length = l.opening := by
    rw [slice,List.length_take,List.length_drop,len,min_eq_left (by omega)]
  exact circle_value d reg l hl _ size u T leaves (reads j).1 (reads j).2 w k _

#print axioms line_value
#print axioms joint_base
end StarkGen.FiatShamir.Discharge.Rust
