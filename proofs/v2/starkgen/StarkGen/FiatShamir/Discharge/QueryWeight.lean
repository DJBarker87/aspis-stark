import StarkGen.FiatShamir.Discharge.CubeProducts
import StarkGen.FiatShamir.Discharge.FoldSums

/-! The query part of the final weight. Each factor in the pair
loop combines two adjacent Chebyshev factors of the tail basis. -/
open V2.Sound V2.Sound.RO Finset
open V2.Sound.Record (excluded)
open V2.Sound.Geom (Dpoly Dpoly_eval_succ)
open StarkGen.Bytecode StarkGen.Domain
open scoped Classical V2.Sound.Concrete
noncomputable section
namespace StarkGen.FiatShamir.Discharge.Rust
local notation "ev" => V2.Sound.IOP.Cube.evaluate

private theorem in_pairs (v : ℕ → F) (n : ℕ) :
    (∏ j ∈ range n, v (2*j)*v (2*j+1)) = ∏ j ∈ range (2*n), v j := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [prod_range_succ,ih,Nat.mul_succ,prod_range_succ,prod_range_succ,mul_assoc]

def queryProduct (v : M) (r : List F) (ds : List Digit) : F :=
  ∏ j ∈ range ds.length,
    let node := (doubleX^[2*j+1]) v
    let a := toF (node-1)
    let b := toF (doubleX node-1)
    1 + r.getD (2*j) 0*a + r.getD (2*j+1) 0*b + ds.getD j 0 3*a*b

theorem paired_product (v : M) (r : List F) (even : r.length % 2 = 0) :
    queryProduct v r (equalityTables r).2 =
      ∏ j ∈ range r.length, (1+r.getD j 0*toF ((doubleX^[j+1]) v-1)) := by
  let f := fun j => 1+r.getD j 0*toF ((doubleX^[j+1]) v-1)
  have len : (equalityTables r).2.length = r.length/2 := by simp [equalityTables]
  have e := in_pairs f (r.length/2)
  rw [show 2*(r.length/2) = r.length by omega] at e
  refine Eq.trans ?_ e
  unfold queryProduct
  rw [len]
  refine prod_congr rfl fun j hj => ?_
  have lt := mem_range.mp hj
  have digit : (equalityTables r).2.getD j 0 3 = r.getD (2*j) 0 * r.getD (2*j+1) 0 := by
    simp [equalityTables,List.getD,lt]
  dsimp only [f]
  rw [digit,Function.iterate_succ_apply' doubleX (2*j+1)]
  exact pair_product _ _ _ _

private theorem line_poly (v : M) (j : ℕ) :
    (Dpoly G j).eval (Geom.toG (doubleX v)) = Geom.toG ((doubleX^[j+1]) v) := by
  induction j with
  | zero => simp [Dpoly]
  | succ j ih =>
    rw [Dpoly_eval_succ,ih,Function.iterate_succ_apply' doubleX (j+1)]
    simp only [doubleX,map_sub,map_pow,map_one,map_mul,map_ofNat]

theorem query_basis {depth : Depth} (u : Last depth) (r : List F) (n : ℕ)
    (len : r.length = n) (even : n%2 = 0) :
    toG (queryProduct (lineZ u) r (equalityTables r).2) =
      ev n (basisWeight (tailPoly n G) (Geom.toG (zNode u))) (fun j => toG (r.getD j.val 0)) := by
  rw [paired_product _ _ (by omega),len,map_prod,
    cube_basis _ (fun j => toG (r.getD j 0))]
  refine prod_congr rfl fun j _ => ?_
  rw [show zNode u = doubleX (lineZ u) from rfl,line_poly,map_add,map_one,map_mul,map_sub,map_one,map_sub,map_one]
  rfl

variable (d : Description) (reg : Registered d)
local notation "c" => cfgOf d
local notation "I" => Last (depthOf d reg)
local notation "D₀" => geometry (cfgOf d) (depthOf d reg)
local instance : Nonempty (StarkGen.Sample c I) := sample_exists d reg

open StarkGen.IOP in
theorem query_weight (w : Coins c D₀ excluded) (qs : List ℕ) (geo : Rust.Geometry)
    (hints : Bytes) (ok : checkedGeometry d qs hints = some geo)
    (order : qs = List.ofFn (fun j => idx (d := depthOf d reg) (index c D₀ excluded w j)))
    (r : List F) (draws : r = List.ofFn (w .finalRounds : Fin (cfgOf d).f → F))
    (pub : ℕ → F) (bit : ℕ → Bool) (ξ : F) (zk : ZkWeights c F G) :
    let A := coefficientAir (logicalRows reg) (airOf d pub bit ξ D₀ zk)
    toG (queryWeightMlePairs geo r (equalityTables r).2 (powersF (w .residual) (cfgOf d).q)) =
      A.finalEval (query c D₀ A excluded w) (lastPoint c D₀ excluded w) := by
  intro A
  let p := index c D₀ excluded w
  let f := (cfgOf d).f
  let ρ : F := w .residual
  let h := fun j : Fin (cfgOf d).q => toG (ρ^j.val)
  let W := fun j : Fin (cfgOf d).q => A.queryWeight (p j).1
  let R : Fin f → F := w .finalRounds
  change r = List.ofFn R at draws
  have len : r.length = f := by rw [draws,List.length_ofFn]
  have even : f % 2 = 0 := by
    have hv := reg.1
    simp only [validOk,shapeOk,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at hv
    change (d.shape.n-4)%2 = 0
    omega
  have point : lastPoint c D₀ excluded w = fun j : Fin f => toG (r.getD j.val 0) := by
    funext j
    rw [draws]
    simp [List.getD]
    rfl
  have q : query c D₀ A excluded w = fun i => ∑ j, W j i * h j := by
    funext i
    refine (eval_ordered p (fun u => A.queryWeight u.1 i) (rho c D₀ excluded w)).trans ?_
    exact sum_congr rfl fun j _ => congrArg (W j i * ·) (map_pow toG ρ j.val).symm
  rw [q,point]
  refine Eq.trans ?_ (cube_sum (n := f) W h (fun j => toG (r.getD j.val 0))).symm
  have count : (powersF ρ (cfgOf d).q).length = (cfgOf d).q := by simp [powersF]
  change toG (∑ j ∈ range (powersF ρ (cfgOf d).q).length,
    (powersF ρ (cfgOf d).q).getD j 0 *
      queryProduct (geo.lineZ.getD j 0) r (equalityTables r).2) = _
  rw [count,map_sum,← Fin.sum_univ_eq_sum_range]
  refine sum_congr rfl fun j _ => ?_
  have hq : qs.getD j.val 0 = idx (d := depthOf d reg) (p j) := by
    rw [order]; simp [List.getD,j.isLt,p]
  rw [(geometry_row d reg qs hints geo ok j (p j) hq).2,power_at,map_mul,mul_comm,
    query_basis _ r f len even]
  rfl

#print axioms paired_product
#print axioms query_basis
#print axioms query_weight
end StarkGen.FiatShamir.Discharge.Rust
