import StarkGen.FiatShamir.Discharge.FoldSums

/-! The first cubic tests the ordered residual. The second cubic
is the query claim used in the final sumcheck. -/
open V2.Sound V2.Sound.RO Finset
open V2.Sound.Record (excluded)
open V2.Sound.RO.Exchange.Strict.Sequential (readG)
open StarkGen.Bytecode StarkGen.Domain
open scoped Classical V2.Sound.Concrete
noncomputable section
namespace StarkGen.FiatShamir.Discharge.Rust

variable (d : Description) (reg : Registered d)
local notation "c" => cfgOf d
local notation "I" => Last (depthOf d reg)
local notation "D₀" => geometry (cfgOf d) (depthOf d reg)
local instance : Nonempty (StarkGen.Sample c I) := sample_exists d reg

open StarkGen.IOP in
theorem first_fold (l : Layout) (hl : layout d = some l) (x : Bytes)
    (len : x.length = (cfgOf d).q*l.opening)
    {qs : List ℕ} {hints : Bytes} {geo : Rust.Geometry} (ok : checkedGeometry d qs hints = some geo)
    (w : Coins c D₀ excluded) (g : List G)
    (coin : w .affineBatch = (fun j : Fin ((cfgOf d).cols-1) => g.getD (j.val+1) 0))
    (order : qs = List.ofFn (fun j => idx (d := depthOf d reg) (index c D₀ excluded w j)))
    (a : Test → ℕ → Bytes) (leaves : GenLeaves I Bytes)
    (reads : ∀ j : Fin (cfgOf d).q,
      let u := index c D₀ excluded w j
      let q := slice x (j.val*l.opening) l.opening
      leaves.first u = leafInput l 0 q ∧ leaves.second u = leafInput l 1 q ∧
        leaves.folded u.1 = leafInput l 2 q) :
    let T := genFill (leafLayout d reg) (packet d reg a w) leaves
    let p := powersF (w .residual) (cfgOf d).q
    let proj := projected p geo
    let out := lineSumsAndCubicG l x qs geo p proj.line (w .fold₀,w .fold₁)
      (jointBaseG d l x g proj.circle)
    V2.Sound.IOP.foldIn T.first.val = claim c D₀ excluded T w ∧
    V2.Sound.IOP.foldIn T.second.val = firstOut c D₀ excluded T w ∧
    out.1 - out.2.1 = (residual c D₀ excluded w (left c D₀ excluded T w)).eval (rho c D₀ excluded w) ∧
    out.2.2 = queryClaim c D₀ excluded T w := by
  intro T p proj out
  let q := index c D₀ excluded w
  let r : F := w .residual
  let z := fun j : Fin (cfgOf d).q => toG (r^j.val)
  let U₀ := fun k j => U c D₀ excluded T w k (q j)
  let V₁ := fun k j => Vchan c D₀ T k (q j).1
  have count : qs.length = (cfgOf d).q := by rw [order,List.length_ofFn]
  have atQ (j : Fin (cfgOf d).q) : qs.getD j.val 0 = idx (d := depthOf d reg) (q j) := by
    rw [order]; simp [List.getD,j.isLt,q]
  have first : out.1 = ∑ j, mix U₀ (show G from w .fold₀) j * z j := by
    refine Eq.trans ?_ (cubic_sum _ U₀ z)
    apply congrArg (cubicG (w .fold₀))
    funext k
    exact joint_base d reg l hl x len ok w g coin order (packet d reg a w) leaves
      (fun i => ⟨(reads i).1,(reads i).2.1⟩) r k
  have lines (j : Fin (cfgOf d).q) := line_value d reg l hl x ok j (q j) (atQ j)
    (packet d reg a w) leaves (reads j).2.2 r
  have second : out.2.1 = ∑ j, T.V (q j) * z j := by
    change (∑ i ∈ range qs.length, readG (x.drop (i*l.opening+l.c1Leaf+l.c2Leaf+64))
      (qs.getD i 0 % 4) * toG (p.getD i 0)) = _
    rw [count,← Fin.sum_univ_eq_sum_range]
    exact sum_congr rfl fun j _ => (lines j).1
  have third : out.2.2 = ∑ j, mix V₁ (show G from w .fold₁) j * z j := by
    refine Eq.trans ?_ (cubic_sum _ V₁ z)
    change cubicG (w .fold₁) (fun k => ∑ i ∈ range qs.length, lineTerm l x geo proj.line k i) = _
    rw [count]
    apply congrArg (cubicG (w .fold₁))
    funext k
    rw [← Fin.sum_univ_eq_sum_range]
    exact sum_congr rfl fun j _ => (lines j).2 k
  have expand (v : First (depthOf d reg) → G) :
      (residual c D₀ excluded w v).eval (rho c D₀ excluded w) = ∑ j, v (q j) * z j := by
    refine (eval_ordered q v (rho c D₀ excluded w)).trans ?_
    exact sum_congr rfl fun j _ => congrArg (v (q j) * ·) (map_pow toG r j.val).symm
  have folds := packet_folds d reg a w leaves
  refine ⟨folds.1,folds.2,?_,?_⟩
  · rw [first,second,← sum_sub_distrib,expand]
    refine sum_congr rfl fun j _ => ?_
    rw [← sub_mul]
    rfl
  · exact third.trans (expand (rightValue c D₀ excluded T w)).symm

#print axioms first_fold
end StarkGen.FiatShamir.Discharge.Rust
