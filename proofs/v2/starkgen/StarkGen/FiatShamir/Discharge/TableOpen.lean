import StarkGen.FiatShamir.Discharge.TableOrder

/-! Ordinary openings. The first two digits contract against dual powers.
Each remaining bit contracts against its final-round challenge. -/
open V2.Sound V2.Sound.RO Finset
open StarkGen.Bytecode StarkGen.Domain
open scoped Classical V2.Sound.Concrete
noncomputable section
namespace StarkGen.FiatShamir.Discharge.Rust

def pickDigit (x y : F) (u : Fin 4) :=
  pick (u.val.testBit 0) x * pick (u.val.testBit 1) y

private theorem peel (q : ℕ → F) (n t : ℕ) (u : Fin 4) :
    pickProduct q (n+2) (t*4+u.val) =
      pickProduct (fun j => q (j+2)) n t * pickDigit (q 0) (q 1) u := by
  rw [pick_step,pick_step]
  simp only [pickDigit,Nat.testBit_succ,Nat.testBit_zero,
    show (t*4+u.val)%2 = u.val%2 by omega,
    show (t*4+u.val)/2%2 = u.val/2%2 by omega,
    show (t*4+u.val)/2/2 = t by omega]
  ring

private theorem scale_digit (q : List F) (k : ℕ) (a : G) :
    digitSum a (toG ∘ pickDigit (q.getD (q.length-1-2*k) 0)
      (q.getD (q.length-2-2*k) 0)) = scaleG q k a := by
  rw [digitSum,Fin.sum_univ_four]
  let x := q.getD (q.length-1-2*k) 0
  let y := q.getD (q.length-2-2*k) 0
  change a^0*toG ((1-x)*(1-y)) + a^3*toG (x*(1-y)) +
    a^2*toG ((1-x)*y) + a^1*toG (x*y) = _
  simp only [x,y,scaleG,map_mul,map_sub,map_one]
  ring

private theorem opening_list {n : ℕ} (x : Fin n → F) (o : Opening) :
    openingPoint o (List.ofFn x) = List.ofFn (openPt n o x) := by
  unfold openingPoint
  rw [List.length_ofFn]
  have e : (fun i : Fin n => (List.ofFn x).getD i.val 0) = x := by
    funext i
    simp [List.getD]
  rw [e]

variable {d : Description}
local notation "c" => cfgOf d

theorem opening_row (reg : Registered d) (x : Fin (cfgOf d).n → F) (o : Opening)
    (i : StarkGen.IOP.Row c) :
    let q := coord d (List.ofFn (openPt (cfgOf d).n o x))
    openW o x (logicalRows reg i) =
      pickProduct (fun j => q (j+4)) (cfgOf d).f i.1.1.val *
      pickDigit (q 2) (q 3) i.1.2 * pickDigit (q 0) (q 1) i.2 := by
  intro q
  rw [openW,logical_picks reg]
  have hn : (cfgOf d).n = (cfgOf d).f + 2 + 2 := by
    have := dim reg.1
    change (cfgOf d).n = (cfgOf d).n - 4 + 2 + 2
    omega
  change pickProduct q (cfgOf d).n ((i.1.1.val*4+i.1.2.val)*4+i.2.val) = _
  conv_lhs => arg 2; rw [hn]
  rw [peel,peel]

private theorem pick_scale (q : List F) (h : q.length = d.shape.n) (k : ℕ) (a : G) :
    digitSum a (toG ∘ pickDigit (coord d q (2*k)) (coord d q (2*k+1))) =
      scaleG q (d.shape.tau.getD k 0) a := by
  rw [← scale_digit]
  simp only [coord,h,show 2*k/2 = k by omega,show (2*k+1)/2 = k by omega,
    show 2*k%2 = 0 by omega,show (2*k+1)%2 = 1 by omega,Nat.sub_zero,
    show d.shape.n-1-2*d.shape.tau.getD k 0-1 = d.shape.n-2-2*d.shape.tau.getD k 0 by omega]

theorem opening_eval (reg : Registered d) (x : Fin (cfgOf d).n → F)
    (a b : G) (r : Fin (cfgOf d).f → F) (κ : F) (j : ℕ) :
    tableEval a b (toG ∘ r)
      (fun i => toG (openW (d.openingAt j) x (logicalRows reg i))) * toG (κ^(1+j)) =
      openingTerm d (List.ofFn x) (a,b) (List.ofFn r) κ j / 16 := by
  let q := List.ofFn (openPt (cfgOf d).n (d.openingAt j) x)
  let z := coord d q
  let t := fun i : EndRow (cfgOf d).f =>
    toG (pickProduct (fun l => z (l+4)) (cfgOf d).f i.val)
  let u := toG ∘ pickDigit (z 0) (z 1)
  let v := toG ∘ pickDigit (z 2) (z 3)
  have hq : q.length = d.shape.n := List.length_ofFn
  have split : (fun i : Full (cfgOf d).f => toG (openW (d.openingAt j) x (logicalRows reg i))) =
      fun i => t i.1.1 * v i.1.2 * u i.2 := by
    funext i
    refine (congrArg toG (opening_row reg x (d.openingAt j) i)).trans ?_
    rw [map_mul,map_mul]
    rfl
  let R := fun l => (List.ofFn r).getD l 0
  have eval : V2.Sound.IOP.Cube.evaluate (cfgOf d).f t (toG ∘ r) =
      toG (∏ l ∈ range (cfgOf d).f, (1-R l+z (l+4)*(2*R l-1))) := by
    have hr : toG ∘ r = fun i => toG (R i.val) := by funext i; simp [R,List.getD]
    have ht : t = fun i => pickProduct (fun l => toG (z (l+4))) (cfgOf d).f i.val * 1 := by
      funext i
      simp only [t,pickProduct,map_prod,pick,apply_ite toG,map_sub,map_one,mul_one]
    rw [hr,ht,cube_pick (fun l => toG (z (l+4))) (fun l => toG (R l)),mul_one]
    simp only [map_prod,map_sub,map_add,map_mul,map_one,map_ofNat]
  have hz (l : ℕ) : z (l+4) =
      q.getD (d.shape.n-1-2*d.shape.tau.getD (2+l/2) 0-l%2) 0 := by
    unfold z coord
    rw [show (l+4)/2 = 2+l/2 by omega,show (l+4)%2 = l%2 by omega]
  have hu : digitSum a u = scaleG q (d.shape.tau.getD 0 0) a := pick_scale q hq 0 a
  have hv : digitSum b v = scaleG q (d.shape.tau.getD 1 0) b := pick_scale q hq 1 b
  rw [split,table_product,hu,hv,eval,openingTerm,opening_list,List.length_ofFn]
  simp only [hz,R,q,map_mul]
  ring

#print axioms opening_row
#print axioms opening_eval
end StarkGen.FiatShamir.Discharge.Rust
