import StarkGen.FiatShamir.Discharge.TableOpen
import StarkGen.FiatShamir.Discharge.TableWide
import StarkGen.FiatShamir.Discharge.WeightSum

/-! The disabled mask still occupies one slot. Its zero value preserves
the exponents of the out-of-domain claims. -/
open V2.Sound V2.Sound.RO Finset Polynomial
open V2.Sound.Record (excluded)
open V2.Sound.RO.Exchange.Strict.Sequential (quad)
open V2.Sound.IOP.Sequential (running)
open StarkGen.Bytecode StarkGen.Domain
open scoped Classical V2.Sound.Concrete
noncomputable section
namespace StarkGen.FiatShamir.Discharge.Rust

private theorem matrix_sum {k : ℕ} (a b : G) (m : Fin k → Fin 4 → Fin 4 → F)
    (g : Fin k → F) :
    (∑ j, matrixFold a b (m j) / 16 * toG (g j)) =
    matrixFold a b (fun u v => ∑ j, g j * m j u v) / 16 := by
  simp only [matrixFold,map_sum,map_mul,mul_sum,sum_div,sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun v _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

variable (d : Description) (reg : Registered d)
local notation "c" => cfgOf d
local notation "I" => Last (depthOf d reg)
local notation "D₀" => geometry (cfgOf d) (depthOf d reg)
local instance : Nonempty (StarkGen.Sample c I) := sample_exists d reg

def withoutMask (d : Description) : ZkWeights (cfgOf d) F G := ⟨fun _ _ => 0,fun _ => 0⟩

private theorem slots (zk : d.protocol.zk = true)
    (w : StarkGen.IOP.Coins c D₀ excluded)
    (pub : ℕ → F) (bit : ℕ → Bool) (ξ : F) :
    let A := coefficientAir (logicalRows reg) (airOf d pub bit ξ D₀ (withoutMask d))
    let x : Fin (cfgOf d).n → F := w .masked
    let κ : F := w .kappa
    let t : Fin (cfgOf d).k → Outside excluded := w .ood
    StarkGen.IOP.weights c D₀ A excluded w = fun i =>
      (∑ j : Fin d.shape.nOpen, toG (openW (d.openingAt j.val) x (logicalRows reg i)) *
        toG (κ^(1+j.val))) +
      ∑ j : Fin (cfgOf d).k, outsideWeight (cfgOf d).f (t j) i *
        toG (κ^(1+(d.shape.nOpen+1)+j.val)) := by
  intro A x κ t
  have hn : (cfgOf d).openings = d.shape.nOpen+1 := by
    change d.shape.nOpen + (if d.protocol.zk then 1 else 0) = _
    rw [ite_eq_left zk]
  have hd : (cfgOf d).dO/2 = lineDegree (cfgOf d).f * 2 + 2 := by
    change 2^(cfgOf d).n/2 = (2^(2+((cfgOf d).n-4))-1)*2+2
    rw [rows_pow (dim reg.1),pow_add]
    have : 0 < 2^((cfgOf d).n-4) := by positivity
    omega
  funext i
  let W := fun j : Fin (cfgOf d).claims =>
    A.weight x (StarkGen.IOP.points c D₀ excluded w) j i
  change (StarkGen.IOP.combined c W (A.inactive i)).eval (toG κ) = _
  rw [StarkGen.IOP.combined,ofFn_eq_sum_monomial,eval_finsetSum,Fin.sum_univ_succ]
  have inactive : A.inactive i = 0 := by simp [A,coefficientAir,airOf,withoutMask]
  simp only [eval_monomial,Fin.cons_zero,Fin.cons_succ,inactive,zero_mul,zero_add,Fin.val_succ]
  unfold StarkGen.Config.claims
  rw [Fin.sum_univ_add (a := (cfgOf d).openings) (b := (cfgOf d).k)]
  congr 1
  · have cut (m : ℕ) (hm : m = d.shape.nOpen+1) (f : Fin m → G)
        (ha : ∀ j, j.val < d.shape.nOpen →
          f j = toG (openW (d.openingAt j.val) x (logicalRows reg i)) * toG (κ^(1+j.val)))
        (hb : ∀ j, j.val = d.shape.nOpen → f j = 0) :
        (∑ j, f j) = ∑ j : Fin d.shape.nOpen,
          toG (openW (d.openingAt j.val) x (logicalRows reg i)) * toG (κ^(1+j.val)) := by
      subst m
      rw [Fin.sum_univ_castSucc,hb _ rfl,add_zero]
      exact sum_congr rfl fun j _ => ha j.castSucc j.isLt
    refine cut _ hn _ ?_ ?_
    · intro j hj
      simp only [W,A,coefficientAir,airOf,Fin.val_castAdd,j.isLt,hj,ite_true,
        Nat.add_comm 1 j.val,map_pow]
      rfl
    · intro j hj
      have h : ¬ j.val < d.shape.nOpen := by omega
      simp [W,A,coefficientAir,airOf,withoutMask,j.isLt,h]
  · refine sum_congr rfl fun j _ => ?_
    have h₁ : ¬ (cfgOf d).openings+j.val < (cfgOf d).openings := by omega
    have h₂ : ¬ (cfgOf d).openings+j.val < d.shape.nOpen := by omega
    have e : (cfgOf d).openings+j.val+1 = 1+(d.shape.nOpen+1)+j.val := by omega
    simp only [W,A,coefficientAir,airOf,Fin.val_natAdd,h₁,h₂,ite_false,dite_false,
      Nat.add_sub_cancel_left,hd,e,outsideWeight,map_pow]
    rfl

open StarkGen.IOP in
theorem base_table (zk : d.protocol.zk = true)
    (w : Coins c D₀ excluded) (pub : ℕ → F) (bit : ℕ → Bool) (ξ : F) :
    let A := coefficientAir (logicalRows reg) (airOf d pub bit ξ D₀ (withoutMask d))
    let z := List.ofFn (parameter ∘ (w .ood : Fin (cfgOf d).k → Outside excluded))
    let r := List.ofFn (w .finalRounds : Fin (cfgOf d).f → F)
    atTableG (pointWeights d z) d (List.ofFn (w .masked : Fin (cfgOf d).n → F))
      (w .fold₀,w .fold₁) (w .kappa) r (equalityTables r).1 (equalityTables r).2 =
      A.finalEval (folded c D₀ A excluded w) (lastPoint c D₀ excluded w) := by
  intro A z r
  let x : Fin (cfgOf d).n → F := w .masked
  let a : G := w .fold₀
  let b : G := w .fold₁
  let κ : F := w .kappa
  let t : Fin (cfgOf d).k → Outside excluded := w .ood
  let R : Fin (cfgOf d).f → F := w .finalRounds
  let ds := (equalityTables r).2
  let m := fun j : Fin (cfgOf d).k => wideTerm (wideDigits (d.shape.n/2) (parameter (t j))) ds
  let g := fun j : Fin (cfgOf d).k => κ^(1+(d.shape.nOpen+1)+j.val)
  have len : d.shape.n/2 = 2+(cfgOf d).f/2 := by
    have h : 4 ≤ d.shape.n := dim reg.1
    change _ = 2+(d.shape.n-4)/2
    omega
  have even : (cfgOf d).f%2 = 0 := by
    have hv := reg.1
    simp only [validOk,shapeOk,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at hv
    change (d.shape.n-4)%2 = 0
    omega
  have mat (u v : Fin 4) :
      (∑ j ∈ range d.protocol.oodPoints, κ^(1+(d.shape.nOpen+1)+j) *
        wideTerm ((pointWeights d z).wide.getD j []) ds u v) = ∑ j, g j * m j u v := by
    rw [← Fin.sum_univ_eq_sum_range]
    refine sum_congr rfl fun j _ => ?_
    have eq : (pointWeights d z).wide.getD j.val [] =
        wideDigits (d.shape.n/2) (parameter (t j)) := by
      change (List.map (wideDigits (d.shape.n/2)) (List.ofFn (parameter ∘ t))).getD j.val [] = _
      simp [List.getD,show j.val < (cfgOf d).k from j.isLt]
      rfl
    rw [eq]
  change (matrixFold a b (fun u v => ∑ j ∈ range d.protocol.oodPoints,
    κ^(1+(d.shape.nOpen+1)+j) * wideTerm ((pointWeights d z).wide.getD j []) ds u v) +
    ∑ j ∈ range d.shape.nOpen,
    openingTerm d (List.ofFn x) (a,b) r κ j) / 16 =
    tableEval a b (toG ∘ R) (weights c D₀ A excluded w)
  let O := fun j : Fin d.shape.nOpen => fun i : Full (cfgOf d).f =>
    toG (openW (d.openingAt j.val) x (logicalRows reg i))
  let K := fun j : Fin d.shape.nOpen => toG (κ^(1+j.val))
  let U := fun j => outsideWeight (cfgOf d).f (t j)
  rw [slots d reg zk w pub bit ξ]
  change _ = tableEval a b (toG ∘ R) (fun i => (∑ j, O j i * K j) + ∑ j, U j i * (toG ∘ g) j)
  rw [table_add,table_sum a b _ O K,table_sum a b _ U (toG ∘ g)]
  rw [add_div,add_comm]
  conv_lhs => lhs; rw [← Fin.sum_univ_eq_sum_range,sum_div]
  congr 1
  · exact sum_congr rfl fun j _ => (opening_eval reg x a b R κ j.val).symm
  · refine Eq.trans (congrArg (fun M => matrixFold a b M / 16)
      (funext fun u => funext fun v => mat u v)) ?_
    rw [← matrix_sum]
    exact sum_congr rfl fun j _ => congrArg (· * toG (g j)) (wide_eval a b R _ len even (t j)).symm

open StarkGen.IOP in
theorem table_weight (zk : d.protocol.zk = true) (off : d.masked = false)
    (w : Coins c D₀ excluded) (pub : ℕ → F) (bit : ℕ → Bool) (ξ : F) :
    let A := coefficientAir (logicalRows reg) (airOf d pub bit ξ D₀ (verifierZk d))
    let z := List.ofFn (parameter ∘ (w .ood : Fin (cfgOf d).k → Outside excluded))
    let r := List.ofFn (w .finalRounds : Fin (cfgOf d).f → F)
    atTableG (pointWeights d z) d (List.ofFn (w .masked : Fin (cfgOf d).n → F))
      (w .fold₀,w .fold₁) (w .kappa) r (equalityTables r).1 (equalityTables r).2 =
      A.finalEval (folded c D₀ A excluded w) (lastPoint c D₀ excluded w) := by
  have he : verifierZk d (E := F) (K := G) = withoutMask d := by
    rw [verifierZk,ite_eq_right (by simp [off])]
    rfl
  rw [he]
  exact base_table d reg zk w pub bit ξ

open StarkGen.IOP in
theorem ordinary_certificate (a : Test → ℕ → Bytes) (w : Coins c D₀ excluded)
    (cert : Bytes) (rows : ∀ i : Fin (cfgOf d).f, a .finalRounds i.val = slice cert (80*i.val) 80)
    (hash : Hash) (s last : Digest) (initial current : G) (rs : List F)
    (input : initial = certStart d reg a w)
    (loop : finalRoundsG hash s cert initial (cfgOf d).f = some (current,last,rs))
    (draws : rs = List.ofFn (w .finalRounds : Fin (cfgOf d).f → F))
    (qs : List ℕ) (geo : Rust.Geometry) (hints : Bytes) (ok : checkedGeometry d qs hints = some geo)
    (order : qs = List.ofFn (fun j => idx (d := depthOf d reg) (index c D₀ excluded w j)))
    (pub : ℕ → F) (bit : ℕ → Bool) (ξ : F) (zk : d.protocol.zk = true) (off : d.masked = false) :
    let A := coefficientAir (logicalRows reg) (airOf d pub bit ξ D₀ (verifierZk d))
    let p := lastPoint c D₀ excluded w
    let q := queryWeightMlePairs geo rs (equalityTables rs).2 (powersF (w .residual) (cfgOf d).q)
    let z := List.ofFn (parameter ∘ (w .ood : Fin (cfgOf d).k → Outside excluded))
    let weight := atTableG (pointWeights d z) d (List.ofFn (w .masked : Fin (cfgOf d).n → F))
      (w .fold₀,w .fold₁) (w .kappa) rs (equalityTables rs).1 (equalityTables rs).2
    running (fun j => quad (a .finalRounds j.val)) p (certStart d reg a w) (cfgOf d).f =
      A.finalEval (packet d reg a w).final p * A.finalEval (lastWeight c D₀ A excluded w) p ↔
    finalMessageAtG (a .queries 0) (equalityTables rs).1 *
      (weight + toG (q * (show F from w .finalBatch))) = current := by
  subst rs
  dsimp only
  rw [table_weight d reg zk off w pub bit ξ]
  exact certificate_check d reg a w cert rows hash s last initial current _ input loop rfl
    qs geo hints ok order pub bit ξ (verifierZk d)

#print axioms base_table
#print axioms table_weight
#print axioms ordinary_certificate
end StarkGen.FiatShamir.Discharge.Rust
