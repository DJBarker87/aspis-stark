import StarkGen.FiatShamir.Discharge.MaskChange

open V2.Sound V2.Sound.RO
open StarkGen.Bytecode
open scoped Classical V2.Sound.Concrete
noncomputable section
namespace StarkGen.FiatShamir.Discharge.Rust
open V2.Sound.Record (excluded)
open StarkGen.Domain Finset
open V2.Sound.IOP (dual)

open StarkGen.IOP
open V2.Sound.RO.Exchange.Strict.Sequential (quad)
open V2.Sound.IOP.Sequential (running)

def ModeValid (d : Description) : Option Declared.Layout → Prop
  | none => True
  | some a => Declared.Accepted d a

variable (d : Description) (reg : Registered d)
local notation "c" => cfgOf d
local notation "I" => Last (depthOf d reg)
local notation "D₀" => geometry (cfgOf d) (depthOf d reg)
local notation "X₀" => GenRaw (genSchedule d reg fieldEnum)
local instance : Nonempty (StarkGen.Sample c I) := sample_exists d reg

theorem mode_table (suffix : Option Declared.Layout) (valid : ModeValid d suffix)
    (zk : d.protocol.zk = true)
    (w : Coins c D₀ excluded) (pub : ℕ → F) (bit : ℕ → Bool) (ξ : F) :
    let A := coefficientAir (logicalRows reg) (airOf d pub bit ξ D₀ (weightsFor d reg suffix))
    let z := List.ofFn (parameter ∘ (w .ood : Fin (cfgOf d).k → Outside excluded))
    let r := List.ofFn (w .finalRounds : Fin (cfgOf d).f → F)
    tableFor d suffix (pointWeights d z) d (List.ofFn (w .masked : Fin (cfgOf d).n → F))
      (w .fold₀,w .fold₁) (w .kappa) r (equalityTables r).1 (equalityTables r).2 =
      A.finalEval (folded c D₀ A excluded w) (lastPoint c D₀ excluded w) := by
  by_cases active : ActiveMask d suffix
  · have on : (d.masked || suffix.isSome) = true := by
      cases suffix with
      | none => exact (by simpa [ActiveMask] using active)
      | some a => simp
    intro A z r
    let B := coefficientAir (logicalRows reg) (airOf d pub bit ξ D₀ (withoutMask d))
    let x : Fin (cfgOf d).n → F := w .masked
    let a : G := w .fold₀
    let b : G := w .fold₁
    let R : Fin (cfgOf d).f → F := w .finalRounds
    let κ : F := w .kappa
    let eq := (equalityTables r).1
    rw [tableFor,ite_eq_left on]
    change atTableG (pointWeights d z) d (List.ofFn x) (a,b) κ r eq (equalityTables r).2 +
      matrixFold a b (maskMatrix d suffix (List.ofFn x) eq κ) / 16 =
      tableEval a b (toG ∘ R) (weights c D₀ A excluded w)
    have base : atTableG (pointWeights d z) d (List.ofFn x) (a,b) κ r eq (equalityTables r).2 =
        tableEval a b (toG ∘ R) (weights c D₀ B excluded w) := base_table d reg zk w pub bit ξ
    rw [base,mask_change d reg suffix active zk w pub bit ξ]
    erw [table_add a b (toG ∘ R) (weights c D₀ B excluded w)
      (fun i => toG (maskRow d suffix x κ (@rowIdx (cfgOf d) i))),add_right_inj]
    have dot := matrix_dot a b (maskRow d suffix x κ) R
    have mat := funext fun u => funext fun v => mask_matrix d suffix reg active x κ R u v
    dsimp only at dot
    rw [mat] at dot
    exact dot.symm
  · cases suffix with
    | none =>
      have off : d.masked = false := Bool.eq_false_iff.mpr active
      rw [tableFor,off]
      exact table_weight d reg zk off w pub bit ξ
    | some a => exact (active valid).elim

theorem mode_certificate (suffix : Option Declared.Layout) (valid : ModeValid d suffix) (a : Test → ℕ → Bytes) (w : Coins c D₀ excluded)
    (cert : Bytes) (rows : ∀ i : Fin (cfgOf d).f, a .finalRounds i.val = slice cert (80*i.val) 80)
    (hash : Hash) (s last : Digest) (initial current : G) (rs : List F)
    (input : initial = certStart d reg a w)
    (loop : finalRoundsG hash s cert initial (cfgOf d).f = some (current,last,rs))
    (draws : rs = List.ofFn (w .finalRounds : Fin (cfgOf d).f → F))
    (qs : List ℕ) (geo : Rust.Geometry) (hints : Bytes) (ok : checkedGeometry d qs hints = some geo)
    (order : qs = List.ofFn (fun j => idx (d := depthOf d reg) (index c D₀ excluded w j)))
    (pub : ℕ → F) (bit : ℕ → Bool) (ξ : F) (zk : d.protocol.zk = true) :
    let A := coefficientAir (logicalRows reg) (airOf d pub bit ξ D₀ (weightsFor d reg suffix))
    let p := lastPoint c D₀ excluded w
    let q := queryWeightMlePairs geo rs (equalityTables rs).2 (powersF (w .residual) (cfgOf d).q)
    let z := List.ofFn (parameter ∘ (w .ood : Fin (cfgOf d).k → Outside excluded))
    let weight := tableFor d suffix (pointWeights d z) d (List.ofFn (w .masked : Fin (cfgOf d).n → F))
      (w .fold₀,w .fold₁) (w .kappa) rs (equalityTables rs).1 (equalityTables rs).2
    running (fun j => quad (a .finalRounds j.val)) p (certStart d reg a w) (cfgOf d).f =
      A.finalEval (packet d reg a w).final p * A.finalEval (lastWeight c D₀ A excluded w) p ↔
    finalMessageAtG (a .queries 0) (equalityTables rs).1 *
      (weight + toG (q * (show F from w .finalBatch))) = current := by
  subst rs
  dsimp only
  rw [mode_table d reg suffix valid zk w pub bit ξ]
  exact certificate_check d reg a w cert rows hash s last initial current _ input loop rfl
    qs geo hints ok order pub bit ξ (weightsFor d reg suffix)

#print axioms mode_table
#print axioms mode_certificate
end StarkGen.FiatShamir.Discharge.Rust
