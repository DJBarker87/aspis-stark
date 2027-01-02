import StarkGen.FiatShamir.Discharge.QueryWeight
import StarkGen.FiatShamir.Discharge.OpeningChecks

/-! Reduction of the certificate chain to a single comparison with
the evaluated dual fold and the pair loop. -/
open Polynomial V2.Sound V2.Sound.RO
open V2.Sound.IOP.Cube (lower sectionAt)
open V2.Sound.Record (excluded)
open V2.Sound.RO.Exchange.Strict.Sequential (quad)
open V2.Sound.IOP.Sequential (running)
open StarkGen.Bytecode StarkGen.Domain
open scoped Classical V2.Sound.Concrete
noncomputable section
namespace StarkGen.FiatShamir.Discharge.Rust
local notation "ev" => V2.Sound.IOP.Cube.evaluate

theorem cube_batch {K : Type} [Field K] {n : ℕ} (x y : Fin (2^n) → K)
    (b : K) (r : Fin n → K) :
    ev n (x + b • y) r = ev n x r + ev n y r * b := by
  induction n with
  | zero =>
    change x 0 + b * y 0 = x 0 + y 0 * b
    rw [mul_comm b]
  | succ n ih =>
    have e : lower (x + b • y) (r 0) = lower x (r 0) + b • lower y (r 0) := by
      change lower (fun j => x j + b * y j) (r 0) = _
      funext i
      simp only [V2.Sound.IOP.Cube.lower,sectionAt,eval_add,eval_C,eval_mul,eval_X,
        Pi.add_apply,Pi.smul_apply,smul_eq_mul]
      ring
    rw [V2.Sound.IOP.Cube.evaluate,e,ih]
    rfl

variable (d : Description) (reg : Registered d)
local notation "c" => cfgOf d
local notation "I" => Last (depthOf d reg)
local notation "D₀" => geometry (cfgOf d) (depthOf d reg)
local instance : Nonempty (StarkGen.Sample c I) := sample_exists d reg

open StarkGen.IOP in
theorem combined_weight (w : Coins c D₀ excluded) (qs : List ℕ) (geo : Rust.Geometry)
    (hints : Bytes) (ok : checkedGeometry d qs hints = some geo)
    (order : qs = List.ofFn (fun j => idx (d := depthOf d reg) (index c D₀ excluded w j)))
    (r : List F) (draws : r = List.ofFn (w .finalRounds : Fin (cfgOf d).f → F))
    (pub : ℕ → F) (bit : ℕ → Bool) (ξ : F) (zk : ZkWeights c F G) :
    let A := coefficientAir (logicalRows reg) (airOf d pub bit ξ D₀ zk)
    let p := lastPoint c D₀ excluded w
    let q := queryWeightMlePairs geo r (equalityTables r).2 (powersF (w .residual) (cfgOf d).q)
    A.finalEval (lastWeight c D₀ A excluded w) p =
      A.finalEval (folded c D₀ A excluded w) p + toG (q * (show F from w .finalBatch)) := by
  intro A p q
  have e : toG q = A.finalEval (query c D₀ A excluded w) p :=
    query_weight d reg w qs geo hints ok order r draws pub bit ξ zk
  rw [map_mul,e]
  exact cube_batch (folded c D₀ A excluded w) (query c D₀ A excluded w)
    (toG (w .finalBatch)) p

open StarkGen.IOP in
theorem certificate_check (a : Test → ℕ → Bytes) (w : Coins c D₀ excluded)
    (cert : Bytes) (rows : ∀ i : Fin (cfgOf d).f, a .finalRounds i.val = slice cert (80*i.val) 80)
    (hash : Hash) (s last : Digest) (initial current : G) (rs : List F)
    (input : initial = certStart d reg a w)
    (loop : finalRoundsG hash s cert initial (cfgOf d).f = some (current,last,rs))
    (draws : rs = List.ofFn (w .finalRounds : Fin (cfgOf d).f → F))
    (qs : List ℕ) (geo : Rust.Geometry) (hints : Bytes) (ok : checkedGeometry d qs hints = some geo)
    (order : qs = List.ofFn (fun j => idx (d := depthOf d reg) (index c D₀ excluded w j)))
    (pub : ℕ → F) (bit : ℕ → Bool) (ξ : F) (zk : ZkWeights c F G) :
    let A := coefficientAir (logicalRows reg) (airOf d pub bit ξ D₀ zk)
    let p := lastPoint c D₀ excluded w
    let q := queryWeightMlePairs geo rs (equalityTables rs).2 (powersF (w .residual) (cfgOf d).q)
    running (fun j => quad (a .finalRounds j.val)) p (certStart d reg a w) (cfgOf d).f =
      A.finalEval (packet d reg a w).final p * A.finalEval (lastWeight c D₀ A excluded w) p ↔
    finalMessageAtG (a .queries 0) (equalityTables rs).1 *
      (A.finalEval (folded c D₀ A excluded w) p + toG (q * (show F from w .finalBatch))) = current := by
  intro A p q
  obtain ⟨run,msg⟩ := certificate_endpoint d reg a w cert rows hash s last initial current rs
    input loop draws
  change _ = A.finalEval (packet d reg a w).final p at msg
  rw [run,msg,combined_weight d reg w qs geo hints ok order rs draws pub bit ξ zk]
  exact eq_comm

#print axioms cube_batch
#print axioms combined_weight
#print axioms certificate_check
end StarkGen.FiatShamir.Discharge.Rust
