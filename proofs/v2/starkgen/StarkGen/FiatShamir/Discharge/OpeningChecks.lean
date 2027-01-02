import StarkGen.FiatShamir.Discharge.FoldLeaves
import StarkGen.FiatShamir.Discharge.LastClaim
import StarkGen.FiatShamir.Discharge.CertificateRows
import StarkGen.FiatShamir.Discharge.FinalMessage

/-! The first equality in checkedRows and the two values absorbed at
row 49 fix the input of the certificate loop. -/
open V2.Sound V2.Sound.RO
open V2.Sound.Record (excluded)
open V2.Sound.RO.Exchange.Strict.Sequential (quad)
open V2.Sound.IOP.Sequential (running)
open StarkGen.Bytecode StarkGen.Domain
open scoped Classical V2.Sound.Concrete
noncomputable section
namespace StarkGen.FiatShamir.Discharge.Rust

variable (d : Description) (reg : Registered d)
local notation "c" => cfgOf d
local notation "I" => Last (depthOf d reg)
local notation "D₀" => geometry (cfgOf d) (depthOf d reg)
local instance : Nonempty (StarkGen.Sample c I) := sample_exists d reg

def wireFolds (l : Layout) (x : Bytes) (qs : List ℕ) (geo : Geometry) (g : List G)
    (w : StarkGen.IOP.Coins c D₀ excluded) :=
  let p := powersF (w .residual) (cfgOf d).q
  let proj := projected p geo
  lineSumsAndCubicG l x qs geo p proj.line (w .fold₀,w .fold₁)
    (jointBaseG d l x g proj.circle)

open StarkGen.IOP in
theorem opening_checks (l : Layout) (hl : layout d = some l) (x : Bytes)
    (len : x.length = (cfgOf d).q*l.opening)
    {qs : List ℕ} {hints : Bytes} {geo : Rust.Geometry} (ok : checkedGeometry d qs hints = some geo)
    (w : Coins c D₀ excluded) (g : List G) (hg : g.length = (cfgOf d).cols)
    (coin : w .affineBatch = (fun j : Fin ((cfgOf d).cols-1) => g.getD (j.val+1) 0))
    (order : qs = List.ofFn (fun j => idx (d := depthOf d reg) (index c D₀ excluded w j)))
    (a : Test → ℕ → Bytes) (leaves : GenLeaves I Bytes)
    (reads : ∀ j : Fin (cfgOf d).q,
      let u := index c D₀ excluded w j
      let q := slice x (j.val*l.opening) l.opening
      leaves.first u = leafInput l 0 q ∧ leaves.second u = leafInput l 1 q ∧
        leaves.folded u.1 = leafInput l 2 q)
    (values : List F) (vals : decodeFSlice (a .ood 0)
      ((d.shape.nOpen+1)*(cfgOf d).cols) = some values) :
    let T := genFill (leafLayout d reg) (packet d reg a w) leaves
    let out := wireFolds d reg l x qs geo g w
    let claim₁ := propagated d reg a w g values
    out.1 = out.2.1 →
    a .finalBatch 0 = encodeG claim₁ ++ encodeG out.2.2 →
    (residual c D₀ excluded w (left c D₀ excluded T w)).eval (rho c D₀ excluded w) = 0 ∧
    certStart d reg a w = lastClaim c D₀ excluded T w ∧
    claim₁ + out.2.2 * toG (w .finalBatch) = certStart d reg a w := by
  intro T out claim₁ check row
  obtain ⟨_,_,diff,query⟩ := first_fold d reg l hl x len ok w g coin order a leaves reads
  refine ⟨diff.symm.trans (sub_eq_zero.mpr check),
    cert_input d reg (challenge_count reg).2 a w g hg coin values vals leaves _ query row,?_⟩
  rw [certStart,row,(encoded_pair _ _).1,(encoded_pair _ _).2,mul_comm]

open StarkGen.IOP in
theorem certificate_endpoint (a : Test → ℕ → Bytes) (w : Coins c D₀ excluded)
    (cert : Bytes) (rows : ∀ i : Fin (cfgOf d).f, a .finalRounds i.val = slice cert (80*i.val) 80)
    (hash : Hash) (s last : Digest) (initial current : G) (rs : List F)
    (input : initial = certStart d reg a w)
    (loop : finalRoundsG hash s cert initial (cfgOf d).f = some (current,last,rs))
    (draws : rs = List.ofFn (w .finalRounds : Fin (cfgOf d).f → F)) :
    let r := lastPoint c D₀ excluded w
    running (fun j => quad (a .finalRounds j.val)) r (certStart d reg a w) (cfgOf d).f = current ∧
    finalMessageAtG (a .queries 0) (equalityTables rs).1 =
      V2.Sound.IOP.Cube.evaluate (cfgOf d).f (packet d reg a w).final r := by
  intro r
  obtain ⟨_,x,_,_,eq,_,h⟩ := certificate_rows hash s last cert initial current _ rs loop
  have point : x = (w .finalRounds : Fin (cfgOf d).f → F) :=
    List.ofFn_injective (eq.symm.trans draws)
  have same : (fun j : Fin (cfgOf d).f => quad (a .finalRounds j.val)) =
      fun j => quad (slice cert (80*j.val) 80) := funext fun j => congrArg quad (rows j)
  constructor
  · rw [same,← input]
    rw [point] at h
    exact h
  · rw [draws]
    exact final_message _ _

#print axioms opening_checks
#print axioms certificate_endpoint
end StarkGen.FiatShamir.Discharge.Rust
