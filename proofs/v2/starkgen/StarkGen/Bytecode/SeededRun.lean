import StarkGen.Bytecode.SeededStop

/-! Repeated fresh attempts, using a short-circuit cell sampler and
the same coupled total oracle for the transcript and verifier. -/
noncomputable section
namespace StarkGen.Zk.Prefix.Seeded.Arrays
open Bytecode V2.ZK V2.ZK.Hybrid
open V2.Sound (M F)
open V2.Sound.RO (radix)
open scoped Classical V2.Sound.Concrete

variable {d : Description} {a b l q : ℕ} {H S I K : Type} [Field K]
local notation "cfg" => cfgOf d

def drawStep (nc : cells d = number b) (hb : b ≤ 253) (hl : l ≤ 2^32)
    (h : Lazy.History Bytes radix a) (ops : Calls (slots b l)) (init : Words (slots b l) → S)
    (guard : Seen S H (labels l) q)
    (ok : Stream Rest → List M → List F → Seen S H (labels l) q) : PMF H :=
  let r := attempt nc ops init (checked guard ok)
  let c := program (b*511) r
  let s := padded hb hl
  experiment fun v =>
    let f := finalOracle h c s v
    let z := runDirect (script ops) f (supply s v f) (slots b l)
    let values := (untilMiss f (keysInOrder nc hb (v (seedPin 0)))).2
    let obs := select guard ok (b*511) (r.split z).1.2 values
    obs.finish (Lazy.walk obs f (init z) q)

theorem draw_eq (nc : cells d = number b) (hb : b ≤ 253) (hl : l ≤ 2^32)
    (h : Lazy.History Bytes radix a) (ops : Calls (slots b l)) (init : Words (slots b l) → S)
    (guard : Seen S H (labels l) q)
    (ok : Stream Rest → List M → List F → Seen S H (labels l) q) :
    let r := attempt nc ops init (checked guard ok)
    let c := program (b*511) r
    let s := padded hb hl
    drawStep nc hb hl h ops init guard ok =
      experiment fun v => response c s v (finalOracle h c s v) := by
  intro r c s
  unfold drawStep
  dsimp only
  congr 1
  funext v
  let f := finalOracle h c s v
  have eq := session_stop nc hb hl ops init guard ok v f
  dsimp only at eq
  unfold response
  dsimp only
  rw [eq]
  rfl

theorem all_success {A : Type} {n : ℕ} (v : Fin n → A) :
    collect (success v) = some (List.ofFn v) := by
  have e (xs : List A) : collect (xs.map some) = some xs := by
    induction xs <;> simp_all [collect]
  exact e _

theorem draw_campaign [Fintype H] (hb : (cfg).base ≤ 253) (hl : l ≤ 2^32)
    (reg : Registered d) (sc : Scope d) (hm : d.masked = true)
    (size : (cfg).n = 10) (layout : intervals d = [(0,512)])
    (next : reserveNext d = true) (cols : (cfg).cols = (cfg).base+3)
    (empty : d.tables.length = 0)
    (input : ℕ → F) (bit : ℕ → Bool) (ξ : F) (D : IOP.Geometry cfg I M F K)
    (w : H → IOP.Witness cfg M)
    (hw : ∀ i, IOP.Valid cfg (relOf d input bit ξ D (verifierZk d)) (w i))
    (h : H → Lazy.History Bytes radix a)
    (ops : H → Calls (slots (cfg).base l)) (init : H → Words (slots (cfg).base l) → S)
    (guard : H → Seen S H (labels l) q)
    (ok : H → Stream Rest → List M → List F → Seen S H (labels l) q)
    (read : H → Stream Rest → Option (Frame d)) (post : H → Stream Rest → Outcome d → PMF H)
    (Q : ℕ) (start : H) :
    let nc := half_cells size layout next (cfg).base cols
    let r := fun i => attempt nc (ops i) (init i) (checked (guard i) (ok i))
    ∀ (wire : ∀ i u, Lazy.Wiring (program ((cfg).base*511) (r i)) u)
      (each : ∀ i x v e,
        experiment (Lazy.programmed (h i) (ok i x (List.ofFn v) (List.ofFn e))) =
          (outcome reg size (w i) empty input bit ξ D
            ((publicBlocks decodeF (read i) (post i)).frame x) v e).bind (post i x)),
    Close (campaign (fun i => drawStep nc hb hl (h i) (ops i) (init i) (guard i) (ok i)) Q start)
      (campaign (fun i => Source.simulateStep (publicBlocks decodeF (read i) (post i))
        reg input bit ξ) Q start) (Q * halfPrice a q (cfg).base l) := by
  intro nc r wire each
  apply compose
  intro i
  rw [draw_eq]
  refine direct_one hb hl reg sc hm size layout next cols empty input bit ξ D (w i) (hw i)
    (h i) (ops i) (init i) (checked (guard i) (ok i)) (read i) (post i) (wire i) ?_
  intro x v e
  simp only [observed,attempt,checked,all_success]
  exact each i x v e

#print axioms draw_eq
#print axioms all_success
#print axioms draw_campaign
end StarkGen.Zk.Prefix.Seeded.Arrays
