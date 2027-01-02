import StarkGen.Bytecode.SeededAttempt
import StarkGen.Bytecode.SeededRender

noncomputable section
namespace StarkGen.Zk.Prefix.Seeded.Arrays
open Bytecode V2.ZK V2.ZK.Hybrid
open V2.Sound (M F)
open V2.Sound.RO (radix)
open scoped Classical V2.Sound.Concrete

variable {d : Description} {a l q : ℕ} {H S I K : Type} [Field K]
local notation "cfg" => cfgOf d

/-- One table-free attempt against the total oracle coupled to the cache.
The observation equality compares each successful pair of input arrays,
including frames on which the public sampler or the rank test rejects. -/
theorem direct_one (hb : (cfg).base ≤ 253) (hl : l ≤ 2^32)
    (reg : Registered d) (sc : Scope d) (hm : d.masked = true)
    (size : (cfg).n = 10) (layout : intervals d = [(0,512)])
    (next : reserveNext d = true) (cols : (cfg).cols = (cfg).base+3)
    (empty : d.tables.length = 0)
    (input : ℕ → F) (bit : ℕ → Bool) (ξ : F) (D : IOP.Geometry cfg I M F K)
    (w : IOP.Witness cfg M) (hw : IOP.Valid cfg (relOf d input bit ξ D (verifierZk d)) w)
    (h : Lazy.History Bytes radix a)
    (ops : Calls (slots (cfg).base l)) (init : Words (slots (cfg).base l) → S)
    (observe : Stream Rest → List (Option M) → List (Option F) → Seen S H (labels l) q)
    (read : Stream Rest → Option (Frame d)) (post : Stream Rest → Outcome d → PMF H)
    : let r := attempt (half_cells size layout next (cfg).base cols) ops init observe
      ∀
        (wire : ∀ u, Lazy.Wiring (program ((cfg).base*511) r) u)
        (each : ∀ x v e, observed h r x (success v) (success e) =
          (outcome reg size w empty input bit ξ D
            ((publicBlocks decodeF read post).frame x) v e).bind (post x)),
    let c := program ((cfg).base*511) r
    let s := padded hb hl
    Close (experiment fun v => response c s v (finalOracle h c s v))
      (Source.simulateStep (publicBlocks decodeF read post) reg input bit ξ)
      (halfPrice a q (cfg).base l) := by
  intro r wire each
  have hc : formatted (program ((cfg).base*511) r) :=
    attempt_formats (half_cells size layout next (cfg).base cols) ops init observe
  dsimp only
  rw [← direct_execution h _ _ hc]
  exact filled_one hb hl reg sc hm size layout next cols empty input bit ξ D w hw h r
    read post hc wire (render_of_arrays reg hm size layout next cols w empty input bit ξ D
      h r read post each)

#print axioms direct_one
end StarkGen.Zk.Prefix.Seeded.Arrays
