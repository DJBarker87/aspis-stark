import StarkGen.Bytecode.SeededEarlyObserver
import StarkGen.Bytecode.SeededBlocksOfEight

/-! Expose the single seed separately from the auxiliary uniform words. A repeated seed publishes Config only while the request is live. -/
noncomputable section
namespace StarkGen.Zk.Prefix.Seeded
open Bytecode V2.ZK V2.ZK.Hybrid
open V2.Sound (M F)
open V2.Sound.RO (Digest radix)
open scoped Classical V2.Sound.Concrete
set_option synthInstance.maxSize 1024

namespace SourceModel
namespace Variable
open Layouts Future.Format
variable {d : Description}
local notation "cfg" => cfgOf d


namespace Requests
open Future Shared
variable {I K S H : Type} [Field K] {a : ℕ}
  (c : Context d I K) (w : H → IOP.Witness (cfgOf d) M)
  (h : Lazy.History Bytes radix a) (r : H → Caller S H) (q : ℕ)
  (reject : H → X d → Bool)
local notation "s₀" => writesAt c.reg c.hm
local notation "cs" => early c (fun j : State H => w (Prod.fst j)) h (dispatch r) q
  (fun j => reject (Prod.fst j))

variable (f : Oracle)

def trial (s : Digest) (j : State H) :=
  (uniformOfFintype (Words 3 × Words (m d))).bind fun z =>
    observe (cs j) (once s₀ (run c (w (Prod.fst j))) f ((seedSplit (m d)).symm (s,z))) f

theorem average :
    avgStep (trial c w h r q reject f) = Shared.real s₀ cs f := by
  funext j
  let k := fun v => observe (cs j) (once s₀ (run c (w (Prod.fst j))) f v) f
  exact (uniform_prod_bind (fun p => k ((seedSplit (m d)).symm p))).trans
    (bind_uniform_equiv (seedSplit (m d)).symm k)

def duplicate (j : State H) :=
  let o := dispatch r j
  let view := Replay.session (failed (q := q) d o)
  o.finish (Lazy.walk view f (o.start (.error .config)) q)

def checkedStep := request (trial c w h r q reject f) (duplicate (d := d) r q f)

theorem checked_cost [Fintype H] (Q : ℕ) (i : State H) :
    Close (campaign (checkedStep c w h r q reject f) Q i)
      (campaign (Shared.real s₀ cs f) (8*Q) i) (Q * (28 / (radix : ℝ))) := by
  rw [← average]
  exact duplicates _ _ Q i

#print axioms checked_cost
end Requests

end Variable
end SourceModel
end StarkGen.Zk.Prefix.Seeded
