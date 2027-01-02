import StarkGen.Bytecode.SeededStreams

/-! Separate the dependence of the ordinary columns, batch and sumcheck messages on the public draws. -/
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


namespace Parts
open Tapes Arrays
variable {I K : Type} [Field K] (c : Context d I K) (w : IOP.Witness (cfgOf d) M)
    (v : Input d) (x : X d)

def data (z : IOP.Challenges F) : Ordinary cfg M F :=
  let raw := (w,builder c.bit (⟨z,0,0,0⟩ : Coins cfg F) c.D (checkedPlan c.reg c.sc c.hm) w)
  Prefix.fill raw (write (index c.reg c.hm) raw v).1

def basis (v : Input d) := (write (index c.reg c.hm) (0 : Ordinary cfg M F) v).2
def mask (v : Input d) := Arrays.pack c.reg (unpack c.reg (basis c v).1)

def batchAt (p : BlocksAt) (z : IOP.Challenges F) :=
  rawBatch (d := d) p (data c w v z) (mask c v) (basis c v).2.1 (basis c v).2.2

def rounds (z : Coins cfg F) (eta : F) (a : Fin (cfg).n → F) : RoundsOf cfg F :=
  let m := (unpack c.reg (basis c v).1).1
  let g := fun u => eta * result d (Bytecode.atPoint c.input c.bit c.ξ
    (trace (data c w v z.copy)) z.copy z.theta z.zeta z.mu eta u)
  (∑ bits : Fin (cfg).n → Bool, evaluate (boolPt bits) m,fun i j =>
    suffix (cfg).n i * m.2 i j + positive (cfg).dR (slice g a i) j)

theorem helper_eq (z : Coins cfg F) :
    builder c.bit z c.D (checkedPlan c.reg c.sc c.hm) =
      builder c.bit ⟨z.copy,0,0,0⟩ c.D (checkedPlan c.reg c.sc c.hm) := by
  unfold builder
  cases checkedPlan c.reg c.sc c.hm <;> rfl

def assemble (qs : List ℕ) (query : Fin (cfg).q → ℕ) :=
  let a := sampleAt x qs
  let p := blocks x
  let z := pre decodeF x
  let t := tape c.reg a
  let obs := t.observe (mask c v)
  Prefix.render a.alpha (publicData c.reg a p query)
    (active t.toMaps (data c w v z),rounds c w v (challenges x) a.eta a.alpha,
      obs.1,obs.2,(t.observe (basis c v).2.1,t.observe (basis c v).2.2),batchAt c w v p z)

end Parts
end Variable
end SourceModel
end StarkGen.Zk.Prefix.Seeded
