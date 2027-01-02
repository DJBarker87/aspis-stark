import StarkGen.Bytecode.SeededDispatch
import StarkGen.Bytecode.SeededGeneral
import StarkGen.Bytecode.SeededAcross

/-! One masked attempt on a single uniformly sampled function. Future
reads up to the session budget can include verifier and observer calls. -/
noncomputable section
namespace StarkGen.Zk.Prefix.Seeded
open Bytecode V2.ZK V2.ZK.Hybrid
open V2.Sound (M F)
open V2.Sound.RO (Digest radix)
open scoped Classical V2.Sound.Concrete

namespace Clock
variable {d : Description} {S H I K : Type} [Field K] {l q a : ℕ}
local notation "cfg" => cfgOf d
local instance : DecidableEq Bytes := fun a j => Classical.propDecidable (a = j)

def script (r : SourceRows) (b l : ℕ) : Code (slots b l) := dispatch r l (number b)

def machine (nc : cells d = number (cfg).base) (r : SourceRows)
    (stop : Display d S H l q) (ok : Stream Rest → List M → List F → Display d S H l q) :=
  program ((cfg).base*511) (attempt nc (script r (cfg).base l)
    (Replay.start (split nc l) (display stop ok)) (sessions stop ok))

theorem table_bound [Fintype H] (hb : (cfg).base ≤ 253) (hl : l ≤ 2^32)
    (reg : Registered d) (sc : Scope d) (hm : d.masked = true)
    (size : (cfg).n = 10) (layout : intervals d = [(0,512)])
    (next : reserveNext d = true) (cols : (cfg).cols = (cfg).base+3)
    (empty : d.tables.length = 0)
    (input : ℕ → F) (bit : ℕ → Bool) (ξ : F) (D : IOP.Geometry cfg I M F K)
    (w : IOP.Witness cfg M)
    (hw : IOP.Valid cfg (relOf d input bit ξ D (verifierZk d)) w)
    (h : Lazy.History Bytes radix a) (r : SourceRows) (stop : Display d S H l q)
    (render : Renderer d S H l q) (read : Stream Rest → Option (Frame d))
    (R : Finset Bytes) (start : H) :
    let nc := half_cells size layout next (cfg).base cols
    let ok := successView reg size w empty input bit ξ D h render read
    let c := machine nc r stop ok
    let s := padded hb hl
    ∀ (_first : Shared.covered R (batch s).toProgram)
      (_second : Shared.covered R c.toProgram)
      (_checks : ∀ u, Replay.Checks c.toProgram (split nc l) (display stop ok) u),
    Close ((uniformOfFintype (Shared.Table R)).bind fun t =>
      let f := Shared.complete R (Lazy.initial h) t
      experiment fun v => Shared.observe c (Shared.once s c.toProgram f v) f)
      ((uniformOfFintype (Shared.Table R)).bind fun t =>
        Source.simulateStep (publicBlocks decodeF read (post (Shared.history R h t) render))
          reg input bit ξ)
      (Shared.error a q (slots (cfg).base l) (labels l) (cells d)) := by
  intro nc ok c s first second checks
  let ops := script r (cfg).base l
  have reserved := Shared.clock_reserved nc hb hl ops
    (Replay.start (split nc l) (display stop ok)) (sessions stop ok)
  rw [Shared.averaged R h s c first second reserved]
  have step (t : Shared.Table R) :
      Close (joint (Shared.history R h t) c s)
        (Source.simulateStep (publicBlocks decodeF read (post (Shared.history R h t) render))
          reg input bit ξ)
        (Shared.error a q (slots (cfg).base l) (labels l) (cells d)) := by
    let ht := Shared.history R h t
    have eq := compare hb hl reg sc hm size layout next cols empty input bit ξ D
      (fun _ => w) (fun _ => hw) (fun _ => ht) (fun _ => ops) (fun _ => stop)
      (fun _ => render) (fun _ => read) 1 start (fun _ => checks)
    simp only [campaign,PMF.bind_pure,Nat.cast_one,one_mul] at eq
    rw [draw_eq,← Shared.direct_joint] at eq
    exact eq
  have bound := mixture (uniformOfFintype (Shared.Table R)) _ _ _ step
  rw [avg,← Finset.sum_mul,mass,one_mul] at bound
  exact bound

#print axioms table_bound
end Clock
end StarkGen.Zk.Prefix.Seeded
