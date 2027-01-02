import StarkGen.Bytecode.SeededCausal
import StarkGen.Bytecode.SeededReplay

/-! A public renderer receives the algebraic messages and public tape.
All label randomness, including the observer's saved answers, is drawn
inside the programmed session. -/
noncomputable section
namespace StarkGen.Zk.Prefix.Seeded
open Bytecode V2.ZK V2.ZK.Hybrid
open V2.Sound (M F)
open V2.Sound.RO (Digest radix)
open scoped Classical V2.Sound.Concrete

namespace Clock
open Arrays
variable {d : Description} {S H I K : Type} [Field K] {l q a : ℕ}
local notation "cfg" => cfgOf d
abbrev Report (d : Description) := Option (Messages (cfgOf d) M F)

def report : Outcome d → Report d
  | .rejected => none
  | .published p => some p.fields

variable (reg : Registered d) (size : (cfgOf d).n = 10) (w : IOP.Witness (cfgOf d) M)
    (empty : d.tables.length = 0)
    (input : ℕ → F) (bit : ℕ → Bool) (ξ : F) (D : IOP.Geometry (cfgOf d) I M F K)

def fields (frame : Option (Frame d)) (v : Base d) (e : Extension) : Report d :=
  match frame with
  | none => none
  | some s =>
    if h : columnGuard reg s.a then
      let t := tape reg s.a
      let pass := (guard_iff reg s.a).mp ((columns_iff reg s.a).mp h)
      let b := proverOf d input bit ξ t s.z (builder bit s.z D (.empty empty))
      let u := triple size e
      let z := unpack reg u.1
      some (messages t pass s.pub b w (pads size w v) z.1 z.2 u.2.1 u.2.2)
    else none

theorem fields_law (frame : Option (Frame d)) (v : Base d) (e : Extension)
    (k : Report d → PMF H) :
    (outcome reg size w empty input bit ξ D frame v e).bind (fun y => k (report y)) =
      k (fields reg size w empty input bit ξ D frame v e) := by
  cases frame with
  | none => simp [outcome,fields,report]
  | some s =>
    simp only [outcome,fields]
    split <;> simp [publish,report,disclose,PMF.bind_map,Function.comp_def]

abbrev Renderer (d : Description) (S H : Type) (l q : ℕ) :=
  Stream Rest → Report d → Replay.View S H (labels l) (slots (cfgOf d).base l) q

variable (h : Lazy.History Bytes radix a) (render : Renderer d S H l q)
    (read : Stream Rest → Option (Frame d))

def post (x : Stream Rest) (y : Outcome d) :=
  experiment (Lazy.programmed h (Replay.session (render x (report y))))

def load {A : Type} [Zero A] (n : ℕ) (xs : List A) (i : Fin n) := xs.getD i.val 0

theorem loaded {A : Type} [Zero A] {n : ℕ} (f : Fin n → A) :
    load n (List.ofFn f) = f := by
  funext i
  simp [load,List.getD,i.isLt]

def successView (x : Stream Rest) (v : List M) (e : List F) :=
  let frame := (publicBlocks decodeF read (post h render)).frame x
  render x (fields reg size w empty input bit ξ D frame (load _ v) (load _ e))

theorem each (x : Stream Rest) (v : Base d) (e : Extension) :
    experiment (Lazy.programmed h (Replay.session
      (successView reg size w empty input bit ξ D h render read x (List.ofFn v) (List.ofFn e)))) =
      (outcome reg size w empty input bit ξ D
        ((publicBlocks decodeF read (post h render)).frame x) v e).bind (post h render x) := by
  simp only [successView,loaded]
  exact (fields_law reg size w empty input bit ξ D _ v e
    (fun z => experiment (Lazy.programmed h (Replay.session (render x z))))).symm

#print axioms fields_law
#print axioms each
end Clock
end StarkGen.Zk.Prefix.Seeded
