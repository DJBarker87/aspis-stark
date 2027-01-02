import StarkGen.Bytecode.SeededRespond

/-! A caller starts from bytes or the published error. Rejected draws
replay no entries. Other views replay only visible operands. -/
noncomputable section
namespace StarkGen.Zk.Prefix.Seeded
open Bytecode V2.ZK V2.ZK.Hybrid
open V2.Sound (M F)
open V2.Sound.RO (Digest radix)
open scoped Classical V2.Sound.Concrete
set_option synthInstance.maxSize 1024

namespace SourceModel
open V2.Sound.RO (reduce)

namespace Variable
open Layouts
variable {d : Description}
local notation "cfg" => cfgOf d

open Future.Format
variable {I K S H : Type} [Field K] {q a : ℕ}

structure Caller (S H : Type) where
  start : Except Control.Error Bytes → S
  ask : S → Bytes
  update : S → Digest → S
  finish : S → PMF H
  abort : PMF H

variable (c : Context d I K) (caller : Caller S H) (x : X d) (v : Msg d)

def publicLeaf (tree : Tree) (j : ℕ) :=
  if h : ∃ i, queried x tree i = j then leafBytes v tree h.choose else []

def disclosed (i : Fin (m d)) :=
  body c.reg c.header x v (publicLeaf x v) true true i

def selectedEntry (mask : Fin (n d) → Bool) (e : Entry (n d)) :=
  if mask (mark mask e) ∨ e.on = false then none else some e

def failed (d : Description) (o : Caller S H) : Replay.View S H (n d) (m d) q where
  hide := fun _ => true
  replay := fun _ _ => none
  start := fun _ => o.start (.error .guard)
  ask := o.ask
  update := o.update
  finish := o.finish
  abort := o.abort

def success : Replay.View S H (n d) (m d) q where
  hide := hide x
  replay y i := (selectedEntry (d := d) (hide x) (disclosed c x v i)).bind
    fun e => recordAt e (answer x i) y
  start y := caller.start (report c.header (indices x) (observed (d := d) y) (some v))
  ask := caller.ask
  update := caller.update
  finish := caller.finish
  abort := caller.abort

def observer : Renderer d (R d) S H (n d) (m d) q := fun y r =>
  match r with
  | some t => success c caller y t
  | none => failed d caller

theorem rendered (q : ℕ) (u : Words (n d)) :
    let view := success (q := q) c caller x v
    view.start (Replay.visible view u) =
      caller.start (report c.header (indices x) (compact (d := d) u) (some v)) :=
  congrArg caller.start (sameReport x u c.header (some v))

variable (w : IOP.Witness (cfgOf d) M) (b : Blocks d (R d))
  (h : Lazy.History Bytes radix a)

def output : Clock.Report d :=
  let xs := values (d := d) b.1
  match collect ((xs.take (NB d)).map (Option.map fun y => coordinates y 0)),
      collect (xs.drop (NB d)) with
  | some u, some z =>
    if ready b.2 ∧ rankGuard c.reg (sample b.2) (freeRow d) then
      some (produce c w b.2 (Clock.load _ u,Clock.load _ z)) else none
  | _,_ => none

def build (q : ℕ) := Future.builderAt (index c.reg c.hm) c.reg c.hm c.input c.bit c.ξ c.D c.sc
  (fun _ : H => w) h (fun _ => observer (q := q) c caller) (fun _ => read c.reg)
  (fun _ => failed d caller)

theorem reader (q : ℕ) (j : H) :
    Layouts.view (build (q := q) c caller w h j) b = observer (q := q) c caller b.2 (output c w b) := by
  unfold Layouts.view build Future.builderAt display output values
  dsimp only
  generalize collect ((List.take (NB d) (consume decodeF (cells d) b.1 []).reverse).map
    (Option.map fun y => coordinates y 0)) = a₁
  generalize collect (List.drop (NB d) (consume decodeF (cells d) b.1 []).reverse) = a₂
  cases a₁ <;> cases a₂ <;> try rfl
  · have eq : (publicBlocks decodeF (read c.reg)
        (Layouts.finish h (observer (q := q) c caller))).frame b.2 = read c.reg b.2 := by
      simp only [publicBlocks,read]
      split <;> rfl
    dsimp only
    rw [eq,guarded]

#print axioms reader
#print axioms rendered
end Variable
end SourceModel
end StarkGen.Zk.Prefix.Seeded
