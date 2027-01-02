import StarkGen.Bytecode.SeededObservation
import StarkGen.Bytecode.SeededTable

/-! Local criteria for the whole program. Rebuild answers from the
public renderer even on a failed attempt. No separate equality of
session laws or of observer start states is needed. -/
noncomputable section
namespace StarkGen.Zk.Prefix.Seeded
open Bytecode V2.ZK V2.ZK.Hybrid
open V2.Sound (M F)
open V2.Sound.RO (Digest radix)
open scoped Classical V2.Sound.Concrete

namespace Replay
variable {n m q : ℕ} {S H B Z : Type}
    (g : Lazy.Program Bytes radix m) (e : Words m ≃ B × Words n)
    (view : B → View S H n m q)

structure Checks (b : B) where
  pin : Fin m → Fin n
  recover : ∀ i x y k, g.input i (e.symm (b,x)) = some k →
    g.input i (e.symm (b,y)) = some k → x (pin i) = y (pin i)
  separate : ∀ x : Words n, Function.Injective x → ∀ i j k,
    g.input i (e.symm (b,x)) = some k → g.input j (e.symm (b,x)) = some k → i = j
  rebuild : ∀ x i, (view b).replay (visible (view b) x) i =
    if (view b).hide (pin i) then none else
      (g.input i (e.symm (b,x))).map (fun k => (k,e.symm (b,x) i))

def transfer (obs : B → Seen S H n q) (eq : ∀ b, obs b = session (view b))
    (b : B) (p : Checks g e view b) :
    Lazy.Wiring (K := Bytes) (Z := Seen S H n q)
      (⟨g,e,obs,id,start e view⟩ : Lazy.Circuit Bytes S H B (Seen S H n q) radix n m q) b := by
  have h := funext eq
  rw [h]
  let w := wiring g e view b p.pin p.recover p.separate p.rebuild
  exact ⟨w.pin,w.field,w.separate,w.protects,w.start,w.publicEntry,w.hidden⟩

end Replay

namespace Clock
open Arrays
variable {d : Description} {S H I K : Type} [Field K] {l q a : ℕ}
local notation "cfg" => cfgOf d

abbrev Display (d : Description) (S H : Type) (l q : ℕ) :=
  Replay.View S H (labels l) (slots (cfgOf d).base l) q

variable (guard : Display d S H l q)
    (ok : Stream Rest → List M → List F → Display d S H l q)

def display (b : Blocks d Rest) :=
  let xs := (consume decodeF (cells d) b.1 []).reverse
  match collect ((xs.take ((cfg).base*511)).map (Option.map fun y => coordinates y 0)),
      collect (xs.drop ((cfg).base*511)) with
  | some v,some e => ok b.2 v e
  | _,_ => guard

def sessions := checked (Replay.session guard) (fun x v e => Replay.session (ok x v e))

def whole (nc : cells d = number (cfg).base) (ops : Code (slots (cfg).base l))
    (b : Blocks d Rest)
    (p : Replay.Checks (run (number (cfg).base) l ops) (split nc l) (display guard ok) b) :
    Lazy.Wiring (program ((cfg).base*511) (attempt nc ops
      (Replay.start (split nc l) (display guard ok)) (sessions guard ok))) b := by
  let r := attempt nc ops (Replay.start (split nc l) (display guard ok)) (sessions guard ok)
  let c := program ((cfg).base*511) r
  have eq (u : Blocks d Rest) : c.observe u = Replay.session (display guard ok u) := by
    simp only [c,program,r,attempt,sessions,checked,display]
    generalize collect (List.map _ _) = v
    generalize collect (List.drop _ _) = e
    cases v <;> cases e <;> rfl
  exact Replay.transfer _ _ _ c.observe eq b p

theorem compare [Fintype H] (hb : (cfg).base ≤ 253) (hl : l ≤ 2^32)
    (reg : Registered d) (sc : Scope d) (hm : d.masked = true)
    (size : (cfg).n = 10) (layout : intervals d = [(0,512)])
    (next : reserveNext d = true) (cols : (cfg).cols = (cfg).base+3)
    (empty : d.tables.length = 0)
    (input : ℕ → F) (bit : ℕ → Bool) (ξ : F) (D : IOP.Geometry cfg I M F K)
    (w : H → IOP.Witness cfg M)
    (hw : ∀ i, IOP.Valid cfg (relOf d input bit ξ D (verifierZk d)) (w i))
    (h : H → Lazy.History Bytes radix a)
    (ops : H → Code (slots (cfg).base l)) (abort : H → Display d S H l q)
    (render : H → Renderer d S H l q) (read : H → Stream Rest → Option (Frame d))
    (Q : ℕ) (start : H) :
    let nc := half_cells size layout next (cfg).base cols
    let success := fun i => successView reg size (w i) empty input bit ξ D (h i) (render i) (read i)
    let view := fun i => display (abort i) (success i)
    ∀ _checks : ∀ i b, Replay.Checks (run (number (cfg).base) l (ops i)) (split nc l) (view i) b,
    Close (campaign (fun i => drawStep nc hb hl (h i) (ops i) (Replay.start (split nc l) (view i))
        (Replay.session (abort i)) (fun x v e => Replay.session (success i x v e))) Q start)
      (campaign (fun i => Source.simulateStep (publicBlocks decodeF (read i) (post (h i) (render i)))
        reg input bit ξ) Q start) (Q * Shared.error a q (slots (cfg).base l) (labels l) (cells d)) := by
  intro nc success view checks
  exact draw_campaign hb hl reg sc hm size layout next cols empty input bit ξ D w hw h ops
    (fun i => Replay.start (split nc l) (view i)) (fun i => Replay.session (abort i))
    (fun i x v e => Replay.session (success i x v e)) read (fun i => post (h i) (render i))
    Q start (fun i b => whole (abort i) (success i) nc (ops i) b (checks i b))
    (fun i => each reg size (w i) empty input bit ξ D (h i) (render i) (read i))

#print axioms whole
#print axioms compare
end Clock
end StarkGen.Zk.Prefix.Seeded
