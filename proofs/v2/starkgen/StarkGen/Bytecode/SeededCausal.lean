import StarkGen.Bytecode.SeededClock
import StarkGen.Bytecode.SeededPersistent
import StarkGen.Bytecode.SeededMixture
import StarkGen.Bytecode.SeededRun

/-! Causal layout with bounded counter scans. All calls, including
the verifier's replay and subsequent adaptive queries, use total. -/
noncomputable section
namespace StarkGen.Zk.Prefix.Seeded
open Bytecode V2.ZK V2.ZK.Hybrid
open V2.Sound (M F)
open V2.Sound.RO (Digest radix)
open scoped Classical V2.Sound.Concrete

namespace Clock
open Arrays
variable {d : Description} {b l a q : ℕ} {S H I K : Type} [Field K]
    (nc : cells d = number b) (hb : b ≤ 253) (hl : l ≤ 2^32)
    (ops : Code (slots b l)) (init : Words (slots b l) → S)
    (observe : Stream Rest → List (Option M) → List (Option F) → Seen S H (labels l) q)

def attempt : Half d S H b l q :=
  ⟨run (number b) l ops, split nc l, init, observe⟩

theorem untouched {m : ℕ} (g : Lazy.Program Bytes radix m) (f : Oracle) (v : Words m)
    (i : Fin m) (hi : ∀ x, g.input i x = none) (t : ℕ)
    (lt : i.val < t) (le : t ≤ m) :
    runDirect g f v t i = v i := by
  induction t with
  | zero => omega
  | succ t ih =>
    rw [runDirect,dite_eq_left (show t < m from le)]
    by_cases h : i = ⟨t,le⟩
    · subst i
      rw [Function.update_self]
      simp only [hi,Option.elim]
    · rw [Function.update_of_ne h]
      exact ih (by have ne : i.val ≠ t := fun e => h (Fin.ext e); omega) (by omega)

theorem attempt_cells (hb : b ≤ 253) (hl : l ≤ 2^32) (v : Words (4+slots b l))
    (f : Oracle) (i : Fin (cells d)) :
    let r := attempt nc ops init observe
    let z := runDirect r.hashes f (supply (padded hb hl) v f) (slots b l)
    counter decodeF 256 ((r.split z).1.1 i) =
      (scan (List.ofFn fun t : Fin 256 =>
        encode (.cell (v (seedPin 0)) (location hb (Fin.cast nc i)) t)) f).2 := by
  rw [prefix_draw nc hb hl v f i]
  apply congrArg (counter decodeF 256)
  funext t
  let u : Fin (number b*256) := finProdFinEquiv (Fin.cast nc i,t)
  let j : Fin (slots b l) := ⟨u.val,by unfold slots; omega⟩
  let a := supply (padded hb hl) v f
  have project (y : Words (slots b l)) : (split nc l y).1.1 i t = y j :=
    fixed (b := number b) (l := l) y j (by dsimp [j]; omega)
  change (split nc l (runDirect (run (number b) l ops) f a (slots b l))).1.1 i t =
    (Slots.rearrange nc l a).1.1 i t
  rw [project]
  change _ = a j
  have hi : j.val < number b*256 + 3*l := by dsimp [j]; omega
  exact untouched (run (number b) l ops) f a j (fun _ => ite_eq_left hi) (slots b l) j.isLt le_rfl

theorem attempt_salts (hb : b ≤ 253) (hl : l ≤ 2^32) (v : Words (4+slots b l))
    (f : Oracle) (tree : Tree) (i : Fin l) :
    let r := attempt nc ops init observe
    let z := runDirect r.hashes f (supply (padded hb hl) v f) (slots b l)
    let u : Fin (3*l) := finProdFinEquiv (tree,i)
    (r.split z).2 ⟨u.val,by unfold labels; omega⟩ =
      saltAt f (v (seedPin 0)) tree ⟨i.val,lt_of_lt_of_le i.isLt hl⟩ := by
  intro r z u
  refine Eq.trans ?_ (Slots.salts nc hb hl v f tree i)
  let j : Fin (slots b l) := ⟨number b*256+u.val,by unfold slots; omega⟩
  let a := supply (padded hb hl) v f
  let k : Fin (labels l) := ⟨u.val,by unfold labels; omega⟩
  have project (y : Words (slots b l)) : (split nc l y).2 k = y j :=
    fixed (b := number b) (l := l) y j (by dsimp [j]; omega)
  change (split nc l (runDirect (run (number b) l ops) f a (slots b l))).2 k =
    (Slots.rearrange nc l a).2 k
  rw [project]
  change _ = a j
  have hi : j.val < number b*256 + 3*l := by dsimp [j]; omega
  exact untouched (run (number b) l ops) f a j (fun _ => ite_eq_left hi) (slots b l) j.isLt le_rfl


variable (guard : Seen S H (labels l) q)
    (ok : Stream Rest → List M → List F → Seen S H (labels l) q)

theorem session_stop (v : Words (4+slots b l)) (f : Oracle) :
    let r := attempt nc ops init (checked guard ok)
    let c := program (b*511) r
    let z := runDirect c.toProgram f (supply (padded hb hl) v f) (slots b l)
    session c z = select guard ok (b*511) (r.split z).1.2
      (untilMiss f (keysInOrder nc hb (v (seedPin 0)))).2 := by
  intro r c z
  let p := (r.split z).1
  have cells_eq : (consume decodeF (cells d) p.1 []).reverse =
      (keysInOrder nc hb (v (seedPin 0))).map (fun k => (scan k f).2) := by
    rw [in_order,keysInOrder,List.map_ofFn,List.reverse_nil,List.nil_append]
    apply congrArg List.ofFn
    funext i
    exact attempt_cells nc ops init (checked guard ok) hb hl v f i
  rw [first_stop,← cells_eq]
  exact split_cells guard ok _ _ _


local notation "cfg" => cfgOf d
def drawStep (nc : cells d = number b) (hb : b ≤ 253) (hl : l ≤ 2^32)
    (h : Lazy.History Bytes radix a) (ops : Code (slots b l)) (init : Words (slots b l) → S)
    (guard : Seen S H (labels l) q)
    (ok : Stream Rest → List M → List F → Seen S H (labels l) q) : PMF H :=
  let r := attempt nc ops init (checked guard ok)
  let c := program (b*511) r
  let s := padded hb hl
  experiment fun v =>
    let f := Shared.total h c s v
    let z := runDirect (run (number b) l ops) f (supply s v f) (slots b l)
    let values := (untilMiss f (keysInOrder nc hb (v (seedPin 0)))).2
    let obs := select guard ok (b*511) (r.split z).1.2 values
    obs.finish (Lazy.walk obs f (init z) q)

theorem draw_eq (nc : cells d = number b) (hb : b ≤ 253) (hl : l ≤ 2^32)
    (h : Lazy.History Bytes radix a) (ops : Code (slots b l)) (init : Words (slots b l) → S)
    (guard : Seen S H (labels l) q)
    (ok : Stream Rest → List M → List F → Seen S H (labels l) q) :
    let r := attempt nc ops init (checked guard ok)
    let c := program (b*511) r
    let s := padded hb hl
    drawStep nc hb hl h ops init guard ok =
      experiment fun v => response c s v (Shared.total h c s v) := by
  intro r c s
  unfold drawStep
  dsimp only
  congr 1
  funext v
  let f := Shared.total h c s v
  have eq := session_stop nc hb hl ops init guard ok v f
  dsimp only at eq
  unfold response
  dsimp only
  rw [eq]
  rfl


theorem draw_campaign [Fintype H] (hb : (cfg).base ≤ 253) (hl : l ≤ 2^32)
    (reg : Registered d) (sc : Scope d) (hm : d.masked = true)
    (size : (cfg).n = 10) (layout : intervals d = [(0,512)])
    (next : reserveNext d = true) (cols : (cfg).cols = (cfg).base+3)
    (empty : d.tables.length = 0)
    (input : ℕ → F) (bit : ℕ → Bool) (ξ : F) (D : IOP.Geometry cfg I M F K)
    (w : H → IOP.Witness cfg M)
    (hw : ∀ i, IOP.Valid cfg (relOf d input bit ξ D (verifierZk d)) (w i))
    (h : H → Lazy.History Bytes radix a)
    (ops : H → Code (slots (cfg).base l)) (init : H → Words (slots (cfg).base l) → S)
    (guard : H → Seen S H (labels l) q)
    (ok : H → Stream Rest → List M → List F → Seen S H (labels l) q)
    (read : H → Stream Rest → Option (Frame d)) (post : H → Stream Rest → Outcome d → PMF H)
    (Q : ℕ) (start : H) :
    let nc := half_cells size layout next (cfg).base cols
    let r := fun i => attempt nc (ops i) (init i) (checked (guard i) (ok i))
    ∀ (_wire : ∀ i u, Lazy.Wiring (program ((cfg).base*511) (r i)) u)
      (_each : ∀ i x v e,
        experiment (Lazy.programmed (h i) (ok i x (List.ofFn v) (List.ofFn e))) =
          (outcome reg size (w i) empty input bit ξ D
            ((publicBlocks decodeF (read i) (post i)).frame x) v e).bind (post i x)),
    Close (campaign (fun i => drawStep nc hb hl (h i) (ops i) (init i) (guard i) (ok i)) Q start)
      (campaign (fun i => Source.simulateStep (publicBlocks decodeF (read i) (post i))
        reg input bit ξ) Q start) (Q * Shared.error a q (slots (cfg).base l) (labels l) (cells d)) := by
  intro nc r wire each
  apply compose
  intro i
  rw [draw_eq,← Shared.direct_joint]
  let p := publicBlocks decodeF (read i) (post i)
  have render : renders reg empty input bit ξ D (w i) (h i) (r i) (read i) (post i) := by
    apply render_of_arrays reg hm size layout next cols (w i) empty input bit ξ D
    intro x v e
    simp only [observed,r,attempt,checked,all_success]
    exact each i x v e
  have eq : (uniformOfFintype (Stream Rest)).bind
      (StarkGen.Zk.Prefix.Seeded.fixed d (reply ((cfg).base*511) (h i) (r i))) =
      Source.simulateStep p reg input bit ξ := by
    apply congrArg ((uniformOfFintype (Stream Rest)).bind)
    funext x
    have goodx : good bit D (.empty empty) (w i) (p.frame x) := by
      cases p.frame x <;> trivial
    rw [filled_law _ _ _ 3072 nc,render]
    exact congrArg (fun y => y.bind (post i x))
      (ideal_eq reg input bit ξ D (.empty empty) (w i) sc hm (hw i) (p.frame x) goodx)
  rw [← eq]
  exact Shared.sampled _ _ _ _ (wire i)

#print axioms attempt_cells
#print axioms attempt_salts
#print axioms draw_eq
#print axioms draw_campaign
end Clock
end StarkGen.Zk.Prefix.Seeded
