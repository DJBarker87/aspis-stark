import StarkGen.Bytecode.SeededSpare
import StarkGen.Bytecode.SeededCausal

/-! Run the seed batch and transcript, then give the same random
function to an arbitrary continuation. The continuation can execute
the verifier, the observer and further attempts. -/
noncomputable section
namespace StarkGen.Zk.Prefix.Seeded
open Bytecode V2.ZK V2.ZK.Hybrid
open V2.Sound (M F)
open V2.Sound.RO (Digest radix)
open scoped Classical V2.Sound.Concrete

namespace Shared
variable {m a n q : ℕ} {S H B Z V : Type}
  (R : Finset Bytes) (h : Lazy.History Bytes radix a)
  (s : Schedule m) (g : Lazy.Program Bytes radix m)

local instance : DecidableEq Bytes := fun a b => Classical.propDecidable (a = b)

def reserved := ∀ i y j, g.input i y = some j → s.slot i = none

def once (f : Oracle) (w : Words (4+m)) :=
  let y := runDirect (batch s).toProgram f w (4+m)
  runDirect g f (emit y) m

theorem persistent (first : covered R (batch s).toProgram) (second : covered R g)
    (space : reserved s g) (k : Words m → Oracle → PMF V) :
    ((uniformOfFintype (Table R)).bind fun t =>
      let f := complete R (Lazy.initial h) t
      experiment fun w => k (once s g f w) f) =
    (experiment fun w =>
      let y := expanded h s w
      let z := resume g (emit y.1) y.2 m
      (uniformOfFintype (Table R)).bind fun t => k z.1 (complete R z.2 t)) := by
  have one := defer R (batch s).toProgram (Lazy.initial h) first (4+m) le_rfl
    (fun _ y f => k (runDirect g f (emit y) m) f) (by intros; rfl)
  simp only [resumed_initial] at one
  have two := indexed R g (fun w => (expanded h s w).2) (fun w => emit (expanded h s w).1)
    (Fin.natAdd 4) second (fun i y j e => spare h s i (space i y j e)) m le_rfl
    (fun _ => k) (by intros; rfl)
  unfold experiment
  rw [PMF.bind_comm]
  unfold expanded at two
  unfold once expanded
  simp only [experiment] at one two
  dsimp only
  rw [one,two]

variable (c : Lazy.Circuit Bytes S H B Z radix n m q)

def history (t : Table R) : Lazy.History Bytes radix a :=
  ⟨complete R (Lazy.initial h) t,h.prior⟩

theorem init (t : Table R) : Lazy.initial (history R h t) = Lazy.initial h := by
  funext j
  simp only [Lazy.initial,history,complete,savedOracle]
  split <;> simp_all

def observe (y : Words m) (f : Oracle) :=
  let r := session c y
  r.finish (Lazy.walk r f (c.start y) q)

theorem averaged (first : covered R (batch s).toProgram) (second : covered R c.toProgram)
    (space : reserved s c.toProgram) :
    ((uniformOfFintype (Table R)).bind fun t =>
      let f := complete R (Lazy.initial h) t
      experiment fun w => observe c (once s c.toProgram f w) f) =
    (uniformOfFintype (Table R)).bind fun t => joint (history R h t) c s := by
  rw [persistent R h s c.toProgram first second space (observe c)]
  unfold experiment
  rw [PMF.bind_comm]
  apply congrArg (PMF.bind _)
  funext t
  unfold joint
  apply congrArg (PMF.bind _)
  funext w
  dsimp only
  rw [← resumed_initial,init,resumed_initial]
  let z := logAfter h c s w
  have old := (run_answers h (batch s).toProgram w (4+m) le_rfl).1
  have eq : savedOracle z.2 (history R h t).base = complete R z.2 t := by
    funext j
    change (z.2 j).getD ((Lazy.initial h j).getD _) = (z.2 j).getD _
    cases e : Lazy.initial h j with
    | none => rfl
    | some y =>
      have keep : z.2 j = some y := retains h c s w _ _ (old _ _ e)
      rw [keep]; rfl
  exact congrArg (observe c z.1) eq.symm

theorem clock_reserved {d : Description} {b l : ℕ} (nc : cells d = number b)
    (hb : b ≤ 253) (hl : l ≤ 2^32) (ops : Clock.Code (slots b l))
    (init : Words (slots b l) → S)
    (view : Stream Rest → List (Option M) → List (Option F) → Seen S H (labels l) q) :
    reserved (padded hb hl) (program (b*511) (Clock.attempt nc ops init view)).toProgram := by
  intro i y j e
  change (if i.val < number b*256 + 3*l then none else _) = some j at e
  split at e
  · contradiction
  next h =>
    have low : ¬i.val < number b*256 := fun e => h (lt_of_lt_of_le e (Nat.le_add_right _ _))
    simp only [padded,schedule,dite_eq_right low,dite_eq_right h]

#print axioms persistent
#print axioms averaged
#print axioms clock_reserved
end Shared
end StarkGen.Zk.Prefix.Seeded
