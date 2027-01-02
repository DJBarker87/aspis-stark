import StarkGen.Bytecode.SeededStrategy
import StarkGen.Bytecode.SeededLocal

/-! Replace one attempt under a continuation which can still inspect
the oracle. Both comparisons pay for every remaining adaptive read. -/
noncomputable section
namespace StarkGen.Zk.Prefix.Seeded
open Bytecode V2.ZK V2.ZK.Hybrid
open V2.Sound (M F)
open V2.Sound.RO (Digest radix)
open scoped Classical V2.Sound.Concrete
set_option synthInstance.maxSize 1024

namespace Future

open Shared
variable {H S B Z T : Type} {n m q a t L : ℕ}
  (R : Finset Bytes) (h : Lazy.History Bytes radix a) (s : Schedule m)
  (c : Lazy.Circuit Bytes S H B Z radix n m q)
  (u : Machine H T t) (p : B → S → H)
local instance : DecidableEq Bytes := fun a b => Classical.propDecidable (a = b)

def charge (m n a q : ℕ) : ℝ :=
  Shared.cost a q m + ((n*n + m*(a+q) : ℕ) : ℝ) / radix

variable [Fintype B] [Nonempty B]

theorem erase (wire : ∀ b, Collision.Local c b L) :
    Close (joint h c s)
      ((uniformOfFintype B).bind fun b =>
        experiment (Lazy.erased h (c.publicView (c.observe b))))
      (charge m L a q) := by
  have step := mix (uniformOfFintype B) (fun b => Collision.compare h c b (wire b))
  have eq : (uniformOfFintype B).bind (fun b =>
      experiment fun x => Lazy.execute h c (c.split.symm (b,x))) =
      experiment (Lazy.execute h c) :=
    (uniform_prod_bind (fun y => Lazy.execute h c (c.split.symm y))).trans
      (bind_uniform_equiv c.split.symm (Lazy.execute h c))
  rw [eq] at step
  exact (detach h c s).trans step

def fixedReal (f : Oracle) :=
  experiment fun w =>
    let y := once s c.toProgram f w
    let b := (c.split y).1
    result u f (p b (Lazy.walk (session c y) f (c.start y) q))

def fixedRaw (f : Oracle) :=
  (uniformOfFintype B).bind fun b =>
    experiment fun x =>
      let r := c.publicView (c.observe b)
      let v := Lazy.visible r x
      let g := savedOracle (r.saved v) f
      result u g (p b (Lazy.walk r g (r.start v) q))

theorem fixed_step (first : covered R (batch s).toProgram) (second : covered R c.toProgram)
    (space : Shared.reserved s c.toProgram) (wire : ∀ b, Collision.Local c b L) :
    Close ((uniformOfFintype (Table R)).bind fun z => fixedReal s c u p (history R h z).base)
      ((uniformOfFintype (Table R)).bind fun z => fixedRaw c u p (history R h z).base)
      (charge m L a (q+t)) := by
  let d := lift u c p
  have eq (z : Table R) : fixedReal s c u p (history R h z).base =
      experiment fun w =>
        let f := complete R (Lazy.initial h) z
        observe d (once s d.toProgram f w) f := by
    apply congrArg experiment
    funext w
    let f := (history R h z).base
    let y := once s c.toProgram f w
    exact (chain u (session c y) (p (c.split y).1) f (c.start y)).symm
  simp only [eq]
  rw [averaged R h s d first second space]
  apply mix
  intro z
  have e : fixedRaw c u p (history R h z).base =
      (uniformOfFintype B).bind (fun b =>
        experiment (Lazy.erased (history R h z) (d.publicView (d.observe b)))) := by
    apply congrArg (PMF.bind _)
    funext b
    apply congrArg experiment
    funext x
    let r := c.publicView (c.observe b)
    let v := Lazy.visible r x
    exact (chain u r (p b) (Lazy.retained (history R h z) r v) (r.start v)).symm
  rw [e]
  exact erase _ s d (fun b => liftLocal u c p b (wire b))

def direct (k : Kernel H) (f : Oracle) :=
  experiment fun w => (observe c (once s c.toProgram f w) f).bind (k f)

def average (g : Oracle → PMF H) :=
  (uniformOfFintype (Table R)).bind fun z => g (history R h z).base

variable [Fintype S] [Fintype H] [Nonempty H]

theorem replace (first : covered R (batch s).toProgram) (second : covered R c.toProgram)
    (space : Shared.reserved s c.toProgram) (wire : ∀ b, Collision.Local c b L)
    {k : Kernel H} (hk : Budget H t k) :
    Close (average R h (direct s c k)) (average R h (raw c k)) (charge m L a (q+t)) := by
  induction hk with
  | fixed u =>
    let v := fun b => c.publicView (c.observe b)
    obtain ⟨μ,hμ⟩ := choices (fun z : B × S => (v z.1).finish z.2)
    have marginal (f : Oracle) (b : B) (y : S) :
        ((v b).finish y).bind (result u f) = μ.bind (fun w => result u f (w (b,y))) := by
      have e : μ.map (fun w => w (b,y)) = (v b).finish y := hμ (b,y)
      rw [← e,PMF.bind_map]; rfl
    have left (f : Oracle) : direct s c (result u) f =
        μ.bind fun w => fixedReal s c u (Function.curry w) f := by
      unfold direct fixedReal experiment
      conv => rhs; rw [PMF.bind_comm]
      apply congrArg (PMF.bind _)
      funext w
      let y := once s c.toProgram f w
      exact marginal f (c.split y).1 (Lazy.walk (session c y) f (c.start y) q)
    have right (f : Oracle) : raw c (result u) f =
        μ.bind fun w => fixedRaw c u (Function.curry w) f := by
      unfold raw fixedRaw experiment
      conv => rhs; rw [PMF.bind_comm]
      apply congrArg (PMF.bind _)
      funext b
      conv => rhs; rw [PMF.bind_comm]
      apply congrArg (PMF.bind _)
      funext x
      exact marginal _ b _
    unfold average
    simp only [left,right]
    rw [PMF.bind_comm,PMF.bind_comm (uniformOfFintype (Table R)) μ]
    exact mix μ (fun w => fixed_step R h s c u (Function.curry w) first second space wire)
  | random μ k _ ih =>
    have left (f : Oracle) : direct s c (fun g i => μ.bind fun b => k b g i) f =
        μ.bind fun b => direct s c (k b) f := by
      unfold direct experiment
      conv => rhs; rw [PMF.bind_comm]
      apply congrArg (PMF.bind _)
      funext w
      exact PMF.bind_comm _ _ _
    have right (f : Oracle) : raw c (fun g i => μ.bind fun b => k b g i) f =
        μ.bind fun b => raw c (k b) f := by
      unfold raw experiment
      conv => rhs; rw [PMF.bind_comm]
      apply congrArg (PMF.bind _)
      funext b
      conv => rhs; rw [PMF.bind_comm]
      apply congrArg (PMF.bind _)
      funext x
      unfold watch
      exact PMF.bind_comm _ _ _
    unfold average
    simp only [left,right]
    rw [PMF.bind_comm,PMF.bind_comm (uniformOfFintype (Table R)) μ]
    exact mix μ ih

#print axioms replace
end Future
end StarkGen.Zk.Prefix.Seeded
