import StarkGen.Bytecode.SeededFuture

/-! A simulated suffix is a mixture of adaptive observers. Each step
overlays its public answers on the oracle inherited from the last. -/
noncomputable section
namespace StarkGen.Zk.Prefix.Seeded
open Bytecode V2.ZK V2.ZK.Hybrid
open V2.Sound (M F)
open V2.Sound.RO (Digest radix)
open scoped Classical V2.Sound.Concrete
set_option synthInstance.maxSize 1024

namespace Future

/-- A continuation takes the oracle and current public state. -/
abbrev Kernel (H : Type) := Oracle → H → PMF H

inductive Budget (H : Type) (t : ℕ) : Kernel H → Prop
  | fixed {T : Type} (u : Machine H T t) : Budget H t (result u)
  | random {A : Type} [Fintype A] (μ : PMF A) (k : A → Kernel H)
      (each : ∀ a, Budget H t (k a)) :
      Budget H t (fun f i => μ.bind fun a => k a f i)

variable {H S B Z T : Type} {n m q t : ℕ}
  (u : Machine H T t) (r : Seen S H n q)

def watch (k : Kernel H) (f : Oracle) (x : Words n) :=
  let v := Lazy.visible r x
  let g := savedOracle (r.saved v) f
  (r.finish (Lazy.walk r g (r.start v) q)).bind (k g)

variable (views : H → Seen S H n q) (x : Words n) (p : H → S → H)

def front : Machine H (H × State S T) (q+t) where
  start i := (i,(extend u (views i) (p i)).start (Lazy.visible (views i) x))
  ask z := (extend u (views z.1) (p z.1)).ask z.2
  update z y :=
    let a := views z.1
    let e := extend u a (p z.1)
    (z.1,e.update z.2 ((a.saved (Lazy.visible a x) (e.ask z.2)).getD y))
  finish z := (extend u (views z.1) (p z.1)).finish z.2

theorem front_eq (f : Oracle) (i : H) :
    let a := views i
    let v := Lazy.visible a x
    let g := savedOracle (a.saved v) f
    result (front u views x p) f i =
      result u g (p i (Lazy.walk a g (a.start v) q)) := by
  intro a v g
  let e := extend u a (p i)
  have eq (j : ℕ) : travel (front u views x p) f i j =
      (i,Lazy.walk e g (e.start v) j) := by
    induction j with
    | zero => rfl
    | succ j ih => rw [travel,ih,Lazy.walk]; rfl
  unfold result
  rw [eq]
  exact chain u a (p i) g (a.start v)

variable [Fintype H] [Nonempty H] [Fintype S]

theorem prepend {k : Kernel H} (hk : Budget H t k) :
    Budget H (q+t) (fun f i => watch (views i) k f x) := by
  induction hk with
  | fixed u =>
    obtain ⟨μ,hμ⟩ := choices (fun z : H × S => (views z.1).finish z.2)
    let k := fun w : H × S → H => result (front u views x (Function.curry w))
    have eq : (fun f i => watch (views i) (result u) f x) =
        fun f i => μ.bind (fun w => k w f i) := by
      funext f i
      let a := views i
      let v := Lazy.visible a x
      let g := savedOracle (a.saved v) f
      let s := Lazy.walk a g (a.start v) q
      change (a.finish s).bind (result u g) = _
      have e : μ.map (fun w => w (i,s)) = a.finish s := hμ (i,s)
      rw [← e,PMF.bind_map]
      exact congrArg (PMF.bind μ) (funext fun w => (front_eq u views x (Function.curry w) f i).symm)
    rw [eq]
    exact .random μ k (fun _ => .fixed _)
  | random μ k _ ih =>
    have eq : (fun f i => watch (views i) (fun g j => μ.bind fun a => k a g j) f x) =
        fun f i => μ.bind fun a => watch (views i) (k a) f x := by
      funext f i
      unfold watch
      exact PMF.bind_comm _ _ _
    rw [eq]
    exact .random μ (fun a f i => watch (views i) (k a) f x) ih

variable [Fintype B] [Nonempty B]
  (c : H → Lazy.Circuit Bytes S H B Z radix n m q)

def raw (a : Lazy.Circuit Bytes S H B Z radix n m q) (k : Kernel H) (f : Oracle) :=
  (uniformOfFintype B).bind fun b =>
    experiment (watch (a.publicView (a.observe b)) k f)

def repeatRaw : ℕ → Kernel H
  | 0 => fun _ i => PMF.pure i
  | j+1 => fun f i => raw (c i) (repeatRaw j) f

theorem budget (j : ℕ) : Budget H (q*j) (repeatRaw c j) := by
  induction j with
  | zero =>
    let u : Machine H H 0 := ⟨id,fun _ => [],fun i _ => i,PMF.pure⟩
    rw [Nat.mul_zero]
    exact .fixed u
  | succ j ih =>
    rw [Nat.mul_succ,Nat.add_comm]
    let v := fun b i => (c i).publicView ((c i).observe b)
    exact .random (uniformOfFintype B) (fun b f i => experiment (watch (v b i) (repeatRaw c j) f))
      (fun b => .random (uniformOfFintype (Words n))
        (fun y f i => watch (v b i) (repeatRaw c j) f y) (fun y => prepend (v b) y ih))

#print axioms front_eq
#print axioms budget
end Future
end StarkGen.Zk.Prefix.Seeded
