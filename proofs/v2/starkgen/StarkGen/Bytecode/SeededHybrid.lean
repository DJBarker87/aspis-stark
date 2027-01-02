import StarkGen.Bytecode.SeededCapacity
import StarkGen.Bytecode.SeededReplace

/-! Replace the last attempt first. The prefix retains all private
entries, while the suffix sees only the public overlay and can issue
q further adaptive reads per attempt. -/
noncomputable section
namespace StarkGen.Zk.Prefix.Seeded
open Bytecode V2.ZK V2.ZK.Hybrid
open V2.Sound (M F)
open V2.Sound.RO (Digest radix)
open scoped Classical V2.Sound.Concrete
set_option synthInstance.maxSize 1024

namespace Future

open Shared
variable {H S B Z : Type} {n m q a L : ℕ}
  (R : Finset Bytes) (s : Schedule m)
  (c : H → Lazy.Circuit Bytes S H B Z radix n m q)
local instance hybridEq : DecidableEq Bytes := fun a b => Classical.propDecidable (a = b)

def bill (m n q : ℕ) : ℕ → ℕ → ℝ
  | 0,_ => 0
  | j+1,A => bill m n q j (A+reads m q) + charge m n A (q+q*j)

def continueWith (h : Lazy.History Bytes radix a)
    (d : Lazy.Circuit Bytes S H B Z radix n m q) (k : Kernel H) :=
  experiment fun w =>
    let z := logAfter h d s w
    let r := session d z.1
    experiment fun v =>
      let u := walkLog r (d.start z.1) z.2 q v
      (r.finish u.1).bind fun j =>
        (uniformOfFintype (Table R)).bind fun t => k (complete R u.2 t) j

theorem move (h : Lazy.History Bytes radix a)
    (d : Lazy.Circuit Bytes S H B Z radix n m q)
    (first : covered R (batch s).toProgram)
    (second : covered R d.toProgram)
    (space : Shared.reserved s d.toProgram)
    (suffix : ∀ y u, (session d y).ask u ∈ R) (k : Kernel H) :
    average R h (direct s d k) = continueWith R s h d k := by
  let after := fun y f => (observe d y f).bind (k f)
  refine (persistent R h s d.toProgram first second space after).trans ?_
  apply congrArg experiment
  funext w
  let z := logAfter h d s w
  let r := session d z.1
  let start := d.start z.1
  let next := fun u f => (r.finish u).bind (k f)
  refine (walk_eq R r start z.2 (suffix z.1) next q le_rfl).trans ?_
  apply congrArg experiment
  funext v
  let y := walkLog r start z.2 q v
  exact PMF.bind_comm _ _ (fun t j => k (complete R y.2 t) j)

variable [Fintype B] [Nonempty B] [Fintype S] [Fintype H] [Nonempty H]

theorem hybrid
    (first : covered R (batch s).toProgram)
    (second : ∀ i, covered R (c i).toProgram)
    (space : ∀ i, Shared.reserved s (c i).toProgram)
    (suffix : ∀ i y u, (session (c i) y).ask u ∈ R)
    (wire : ∀ i b, Collision.Local (c i) b L)
    (Q A : ℕ) (h : Lazy.History Bytes radix a) (ha : a ≤ A) (i : H) :
    Close (average R h (fun f => campaign (Shared.real s c f) Q i))
      (average R h (fun f => repeatRaw c Q f i)) (bill m L q Q A) := by
  induction Q generalizing A a i with
  | zero => exact Close.same _
  | succ Q ih =>
    let realTail : Kernel H := fun f => campaign (Shared.real s c f) Q
    let simTail := repeatRaw c Q
    have before : Close (average R h (direct s (c i) realTail))
        (average R h (direct s (c i) simTail)) (bill m L q Q (A+reads m q)) := by
      rw [move R s h _ first (second i) (space i) (suffix i),
        move R s h _ first (second i) (space i) (suffix i)]
      unfold continueWith experiment
      apply mix
      intro w
      apply mix
      intro v
      apply mix
      intro j
      obtain ⟨p,cap,eq⟩ := (growth h s (c i) w v).prior
      have e := ih (A+reads m q) p.2 (cap.trans (Nat.add_le_add_right ha _)) j
      unfold average history at e
      change Close ((uniformOfFintype (Table R)).bind fun z => realTail (complete R (store p) z) j)
        ((uniformOfFintype (Table R)).bind fun z => simTail (complete R (store p) z) j) _ at e
      rw [eq] at e
      exact e
    have step := replace R h s (c i) first (second i) (space i) (wire i) (budget c Q)
    have mono : charge m L a (q+q*Q) ≤ charge m L A (q+q*Q) := by
      unfold charge Shared.cost
      gcongr
    have bound := before.trans (step.mono mono)
    simp only [campaign,Shared.real,PMF.bind_bind,experiment]
    exact bound

#print axioms move
#print axioms hybrid
end Future
end StarkGen.Zk.Prefix.Seeded
