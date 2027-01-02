import StarkGen.Bytecode.SeededFuture

/-! Erase after charging a family of exceptional events. Distinctness of
the label vector is one possible criterion. Another is direct comparison
of pairs of requests whose marked words have different byte offsets. -/
noncomputable section
namespace StarkGen.Zk.Prefix.Seeded
open Bytecode V2.ZK V2.ZK.Hybrid
open V2.Sound (M F)
open V2.Sound.RO (Digest radix)
open scoped Classical V2.Sound.Concrete
set_option synthInstance.maxSize 1024

namespace Future

namespace Collision
open Lazy
variable {U n m a q L : ℕ} {K S V B Z : Type} [NeZero U]
  (h : History K U a)
  (c : Circuit K S V B Z U n m q) (b : B)
local notation "p" => c.toProgram
local notation "r" => c.publicView (c.observe b)
local notation "t" => fun x => c.split.symm (b,x)

structure Local (L : ℕ) : Type where
  pin : Fin m → Fin n
  field : Fin m → K → Fin U
  bad : Fin L × Fin L → Labels n U → Prop
  small : ∀ e, avg (uniformOfFintype (Labels n U)) (fun x => if bad e x then 1 else 0)
    ≤ 1 / (U : ℝ)
  separate : ∀ x : Labels n U, (∀ e, ¬bad e x) → ∀ i j k,
    c.input i (t x) = some k → c.input j (t x) = some k → i = j
  protects : ∀ x : Labels n U, ∀ i k, c.input i (t x) = some k → field i k = x (pin i)
  start : ∀ x, c.start (t x) = (r).start (visible r x)
  publicEntry : ∀ x, ∀ k y, (r).saved (visible r x) k = some y →
    ∃ i, c.input i (t x) = some k ∧ (t x) i = y
  hidden : ∀ x i k, c.input i (t x) = some k → (r).saved (visible r x) k = none →
    (r).hide (pin i)


def strict (d : Wiring c b) : Local c b n where
  pin := d.pin
  field := d.field
  bad e x := e.1 ≠ e.2 ∧ x e.1 = x e.2
  small e := by
    by_cases he : e.1 = e.2
    · simp [he,avg]
    exact guess e.1 (fun x => x e.2) (fun _ _ eq => eq _ (Ne.symm he)) _ (fun _ hx => hx.2)
  separate x h := d.separate x fun i j e => by_contra fun ne => h (i,j) ⟨ne,e⟩
  protects := d.protects
  start := d.start
  publicEntry := d.publicEntry
  hidden := d.hidden

def risk (d : Local c b L) (e : Risk L m a q) (x : Labels n U) : Prop :=
  match e with
  | .inl e => d.bad e x
  | .inr (i,.inl j) => x (d.pin i) = d.field i (h.prior j)
  | .inr (i,.inr j) => (r).hide (d.pin i) ∧
      x (d.pin i) = d.field i (query h r (visible r x) j)

theorem rare (d : Local c b L) (e : Risk L m a q) :
    avg (uniformOfFintype (Labels n U)) (fun x => if risk h c b d e x then 1 else 0)
      ≤ 1 / (U : ℝ) := by
  rcases e with ⟨i,j⟩|⟨i,j|j⟩
  · exact d.small (i,j)
  · exact guess (d.pin i) (fun _ => d.field i (h.prior j)) (fun _ _ _ => rfl) _ (fun _ hx => hx)
  · by_cases hi : (r).hide (d.pin i)
    · refine guess (d.pin i) (fun x => d.field i (query h r (visible r x) j))
        ?_ _ (fun _ hx => hx.2)
      intro x y he
      have eq : visible r x = visible r y := by
        funext l
        by_cases hl : l = d.pin i
        · subst l; simp [visible,hi]
        · simp [visible,he l hl]
      rw [eq]
    · simp [risk,hi,avg]

theorem agreement (d : Local c b L) (x : Labels n U) (clean : ∀ e, ¬risk h c b d e x) :
    execute h c (t x) = erased h r x := by
  have ok : Fresh h p (t x) := by
    refine ⟨d.separate x (fun e => clean (.inl e)),?_⟩
    intro i j he
    exact clean (.inr (i,.inl j)) (d.protects x i _ he).symm
  have eq (j : ℕ) (hj : j ≤ q) :
      walk r (lookup h p (t x)) ((r).start (visible r x)) j =
        walk r (retained h r (visible r x)) ((r).start (visible r x)) j := by
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [Lazy.walk,Lazy.walk,ih (by omega)]
      let k := query h r (visible r x) ⟨j,hj⟩
      have same : lookup h p (t x) k = retained h r (visible r x) k := by
        unfold retained lookup
        cases he : (r).saved (visible r x) k with
        | some y =>
          obtain ⟨i,hi,hy⟩ := d.publicEntry x k y he
          split
          · rename_i u
            rw [ok.1 _ i _ u.choose_spec hi,hy]; rfl
          · rename_i u
            exact (u ⟨i,hi⟩).elim
        | none =>
          split
          · rename_i u
            obtain ⟨i,hi⟩ := u
            exact (clean (.inr (i,.inr ⟨j,hj⟩))
              ⟨d.hidden x i k hi he,(d.protects x i k hi).symm⟩).elim
          · rfl
      exact congrArg ((r).update _) same

  obtain ⟨ans,table⟩ := replay h p (t x) ok
  simp only [execute,Lazy.erased,ans,table,Equiv.apply_symm_apply,d.start]
  exact congrArg (r).finish (eq q le_rfl)

theorem compare (d : Local c b L) :
    Close (experiment fun x => execute h c (t x)) (experiment (erased h r))
      (((L*L + m*(a+q) : ℕ) : ℝ) / U) := by
  have card : Fintype.card (Risk L m a q) = L*L + m*(a+q) := by simp [Risk]
  rw [← card]
  exact sites _ _ _ _ (agreement h c b d) (rare h c b d)

#print axioms compare
#print axioms strict
end Collision

def liftLocal {H S T B Z : Type} {m n q j L : ℕ} (u : Machine H T j)
    (c : Lazy.Circuit Bytes S H B Z radix n m q) (p : B → S → H)
    (b : B) (d : Collision.Local c b L) : Collision.Local (lift u c p) b L where
  pin := d.pin
  field := d.field
  bad := d.bad
  small := d.small
  separate := d.separate
  protects := d.protects
  start x := by simp only [lift,Equiv.apply_symm_apply,d.start]; rfl
  publicEntry := d.publicEntry
  hidden := d.hidden

#print axioms liftLocal
end Future
end StarkGen.Zk.Prefix.Seeded
