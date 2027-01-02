import StarkGen.Bytecode.SeededAcross

/-! Chain deterministic adaptive observers. The caller's history is the
only input to the next observer. It can still read the same oracle. -/
noncomputable section
namespace StarkGen.Zk.Prefix.Seeded
open Bytecode V2.ZK V2.ZK.Hybrid
open V2.Sound (M F)
open V2.Sound.RO (Digest radix)
open scoped Classical V2.Sound.Concrete
set_option synthInstance.maxSize 1024

namespace Future

variable {S H T B Z : Type} {q t n m : ℕ}

/-- Sample a deterministic choice for every possible finish state.
Only the marginal at the visited state matters. -/
theorem choices [Fintype S] [Nonempty H] (p : S → PMF H) :
    ∃ μ : PMF (S → H), ∀ i, μ.map (fun u => u i) = p i := by
  have partialLaw (s : Finset S) :
      ∃ μ : PMF (S → H), ∀ i ∈ s, μ.map (fun u => u i) = p i := by
    induction s using Finset.induction_on with
    | empty => exact ⟨PMF.pure (fun _ => Classical.arbitrary H),by simp⟩
    | @insert i s hi ih =>
      obtain ⟨μ,hμ⟩ := ih
      refine ⟨μ.bind (fun u => (p i).map (fun y => Function.update u i y)),?_⟩
      intro j hj
      rcases Finset.mem_insert.mp hj with rfl|h
      · simp [Function.comp_def,PMF.map]
      · have ne : j ≠ i := by rintro rfl; contradiction
        simpa [PMF.map_bind,PMF.map_comp,Function.comp_def,Function.update_of_ne ne,
          PMF.map] using hμ j h
  simpa using partialLaw Finset.univ

theorem mix {V : Type} [Fintype B] (μ : PMF B) {p r : B → PMF V} {ε : ℝ}
    (h : ∀ b, Close (p b) (r b) ε) : Close (μ.bind p) (μ.bind r) ε := by
  have e := mixture μ p r (fun _ => ε) h
  rwa [avg,← Finset.sum_mul,mass,one_mul] at e

structure Machine (H T : Type) (t : ℕ) where
  start : H → T
  ask : T → Bytes
  update : T → Digest → T
  finish : T → PMF H

variable (u : Machine H T t)
def travel (f : Oracle) (i : H) : ℕ → T
  | 0 => u.start i
  | j+1 => let z := travel f i j
           u.update z (f (u.ask z))

def result (f : Oracle) (i : H) := u.finish (travel u f i t)

abbrev State (S T : Type) := (ℕ × S) ⊕ T
variable (r : Seen S H n q) (pick : S → H)

def phase {q : ℕ} (j : ℕ) (s : S) : State S T :=
  if j < q then .inl (j,s) else .inr (u.start (pick s))

def extend : Seen (State S T) H n (q+t) where
  hide := r.hide
  saved := r.saved
  start v := phase (q := q) u pick 0 (r.start v)
  ask := Sum.elim (fun z => r.ask z.2) u.ask
  update := Sum.elim (fun z y => phase (q := q) u pick (z.1+1) (r.update z.2 y))
    (fun z y => .inr (u.update z y))
  finish := Sum.elim (fun _ => r.abort) u.finish
  abort := r.abort

theorem chain (f : Oracle) (s : S) :
    let a := extend u r pick
    a.finish (Lazy.walk a f (phase (q := q) u pick 0 s) (q+t)) =
      result u f (pick (Lazy.walk r f s q)) := by
  intro a
  have pre (j : ℕ) (hj : j ≤ q) :
      Lazy.walk a f (phase (q := q) u pick 0 s) j =
      phase (q := q) u pick j (Lazy.walk r f s j) := by
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [Lazy.walk,ih (by omega),phase,ite_eq_left (show j < q from hj)]
      rfl
  have post (j : ℕ) :
      Lazy.walk a f (phase (q := q) u pick 0 s) (q+j) =
      .inr (travel u f (pick (Lazy.walk r f s q)) j) := by
    induction j with
    | zero => rw [Nat.add_zero,pre q le_rfl,phase,ite_eq_right (lt_irrefl q)]; rfl
    | succ j ih => rw [Nat.add_succ,Lazy.walk,ih]; rfl
  rw [post]
  rfl

variable (c : Lazy.Circuit Bytes S H B Z radix n m q) (p : B → S → H)

def lift : Lazy.Circuit Bytes (State S T) H B B radix n m (q+t) where
  toProgram := c.toProgram
  split := c.split
  observe := id
  publicView b := extend u (c.publicView (c.observe b)) (p b)
  start w := phase (q := q) u (p (c.split w).1) 0 (c.start w)

def lifted (b : B) (d : Lazy.Wiring c b) : Lazy.Wiring (lift u c p) b where
  pin := d.pin
  field := d.field
  separate := d.separate
  protects := d.protects
  start x := by simp only [lift,Equiv.apply_symm_apply,d.start]; rfl
  publicEntry := d.publicEntry
  hidden := d.hidden

#print axioms choices
#print axioms chain
#print axioms lifted
end Future
end StarkGen.Zk.Prefix.Seeded
