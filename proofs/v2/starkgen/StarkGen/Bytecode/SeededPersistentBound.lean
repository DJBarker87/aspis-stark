import StarkGen.Bytecode.SeededPublic

/-! A single table for all attempts and a test of the final caller
history. The triangular term counts interactions between attempts. -/
noncomputable section
namespace StarkGen.Zk.Prefix.Seeded
open Bytecode V2.ZK V2.ZK.Hybrid
open V2.Sound (M F)
open V2.Sound.RO (Digest radix)
open scoped Classical V2.Sound.Concrete
set_option synthInstance.maxSize 1024

namespace Future

open Layouts Shared
variable {d : Description} {I K H S R : Type} [Field K] [Fintype R] [Nonempty R]
  {a n m q : ℕ}


def pairs (m q Q : ℕ) : ℝ :=
  (Q:ℝ) * ((Q:ℝ)-1) / 2 * (4+m) * ((reads m q : ℝ) + q) / radix

theorem total_bill (m n q A Q : ℕ) :
    bill m n q Q A = Q * charge m n A q + pairs m q Q := by
  induction Q generalizing A with
  | zero => simp [bill,pairs]
  | succ j ih =>
    rw [bill,ih]
    unfold charge Shared.cost pairs
    push_cast
    ring

def bound (d : Description) (m n a q Q : ℕ) : ℝ :=
  Q * loss d (4+m) 4 (m+q) n m a q orderF + pairs m q Q

theorem total_bound (d : Description) (m n a q Q : ℕ) :
    bill m n q Q a + Q * algebra d = bound d m n a q Q := by
  rw [total_bill]
  unfold algebra charge Shared.cost bound loss
  ring

variable (ix : Indexing d) (reg : Registered d) (hm : d.masked = true)
  (input : ℕ → F) (bit : ℕ → Bool) (ξ : F) (D : IOP.Geometry (cfgOf d) I M F K)
  (sc : Scope d)
  (w : H → IOP.Witness (cfgOf d) M)
  (valid : ∀ i, IOP.Valid (cfgOf d) (relOf d input bit ξ D (verifierZk d)) (w i))
  (h : Lazy.History Bytes radix a)
  (observer : H → Renderer d R S H n m q)
  (reader : H → Stream R → Option (Frame d)) (stop : H → Replay.View S H n m q)
  (g : H → Lazy.Program Bytes radix m) (e : Words m ≃ Blocks d R × Words n)

def builderAt (i : H) :=
  display ix reg input bit ξ D (checkedPlan reg sc hm) (w i) h (observer i) (reader i) (stop i)

local notation "build" => builderAt ix reg hm input bit ξ D sc w h observer reader stop

def circuits (i : H) := program (NB d) (Layouts.attempt (build i) (g i) e)
local notation "cs" => circuits ix reg hm input bit ξ D sc w h observer reader stop g e
local notation "sim" => simulator reg input bit ξ reader observer

variable [Fintype H]

include valid in
theorem simulate (Q : ℕ) (f : Oracle) (i : H) :
    Close (repeatRaw cs Q f i) (sim Q f i) (Q * algebra d) := by
  induction Q generalizing f i with
  | zero => simpa only [repeatRaw,simulator,Nat.cast_zero,zero_mul] using Close.same (PMF.pure i)
  | succ j ih =>
    have start := replace_fields ix reg input bit ξ D (checkedPlan reg sc hm) (w i) h
      (observer i) (reader i) (stop i) (g i) e sc (valid i) (sim j) f hm
    have later : Close (raw (cs i) (repeatRaw cs j) f) (raw (cs i) (sim j) f)
        (j * algebra d) := by
      unfold raw experiment watch
      apply mix
      intro b
      apply mix
      intro x
      apply mix
      intro u
      exact ih _ u
    rw [Nat.cast_succ,add_mul,one_mul]
    exact later.trans start

local instance boundEq : DecidableEq Bytes := fun a b => Classical.propDecidable (a = b)
variable [Fintype S]

include valid in
theorem charged_history {L : ℕ} (s : Schedule m) (A : Finset Bytes)
    (first : covered A (batch s).toProgram)
    (second : ∀ i, covered A (g i))
    (space : ∀ i, Shared.reserved s (g i))
    (suffix : ∀ i y u, (session (cs i) y).ask u ∈ A)
    (wire : ∀ i b, Collision.Local (cs i) b L)
    (Q : ℕ) (i : H) :
    Close ((uniformOfFintype (Table A)).bind fun t =>
        campaign (Shared.real s cs (complete A (Lazy.initial h) t)) Q i)
      ((uniformOfFintype (Table A)).bind fun t => sim Q (complete A (Lazy.initial h) t) i)
      (bound d m L a q Q) := by
  let _ : Nonempty H := ⟨i⟩
  have main := hybrid A s cs first second space suffix wire Q a h le_rfl i
  have last := mix (uniformOfFintype (Table A)) (fun t =>
    simulate ix reg hm input bit ξ D sc w valid h observer reader stop g e Q
      (complete A (Lazy.initial h) t) i)
  rw [← total_bound]
  exact main.trans last

include valid in
theorem public_history (s : Schedule m) (A : Finset Bytes)
    (first : covered A (batch s).toProgram)
    (second : ∀ i, covered A (g i))
    (space : ∀ i, Shared.reserved s (g i))
    (suffix : ∀ i y u, (session (cs i) y).ask u ∈ A)
    (checks : ∀ i b, Replay.Checks (g i) e (Layouts.view (build i)) b)
    (Q : ℕ) (i : H) :
    Close ((uniformOfFintype (Table A)).bind fun t =>
        campaign (Shared.real s cs (complete A (Lazy.initial h) t)) Q i)
      ((uniformOfFintype (Table A)).bind fun t => sim Q (complete A (Lazy.initial h) t) i)
      (bound d m n a q Q) :=
  charged_history ix reg hm input bit ξ D sc w valid h observer reader stop g e s A
    first second space suffix (fun j b =>
      Collision.strict _ _ (Layouts.wiring _ _ _ b (checks j b))) Q i

include valid in
theorem cached_history (s : Schedule m)
    (space : ∀ i, Shared.reserved s (g i))
    (checks : ∀ i b, Replay.Checks (g i) e (Layouts.view (build i)) b) :
    ∃ A : Finset Bytes, covered A (batch s).toProgram ∧
      (∀ i, covered A (g i)) ∧ (∀ i y u, (session (cs i) y).ask u ∈ A) ∧
      ∀ Q i, Close ((campaign (transition s cs) Q (⟨a,h⟩,i)).map Prod.snd)
        ((uniformOfFintype (Table A)).bind fun t => sim Q (complete A (Lazy.initial h) t) i)
        (bound d m n a q Q) := by
  obtain ⟨A,first,second,suffix⟩ := Shared.domain s cs
  refine ⟨A,first,second,suffix,?_⟩
  intro Q i
  rw [← persistent_campaign A s cs first second space suffix]
  exact public_history ix reg hm input bit ξ D sc w valid h observer reader stop g e
    s A first second space suffix checks Q i

#print axioms charged_history
#print axioms cached_history
#print axioms total_bill
#print axioms total_bound
#print axioms simulate
#print axioms public_history
end Future
end StarkGen.Zk.Prefix.Seeded
