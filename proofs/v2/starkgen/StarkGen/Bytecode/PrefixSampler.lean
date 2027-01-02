import ZK.Sampler

/-! The prefix sampler uses one byte of counters per draw.
Generalise the two-block calculation in ZK.Sampler to arbitrary depth. -/
noncomputable section
namespace StarkGen.Zk.Prefix
open V2.ZK
open scoped Classical
variable {K V : Type} {U f : ℕ} [NeZero U] [NeZero f]

def draws (decode : Fin f ≃ K) (U : ℕ) [NeZero U] : ℕ → PMF (Option K)
  | 0 => PMF.pure none
  | n+1 => (sample decode U).bind fun y => if y.isSome then PMF.pure y else draws decode U n

variable [Fintype K] [Nonempty K]

theorem draws_law (decode : Fin f ≃ K) (k : Option K → PMF Bool) (n : ℕ) :
    yes ((draws decode U n).bind k) =
      (1 - rejected U f ^ n) * yes ((uniformOfFintype K).bind (fun y => k (some y))) +
        rejected U f ^ n * yes (k none) := by
  induction n with
  | zero => simp [draws]
  | succ n ih =>
    rw [draws,PMF.bind_bind,once]
    simp only [Option.isSome_some,ite_true,PMF.pure_bind,Option.isSome_none,Bool.false_eq_true,
      ite_false,ih,pow_succ]
    ring

theorem prefix_draws (decode : Fin f ≃ K) (k : Option K → PMF V) (n : ℕ) :
    Close ((draws decode U n).bind k) (((uniformOfFintype K).map some).bind k)
      (rejected U f ^ n) := by
  intro test
  rw [PMF.bind_bind,draws_law,PMF.bind_bind,PMF.bind_map]
  unfold Function.comp
  have nn : 0 ≤ rejected U f ^ n := by unfold rejected; positivity
  rw [show ∀ a b r : ℝ, (1-r)*a + r*b - a = r*(b-a) from fun a b r => by ring,
    abs_mul,abs_of_nonneg nn]
  apply mul_le_of_le_one_right nn
  rw [← PMF.bind_bind]
  exact Close.one _ _ test

theorem sampler_bound (decode : Fin f ≃ K) (finish : List (Option K) → PMF V)
    (cells : ℕ) (xs : List (Option K)) :
    Close (rows (draws decode U 256) finish cells xs)
      (rows ((uniformOfFintype K).map some) finish cells xs)
      (cells * rejected U f ^ 256) := by
  induction cells generalizing xs with
  | zero => simpa [rows] using Close.same (finish xs)
  | succ n ih =>
    rw [rows,rows]
    refine ((prefix_draws decode _ 256).trans (mixture _ _ _
      (fun _ => n * rejected U f ^ 256) (fun y => ih (y :: xs)))).mono ?_
    rw [avg,← Finset.sum_mul,mass,one_mul,Nat.cast_succ,add_mul,one_mul,add_comm]

#print axioms draws_law
#print axioms sampler_bound
end StarkGen.Zk.Prefix
