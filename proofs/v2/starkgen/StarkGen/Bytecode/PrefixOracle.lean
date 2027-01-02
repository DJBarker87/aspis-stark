import StarkGen.Bytecode.PrefixAtoms
import P10.Secret

/-! Quantitative comparisons for a causal hash program. Wiring identifies
the label in each private request, including the salt of an unopened leaf.
A saved public entry has to be an actual query with the same answer. -/
noncomputable section
namespace StarkGen.Zk.Prefix
open V2.ZK V2.ZK.Hybrid
open scoped Classical
variable {Key State V B Z : Type} {U n m a q : ℕ} [NeZero U]

theorem programmed_distance
    (h : Lazy.History Key U a) (c : Lazy.Circuit Key State V B Z U n m q)
    (b : B) (wire : Lazy.Wiring c b) :
    Close (experiment fun x => Lazy.execute h c (c.split.symm (b,x)))
      (experiment (Lazy.programmed h (c.publicView (c.observe b))))
      (((n*n + m*(a+q) : ℕ) : ℝ) / U) := by
  have card : Fintype.card (Lazy.Risk n m a q) = n*n + m*(a+q) := by simp [Lazy.Risk]
  rw [← card]
  apply sites _ _ _ (Lazy.risk h c b wire) _ (Lazy.rare h c b wire)
  intro x ok
  obtain ⟨h₁,h₂,h₃⟩ := Lazy.agreement h c b wire x ok
  exact h₁.trans (h₂.trans h₃)

theorem programmed_mixture [Fintype B] [Nonempty B]
    (h : Lazy.History Key U a) (c : Lazy.Circuit Key State V B Z U n m q)
    (wire : ∀ b, Lazy.Wiring c b) :
    Close (experiment (Lazy.execute h c))
      ((uniformOfFintype B).bind fun b =>
        experiment (Lazy.programmed h (c.publicView (c.observe b))))
      (((n*n + m*(a+q) : ℕ) : ℝ) / U) := by
  have bound := mixture (uniformOfFintype B) _ _ _
    (fun b => programmed_distance h c b (wire b))
  rw [avg,← Finset.sum_mul,mass,one_mul] at bound
  have eq : (uniformOfFintype B).bind (fun b =>
      experiment fun x => Lazy.execute h c (c.split.symm (b,x))) =
      experiment (Lazy.execute h c) := by
    exact (uniform_prod_bind (fun y => Lazy.execute h c (c.split.symm y))).trans
      (bind_uniform_equiv c.split.symm (Lazy.execute h c))
  rwa [eq] at bound

/-- A conditional one-proof comparison. The two bridges are equalities
between concrete experiments, separate from the cost of changing laws. -/
theorem oracle_and_sampler [Fintype B] [Nonempty B]
    {J Y L : Type} [Fintype J] [Fintype L] [Nonempty L]
    {s t f : ℕ} [NeZero f]
    (h : Lazy.History Key U a)
    (seed : Lazy.Secret.Batch Key Y U s J) (tail : Lazy.Secret.Tail Key Y V U t)
    (c : Lazy.Circuit Key State V B Z U n m q) (wire : ∀ b, Lazy.Wiring c b)
    (decode : Fin f ≃ L) (cells : ℕ) (finish : List (Option L) → PMF V)
    (expand : experiment (fun w => tail.result (seed.emit w) h.base) =
      experiment (Lazy.execute h c))
    (program : ((uniformOfFintype B).bind fun b =>
        experiment (Lazy.programmed h (c.publicView (c.observe b)))) =
      rows (draws decode U 256) finish cells []) :
    Close (experiment fun w => tail.result (seed.emit (Lazy.Secret.answers h seed w).1)
        (Lazy.Secret.extended h seed w))
      (rows ((uniformOfFintype L).map some) finish cells [])
      ((((s*s + Fintype.card J * (1+(a+t)) : ℕ) : ℝ) / U +
        ((n*n + m*(a+q) : ℕ) : ℝ) / U) + cells * rejected U f ^ 256) := by
  have secret := Lazy.Secret.one h seed tail
  have oracle := programmed_mixture h c wire
  rw [expand] at secret
  rw [program] at oracle
  exact (secret.trans oracle).trans (sampler_bound decode finish cells [])

#print axioms programmed_distance
#print axioms programmed_mixture
#print axioms oracle_and_sampler
end StarkGen.Zk.Prefix
