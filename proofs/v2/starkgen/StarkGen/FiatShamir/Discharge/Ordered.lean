import StarkGen.FiatShamir.Discharge.Acceptance
import StarkGen.Bytecode.Fibonacci

/-! The query set and the order of its first occurrences play different
roles. The query test needs the set. Evaluation at rho needs the order. -/
open Polynomial Finset V2.Sound
open V2.Sound.IOP (Recorded keep unpack dot collect linear_pair)
open scoped Classical V2.Sound.Concrete
open StarkGen.Bytecode

noncomputable section
namespace StarkGen.FiatShamir.Discharge

variable {K I J : Type} [Field K] {n : ℕ}

open V2.Sound.IOP.Sequential (running sent restored) in
/-- The same reconstruction supplies the general chain for semantic and
certificate rounds, including the empty case. -/
theorem sent_chain {d : ℕ} (a : Fin n → V2.Sound.IOP.Short K (d+1))
    (r : Fin n → K) (u : K) :
    StarkGen.IOP.ChainN (fun j => (sent a r u j).val) r u (running a r u n) := by
  constructor
  · intro h
    subst n
    rfl
  · intro h
    exact restored _ _
  · intro i h
    rw [sent, restored]
    change running a r u (i+1) = _
    rw [running, dite_eq_left (show i < n by omega)]
    rfl
  · intro h
    cases n with
    | zero => omega
    | succ m =>
      rw [running, dite_eq_left (Nat.lt_succ_self _)]
      rfl

def orderedResidual (ord : Fin n → I) (v : I → K) : K[X] := ofFn n (v ∘ ord)

theorem eval_ordered (ord : Fin n → I) (v : I → K) (rho : K) :
    (orderedResidual ord v).eval rho = ∑ j, v (ord j) * rho^j.val := by
  simp only [orderedResidual, ofFn_eq_sum_monomial, eval_finsetSum, eval_monomial,
    Function.comp_apply]

theorem ordered_weighted [Fintype J] (ord : Fin n → I) (v : I → K) (u : J → K)
    (weights : I → J → K) (rho : K) :
    (orderedResidual ord (fun i => v i - dot u (weights i))).eval rho =
      (orderedResidual ord v).eval rho -
        dot u (fun j => (orderedResidual ord (fun i => weights i j)).eval rho) := by
  have eq : orderedResidual ord (fun i => v i - dot u (weights i)) =
      orderedResidual ord v - ofFn n (fun i => dot u (weights (ord i))) := by
    unfold orderedResidual
    rw [← map_sub]
    rfl
  rw [eq, eval_sub, collect]
  rfl

/-- The two residuals use the same rho. Both must be recorded before rho. -/
theorem ordered_checks (ord : Fin n → I) (a b : I → K) (rho : K)
    (tests : Polys K 2 (n-1)) (safe : ¬ cancel tests rho)
    (ha : Recorded tests (orderedResidual ord a)) (hb : Recorded tests (orderedResidual ord b))
    (left : ∑ j, a (ord j)*rho^j.val = 0) (right : ∑ j, b (ord j)*rho^j.val = 0) :
    ∀ j, a (ord j) = 0 ∧ b (ord j) = 0 := by
  rw [← eval_ordered] at left right
  exact fun j => ⟨unpack (keep safe ha left) j, unpack (keep safe hb right) j⟩

/-- After the final sumcheck, split the two claims at the final-batch stage. -/
theorem split_final (x y u v lam : K) (test : Polys K 1 1)
    (safe : ¬ cancel test lam) (reg : Recorded test (C (x-u) + C (y-v)*X))
    (eq : x+y*lam = u+v*lam) : x = u ∧ y = v := by
  have hz : (C (x-u) + C (y-v)*X).eval lam = 0 := by
    rw [eval_add, eval_mul, eval_X, eval_C, eval_C]
    linear_combination eq
  have h := linear_pair _ _ (keep safe reg hz)
  exact ⟨sub_eq_zero.mp h.1, sub_eq_zero.mp h.2⟩

/-- Two enumerations of the very same sample can give different checks.
At rho = 0, only the first entry contributes. -/
theorem order_matters (hn : 2 ≤ n) (ord : Fin n → I) (inj : Function.Injective ord) :
    ∃ (other : Fin n → I) (v : I → K), Set.range other = Set.range ord ∧
      Function.Injective other ∧ (orderedResidual other v).eval 0 = 0 ∧
      (orderedResidual ord v).eval 0 ≠ 0 := by
  let a : Fin n := ⟨0, by omega⟩
  let b : Fin n := ⟨1, by omega⟩
  let swap := Equiv.swap a b
  let v := fun i => if i = ord a then (1 : K) else 0
  have first (f : Fin n → I) : (orderedResidual f v).eval 0 = v (f a) := by
    rw [orderedResidual, ← coeff_zero_eq_eval_zero,
      ofFn_coeff_eq_val_of_lt _ (show 0 < n by omega)]
    rfl
  refine ⟨ord ∘ swap, v, ?_, inj.comp swap.injective, ?_, ?_⟩
  · ext y
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨swap i, rfl⟩
    · rintro ⟨i, rfl⟩
      exact ⟨swap.symm i, by simp⟩
  · rw [first, Function.comp_apply, show swap a = b from Equiv.swap_apply_left a b]
    exact ite_eq_right (inj.ne (by simp [a,b]))
  · rw [first]
    simp [v]

theorem fib_order (I₂ : Type) [Fintype I₂] (q : OrderedSample (cfgOf (Fibonacci.vector 10 13 21)) I₂) :
    let cfg := cfgOf (Fibonacci.vector 10 13 21)
    let ord := fun j => (StarkGen.IOP.order cfg q j).val
    Registered (Fibonacci.vector 10 13 21) ∧ Scope (Fibonacci.vector 10 13 21) ∧
      ∃ (other : Fin cfg.q → StarkGen.IOP.Line₁ I₂) (v : StarkGen.IOP.Line₁ I₂ → G),
        Set.range other = Set.range ord ∧ Function.Injective other ∧
        (orderedResidual other v).eval 0 = 0 ∧ (orderedResidual ord v).eval 0 ≠ 0 := by
  refine ⟨Fibonacci.registered_10_13.1, Fibonacci.registered_10_13.2, ?_⟩
  apply order_matters (show 2 ≤ 21 by decide)
  exact fun i j h => (StarkGen.IOP.order _ q).injective (Subtype.ext h)

#print axioms sent_chain
#print axioms eval_ordered
#print axioms ordered_weighted
#print axioms ordered_checks
#print axioms split_final
#print axioms order_matters
#print axioms fib_order

end StarkGen.FiatShamir.Discharge
