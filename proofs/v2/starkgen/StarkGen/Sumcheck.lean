import Sound.Semantic
import StarkGen.Config

/-!
# Layer 1: masked sumcheck rounds and the terminal evaluation, for any configuration

Model theorems. The probability statements bound the chance that a false
sumcheck claim survives `n` rounds of degree `d` against `L` candidate
partial-sum tables; the deterministic statements say that, outside that event,
the sent and true chains start from the same claim, and that a multilinear
table whose contraction at the random point vanishes is zero on every Boolean
row unless one of the `n` equality tests cancels. They generalise
`V2.Sound.masked_rounds`, `wrong_claim`, `rounds_bound`, `locate`,
`IOP.masked_total` and `IOP.uncontract` from `n = 10`, `d = 27`, `L = 469`.
-/

open Polynomial Finset
open scoped Classical
open V2.Sound V2.Sound.IOP

noncomputable section
namespace StarkGen

variable {Ω K I : Type} [Fintype Ω]

section Probability
variable [Field K]

/-- `n` masked rounds of degree at most `d` against `L` true round polynomials:
a nonzero difference with unequal Boolean sums vanishes at the fresh challenge
with probability at most `n·d·L·a`. -/
theorem masked_rounds [Nonempty Ω] [Fintype I] {n d L : ℕ} (past : Fin n → Ω → I)
    (draw : Fin n → Ω → K) {a : ℚ} (ha : 0 ≤ a)
    (law : ∀ r, Fresh (past r) (draw r) a)
    (sent : Fin n → I → K[X]) (truth : Fin n → Fin L → I → K[X])
    (deg : ∀ r j i, (sent r i - truth r j i).natDegree ≤ d)
    (E : Finset Ω) (hit : ∀ w ∈ E, ∃ r j,
      let f := sent r (past r w) - truth r j (past r w)
      f.eval 0 + f.eval 1 ≠ 0 ∧ f.eval (draw r w) = 0) :
    prob E ≤ n * d * L * a := by
  let f := fun (u : Fin n × Fin L) i => sent u.1 i - truth u.1 u.2 i
  let bad := fun u i => (f u i).roots.toFinset
  let D : Fin n × Fin L → Finset Ω := fun u => {w | draw u.1 w ∈ bad u (past u.1 w)}
  have b (u : Fin n × Fin L) : prob (D u) ≤ (d : ℕ) * a :=
    adaptive ha (law u.1) (bad u) (fun i =>
      (Multiset.toFinset_card_le _).trans ((card_roots' _).trans (deg _ _ i)))
      (fun _ hw => (mem_filter.mp hw).2)
  have h : prob E ≤ (univ : Finset (Fin n × Fin L)).card * ((d : ℕ) * a) := by
    apply charge univ D _ (fun i _ => b i)
    intro w hw
    obtain ⟨r, j, hne, hz⟩ := hit w hw
    have hn : f (r,j) (past r w) ≠ 0 := by
      intro he
      change (f (r,j) (past r w)).eval 0 + (f (r,j) (past r w)).eval 1 ≠ 0 at hne
      simp [he] at hne
    exact ⟨(r,j), mem_univ _, mem_filter.mpr ⟨mem_univ _,
      Multiset.mem_toFinset.mpr ((mem_roots hn).mpr hz)⟩⟩
  simp only [card_univ, Fintype.card_prod, Fintype.card_fin, Nat.cast_mul] at h
  exact h.trans_eq (by ring)

/-- The round event written with the incoming claim, with separate degree
bounds on the sent and true polynomials and a list of at most `L` tables. -/
theorem wrong_claim [Nonempty Ω] [Fintype I] {n d L l : ℕ} (cap : l ≤ L)
    (past : Fin n → Ω → I) (draw : Fin n → Ω → K) {a : ℚ} (ha : 0 ≤ a)
    (law : ∀ r, Fresh (past r) (draw r) a)
    (sent : Fin n → I → K[X]) (truth : Fin n → Fin l → I → K[X])
    (ds : ∀ r i, (sent r i).natDegree ≤ d)
    (dt : ∀ r j i, (truth r j i).natDegree ≤ d)
    (E : Finset Ω) (hit : ∀ w ∈ E, ∃ r j, ∃ claim : K,
      let u := sent r (past r w)
      let v := truth r j (past r w)
      u.eval 0 + u.eval 1 = claim ∧ v.eval 0 + v.eval 1 ≠ claim ∧
        u.eval (draw r w) = v.eval (draw r w)) :
    prob E ≤ n * d * L * a := by
  have degree := fun r j i => (natDegree_sub_le _ _).trans (max_le (ds r i) (dt r j i))
  apply le_trans (masked_rounds past draw ha law sent truth degree E ?_)
  · exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (by exact_mod_cast cap) (by positivity)) ha
  intro w hw
  obtain ⟨r,j,claim,hs,ht,he⟩ := hit w hw
  refine ⟨r,j,?_,?_⟩
  · rw [eval_sub, eval_sub, sub_add_sub_comm, hs]
    exact sub_ne_zero.mpr ht.symm
  · rw [eval_sub, he, sub_self]

/-- Prover and true round polynomials for `n` rounds, `L` candidates and degree
`d`, each a function of the earlier round challenges. -/
structure Rounds (K : Type) [Field K] (n L d : ℕ) where
  sent : Fin n → (Fin n → K) → {f : K[X] // f.natDegree ≤ d}
  truth : Fin n → Fin L → (Fin n → K) → {f : K[X] // f.natDegree ≤ d}

variable {n L d : ℕ}

def wrong (t : Rounds K n L d) (w : Fin n → K) :=
  ∃ i j, let s := (t.sent i (prefixAt i w)).val
         let v := (t.truth i j (prefixAt i w)).val
         s.eval 0 + s.eval 1 ≠ v.eval 0 + v.eval 1 ∧ s.eval (w i) = v.eval (w i)

theorem rounds_bound [Fintype K] (t : Rounds K n L d) {a : ℚ} (ha : 0 ≤ a)
    (h : 1 / (Fintype.card K : ℚ) ≤ a) :
    prob (event (wrong t)) ≤ n * d * L * a := by
  apply wrong_claim (le_refl L) prefixAt (fun i w => w i) ha
    (fun i => prefix_fresh i id Function.injective_id h)
    (fun i s => (t.sent i s).val) (fun i j s => (t.truth i j s).val)
    (fun i s => (t.sent i s).property) (fun i j s => (t.truth i j s).property)
  intro w hw
  obtain ⟨i,j,ne,he⟩ := occurs.mp hw
  exact ⟨i,j,_,rfl,ne.symm,he⟩

/-- The masked-round charge of the configuration. -/
theorem masked_charge [Fintype K] (cfg : Config) (t : Rounds K cfg.n cfg.L cfg.dR)
    (ha : 0 ≤ cfg.a) (h : 1 / (Fintype.card K : ℚ) ≤ cfg.a) :
    prob (event (wrong t)) ≤ cfg.rowCost .masked :=
  rounds_bound t ha h

/-- The equality charge: `n` successive linear tests against `L` tables. -/
theorem equality_charge {A : Type} [Fintype A] [Nonempty A] [Fintype K] (cfg : Config)
    (z : A → K) (inj : Function.Injective z) (ha : 0 ≤ cfg.a)
    (h : 1 / (Fintype.card A : ℚ) ≤ cfg.a) (t : Sequence A K cfg.n cfg.L 1) :
    prob (event (erased z t)) ≤ cfg.rowCost .equality := by
  refine (sequence_bound z inj ha h t).trans_eq ?_
  simp only [Config.rowCost, Nat.cast_one, mul_one]

end Probability

section Deterministic
variable [Field K] {n L d : ℕ}

def mismatch (t : Rounds K (n+1) L d) (w : Fin (n+1) → K) (j : Fin L) (i : Fin (n+1)) :=
  let s := (t.sent i (prefixAt i w)).val
  let v := (t.truth i j (prefixAt i w)).val
  s.eval 0 + s.eval 1 ≠ v.eval 0 + v.eval 1

def equalAt (t : Rounds K (n+1) L d) (w : Fin (n+1) → K) (j : Fin L) (i : Fin (n+1)) :=
  (t.sent i (prefixAt i w)).val.eval (w i) = (t.truth i j (prefixAt i w)).val.eval (w i)

/-- An unequal start propagates through unequal outputs to an equal final
evaluation. -/
def falseSum (t : Rounds K (n+1) L d) (w : Fin (n+1) → K) :=
  ∃ j, mismatch t w j 0 ∧
    (∀ i : Fin n, ¬ equalAt t w j i.castSucc → mismatch t w j i.succ) ∧
    equalAt t w j (Fin.last n)

theorem locate (t : Rounds K (n+1) L d) (w : Fin (n+1) → K) (bad : falseSum t w) :
    wrong t w := by
  obtain ⟨j,start,step,finish⟩ := bad
  by_contra h
  have all (i : Fin (n+1)) : mismatch t w j i := by
    induction i using Fin.induction with
    | zero => exact start
    | succ i ih => exact step i fun eq => h ⟨_,j,ih,eq⟩
  exact h ⟨_,j,all _,finish⟩

/-- Outside `falseSum`, a sent chain and a true chain with the same terminal
value start from the same claim. -/
theorem masked_total {s : Rounds K (n+1) L d} {r : Fin (n+1) → K} {j : Fin L} {x y z : K}
    (safe : ¬ falseSum s r)
    (sent : Chain (fun i => (s.sent i (prefixAt i r)).val) r x z)
    (truth : Chain (fun i => (s.truth i j (prefixAt i r)).val) r y z) : y = x := by
  by_contra ne
  apply safe
  refine ⟨j,fun h => ne (truth.first.symm.trans (h.symm.trans sent.first)),?_,
    sent.last.trans truth.last.symm⟩
  exact fun i hn h => hn ((sent.step i).symm.trans (h.trans (truth.step i)))

/-- Eliminate the Boolean coordinates in increasing order; step `k+1`
replaces both entries of each pair by their affine interpolation at `r k`. -/
def contract (r : Fin n → K) (f : (Fin n → Bool) → K) : ℕ → (Fin n → Bool) → K
  | 0 => f
  | k+1 => fun x => if h : k < n then
      let j : Fin n := ⟨k,h⟩
      let a := contract r f k (Function.update x j false)
      let b := contract r f k (Function.update x j true)
      a + (b - a) * r j
    else 0

theorem tail_eq (r : Fin n → K) (f : (Fin n → Bool) → K) (k : ℕ) (x y : Fin n → Bool)
    (h : ∀ j : Fin n, k ≤ j.val → x j = y j) : contract r f k x = contract r f k y := by
  induction k generalizing x y with
  | zero => rw [show x = y from funext fun j => h j (Nat.zero_le _)]
  | succ k ih =>
    simp only [contract]
    split
    · rename_i hk
      have e (b : Bool) : contract r f k (Function.update x ⟨k,hk⟩ b) =
          contract r f k (Function.update y ⟨k,hk⟩ b) := by
        apply ih
        intro j hj
        by_cases he : j = ⟨k,hk⟩
        · rw [he,Function.update_self,Function.update_self]
        rw [Function.update_of_ne he,Function.update_of_ne he]
        exact h j (Nat.lt_of_le_of_ne hj (fun e => he (Fin.ext e.symm)))
      rw [e,e]
    · rfl

/-- The linear polynomial tested at coordinate `i`. -/
def erasePoly (r : Fin n → K) (f : (Fin n → Bool) → K) (i : Fin n) (x : Fin n → Bool) :=
  let a := contract r f i.val (Function.update x i false)
  let b := contract r f i.val (Function.update x i true)
  C a + C (b-a) * X

/-- If the full contraction at the random point vanishes and none of the `n`
equality tests cancels a nonzero registered polynomial, the table vanishes on
every Boolean row. -/
theorem uncontract [Fintype K] {r : Fin n → K} {f : (Fin n → Bool) → K}
    {s : Sequence K K n L 1}
    (safe : ¬ erased id s r) (test : ∀ i, ChecksRow (s i (prefixAt i r)) (erasePoly r f i))
    (hz : contract r f n (fun _ => false) = 0) : ∀ i, f i = 0 := by
  have back (k : ℕ) (hk : k ≤ n) (zero : ∀ x, contract r f k x = 0) : ∀ i, f i = 0 := by
    induction k with
    | zero => exact zero
    | succ k ih =>
      let j : Fin n := ⟨k,hk⟩
      have step (x : Fin n → Bool) : (erasePoly r f j x).eval (r j) = 0 := by
        have h := zero x
        simp only [contract, show k < n from hk, ↓reduceDIte] at h
        simp only [erasePoly,eval_add,eval_C,eval_mul,eval_X]
        exact h
      have eq := allZero (x := r j) (fun bad => safe ⟨j,bad⟩) (test j) step
      apply ih (by omega)
      intro x
      have h := linear_pair _ _ (eq x)
      have a := h.1
      have b := (sub_eq_zero.mp h.2).trans a
      cases hx : x j with
      | false => simpa only [← hx,Function.update_eq_self] using a
      | true => simpa only [← hx,Function.update_eq_self] using b
  exact back n le_rfl fun x => (tail_eq r f n x _ fun j hj => by omega).trans hz

end Deterministic

#print axioms masked_rounds
#print axioms wrong_claim
#print axioms rounds_bound
#print axioms masked_charge
#print axioms equality_charge
#print axioms locate
#print axioms masked_total
#print axioms uncontract

end StarkGen
