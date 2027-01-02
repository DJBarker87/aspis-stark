import StarkGen.Bytecode.GuardMinors
import StarkGen.Bytecode.SeededCoins

/-! Root budgets for the implicit half with identity digit order and
two ordinary openings. The fixed columns are listed in NOTES.md. -/
noncomputable section
namespace StarkGen.Zk.Prefix.Minors
open Bytecode Finset
open V2.Sound (M F prob)
open scoped Classical V2.Sound.Concrete

/-- With i higher nodes removed, the largest remaining base and spare
indices divided by four are 133+q-i and q-i respectively. -/
def nodeDegree (q i : ℕ) := 4 * ((133+q-i) + (q-i))

theorem node_total (q : ℕ) :
    ∑ i ∈ range q, nodeDegree q i = 4*q*(134+q) := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [sum_range_succ',show (fun i => nodeDegree (q+1) (i+1)) = nodeDegree q from
      funext fun i => by unfold nodeDegree; omega,ih]
    simp only [nodeDegree,Nat.sub_zero]
    ring

/-- The multiplier determinant adds two to the coordinate degree. -/
def fieldDegree (d : ℕ) := 6 * 2 * 55 + 5 * d + 26 * 2 * 1024 + 2

def cost (d q l : ℕ) : ℚ :=
  fieldDegree d / (2147483644 : ℚ) + (4*q*(134+q) : ℕ) / ((l-q+1 : ℕ) : ℚ)

/-- Comparing two reduced digests costs at most two upper weights
against two lower weights. Two excluded coordinate fibres are allowed. -/
theorem weight_ratio :
    let u := V2.Sound.RO.radix / Seeded.orderF
    2147483644 * (u+1)^2 ≤ 2147483645 * u^2 := by decide

theorem prices :
    cost 12 21 2097152 < 62337 / 10000000 ∧
    cost 27 21 2097152 < 62337 / 10000000 ∧
    cost 27 19 4194304 < 27976 / 10000000 := by
  norm_num [cost,fieldDegree]

variable {Ω : Type} [Fintype Ω] [Nonempty Ω] {d : Description}
    (reg : Registered d) (s : Selection d) (v : Ω → Draw (cfgOf d) M F) (clear : Ω → F)

theorem demo (degree : ℕ) (demo : degree = 12 ∨ degree = 27) {c : ℚ}
    (cert : Descent Ω (fun x => clear x * product reg s (v x)) c)
    (budget : c ≤ cost degree 21 2097152) :
    prob (univ.filter fun x => ¬columnGuard reg (v x)) < 62337 / 10000000 := by
  apply lt_of_le_of_lt ((failure reg s v clear cert).trans budget)
  rcases demo with rfl|rfl
  · exact prices.1
  · exact prices.2.1

theorem allowlist {c : ℚ}
    (cert : Descent Ω (fun x => clear x * product reg s (v x)) c)
    (budget : c ≤ cost 27 19 4194304) :
    prob (univ.filter fun x => ¬columnGuard reg (v x)) < 27976 / 10000000 :=
  ((failure reg s v clear cert).trans budget).trans_lt prices.2.2

#print axioms node_total
#print axioms weight_ratio
#print axioms prices
#print axioms demo
#print axioms allowlist
end StarkGen.Zk.Prefix.Minors
