import StarkGen.Sumcheck

/-!
# Layer 1 at the V2 configuration

Each theorem below has exactly the statement of the corresponding V2 theorem
in `Sound/Rounds.lean`, `Sound/Trials.lean` or `Sound/Semantic.lean` and is
proved from the parametric theorem of `StarkGen/Sumcheck.lean` without using
the V2 proof. The `example`s check, against the compiled V2 modules, that the
two statements are the same type.
-/

open Polynomial Finset
open scoped Classical
open V2.Sound V2.Sound.IOP

noncomputable section
namespace StarkGen.V2

section RoundsFile
variable {Ω K I : Type} [Fintype Ω]
variable [Field K]

theorem masked_rounds [Nonempty Ω] [Fintype I] {L : ℕ} (past : Fin 10 → Ω → I)
    (draw : Fin 10 → Ω → K) {a : ℚ} (ha : 0 ≤ a)
    (law : ∀ r, Fresh (past r) (draw r) a)
    (sent : Fin 10 → I → K[X]) (truth : Fin 10 → Fin L → I → K[X])
    (deg : ∀ r j i, (sent r i - truth r j i).natDegree ≤ 27)
    (E : Finset Ω) (hit : ∀ w ∈ E, ∃ r j,
      let f := sent r (past r w) - truth r j (past r w)
      f.eval 0 + f.eval 1 ≠ 0 ∧ f.eval (draw r w) = 0) :
    prob E ≤ 270 * L * a :=
  (StarkGen.masked_rounds past draw ha law sent truth deg E hit).trans_eq (by push_cast; ring)

theorem wrong_claim [Nonempty Ω] [Fintype I] {L : ℕ} (cap : L ≤ 469)
    (past : Fin 10 → Ω → I) (draw : Fin 10 → Ω → K) {a : ℚ} (ha : 0 ≤ a)
    (law : ∀ r, Fresh (past r) (draw r) a)
    (sent : Fin 10 → I → K[X]) (truth : Fin 10 → Fin L → I → K[X])
    (ds : ∀ r i, (sent r i).natDegree ≤ 27)
    (dt : ∀ r j i, (truth r j i).natDegree ≤ 27)
    (E : Finset Ω) (hit : ∀ w ∈ E, ∃ r j, ∃ claim : K,
      let u := sent r (past r w)
      let v := truth r j (past r w)
      u.eval 0 + u.eval 1 = claim ∧ v.eval 0 + v.eval 1 ≠ claim ∧
        u.eval (draw r w) = v.eval (draw r w)) :
    prob E ≤ 270 * 469 * a :=
  (StarkGen.wrong_claim (d := 27) cap past draw ha law sent truth ds dt E hit).trans_eq
    (by push_cast; ring)

end RoundsFile

example : type_of% @V2.Sound.masked_rounds = type_of% @masked_rounds := rfl
example : type_of% @V2.Sound.wrong_claim = type_of% @wrong_claim := rfl

section TrialsFile
variable {K : Type} [Field K]

/-- The V2 round tables are the parametric tables at `n = 10`, `L = 469`, `d = 27`. -/
def ofV2 (t : V2.Sound.Rounds K) : StarkGen.Rounds K 10 469 27 := ⟨t.sent, t.truth⟩

theorem rounds_bound [Fintype K] (t : V2.Sound.Rounds K) (h : 1 / (Fintype.card K : ℚ) ≤ atom) :
    prob (event (V2.Sound.wrong t)) ≤ 270 * 469 * atom :=
  (StarkGen.rounds_bound (ofV2 t) atom_nonneg h).trans_eq (by push_cast; ring)

theorem locate (t : V2.Sound.Rounds K) (w : Fin 10 → K) (bad : V2.Sound.falseSum t w) :
    V2.Sound.wrong t w :=
  StarkGen.locate (n := 9) (ofV2 t) w bad

/-- The masked charge of the V2 configuration is the V2 row cost. -/
theorem masked_charge [Fintype K] (t : V2.Sound.Rounds K) (h : 1 / (Fintype.card K : ℚ) ≤ atom) :
    prob (event (V2.Sound.wrong t)) ≤ cost .masked :=
  (StarkGen.masked_charge v2 (ofV2 t) atom_nonneg h).trans_eq (v2_rowCost .masked)

end TrialsFile

example : type_of% @V2.Sound.rounds_bound = type_of% @rounds_bound := rfl
example : type_of% @V2.Sound.locate = type_of% @locate := rfl

section SemanticFile
variable {E : Type} [Field E]

theorem masked_total {s : V2.Sound.Rounds E} {r : Fin 10 → E} {j : Fin 469} {x y z : E}
    (safe : ¬ V2.Sound.falseSum s r)
    (sent : Chain (fun i => (s.sent i (prefixAt i r)).val) r x z)
    (truth : Chain (fun i => (s.truth i j (prefixAt i r)).val) r y z) : y = x :=
  StarkGen.masked_total (n := 9) (s := ofV2 s) safe sent truth

/-- The parametric contraction at `n = 10` is the V2 contraction. -/
theorem contract_eq (r : Fin 10 → E) (f : Bits → E) (k : ℕ) :
    StarkGen.contract r f k = IOP.contract r f k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    funext x
    simp only [StarkGen.contract, IOP.contract, ih]

theorem erasePoly_eq (r : Fin 10 → E) (f : Bits → E) (i : Fin 10) :
    StarkGen.erasePoly r f i = IOP.erasePoly r f i := by
  funext x
  simp only [StarkGen.erasePoly, IOP.erasePoly, contract_eq]

theorem uncontract [Fintype E] {r : Fin 10 → E} {f : Bits → E} {s : Sequence E E 10 469 1}
    (safe : ¬ erased id s r) (test : ∀ i, ChecksRow (s i (prefixAt i r)) (IOP.erasePoly r f i))
    (hz : IOP.contract r f 10 (fun _ => false) = 0) : ∀ i, f i = 0 :=
  StarkGen.uncontract safe (fun i => (erasePoly_eq r f i).symm ▸ test i)
    ((contract_eq r f 10).symm ▸ hz)

end SemanticFile

example : type_of% @V2.Sound.IOP.masked_total = type_of% @masked_total := rfl
example : type_of% @V2.Sound.IOP.uncontract = type_of% @uncontract := rfl

#print axioms masked_rounds
#print axioms wrong_claim
#print axioms rounds_bound
#print axioms locate
#print axioms masked_charge
#print axioms masked_total
#print axioms uncontract

end StarkGen.V2
