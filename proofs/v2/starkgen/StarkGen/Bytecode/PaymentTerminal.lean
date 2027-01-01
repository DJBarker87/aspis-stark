import StarkGen.Bytecode.PaymentLanes
import StarkGen.Bytecode.Total

open Polynomial Finset
open scoped Classical
namespace StarkGen.Bytecode.Payment
noncomputable section
variable {B E K I₂ : Type} [Field B] [Field E] [Field K]
local notation "pay" => payment_description
local notation "c" => cfgOf payment_description

def claims (a : Fin 4 → Fin 30 → E) (o j : ℕ) :=
  if h : o < 3 ∧ j < 30 then a ⟨o, by omega⟩ ⟨j,h.2⟩ else 0

private theorem eq_weight (pub : ℕ → E) (bit : ℕ → Bool) (ξ : E)
    (z : IOP.Challenges E) (θ : E) (y : Fin 10 → E) (μ η : E) (x : Fin 10 → E)
    (cl : ℕ → ℕ → E) :
    eqZeta pay (termEnv pub bit ξ 10 (chOf 10 z θ y μ η) x cl) =
      ∏ i, ((1-y i)*(1-x i)+y i*x i) := by
  rw [eqZeta]
  change (∏ j ∈ range 10, _) = _
  rw [← Fin.prod_univ_eq_prod_range]
  apply prod_congr rfl
  intro j _
  have hz : payment_description.protocol.zc = 5 := rfl
  simp only [termEnv,hz,zeta_ch,j.isLt,dite_true]
  ring

private theorem helper_factor (u v a μ : E) :
    u * μ + (1-a)*u*μ^2 + v*μ^3 + (1-a)*v*μ^4 =
      (μ + μ^2*(1-a))*(u + μ^2*v) := by ring

variable (pub : ℕ → E) (bit : ℕ → Bool) (ξ : E) (D : IOP.Geometry c I₂ B E K)
  (zk : ZkWeights c E K)

/-- The factorization of P7/Air.terminalAt with the payment bytecode's
lane vector and active-row selector. -/
def terminalAt (z : IOP.Challenges E) (θ : E) (y : Fin 10 → E) (μ η : E)
    (x : Fin 10 → E) (a : Fin 4 → Fin 30 → E) :=
  let env := termEnv pub bit ξ 10 (chOf 10 z θ y μ η) x (claims a)
  let eq := ∏ i, ((1-y i)*(1-x i)+y i*x i)
  let comp := (ofFn 33 (fun i => (lanes env).getD i.val 0)).eval θ
  a 3 29 + η * (eq * comp + (μ + μ^2*(1-active env))*(a 0 27 + μ^2*a 0 28))

theorem terminal_eq (reg : Registered pay) (scope : Scope pay) :
    (airOf pay pub bit ξ D zk).terminal = terminalAt pub bit ξ := by
  funext z θ y μ η x a
  change Fin 4 → Fin 30 → E at a
  let e := termEnv pub bit ξ 10 (chOf 10 z θ y μ η) x (claims a)
  have h : (lanes e).length = 33 := by
    rw [← payment_lanes e reg,lane_count reg.1]; rfl
  have hθ : e.ch 4 = θ := rfl
  have hμ : e.ch 15 = μ := mu_ch z θ y μ η
  have eq := eq_weight pub bit ξ z θ y μ η x (claims a)
  change eqZeta pay e = _ at eq
  change a 3 29 + η * result pay e = _
  rw [payment_result e reg scope,hθ,hμ,eq,combine_eval θ _ h,helper_factor]
  rfl

#print axioms terminal_eq
end
end StarkGen.Bytecode.Payment
