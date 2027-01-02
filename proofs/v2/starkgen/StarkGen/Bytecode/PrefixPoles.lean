import StarkGen.Bytecode.PrefixIdeal
import ZK.Composition

/-! The helper exception is charged before any filtering by the guard. -/
noncomputable section
namespace StarkGen.Zk.Prefix
open Bytecode V2.ZK Finset Polynomial
open V2.Sound (M F)
open scoped Classical V2.Sound.Concrete
variable {d : Description} {Ω V : Type} [Fintype Ω]
local notation "cfg" => cfgOf d

abbrev SiteIndex (c : Config) := Option (Fin c.links × Bool)

def target {c : Config} (L : IOP.Links c F) (lam : F) : SiteIndex c → F
  | none => 0
  | some (i,b) => (if b then L.src i else L.dst i).eval lam

theorem no_hit {c : Config} (L : IOP.Links c F) (x y : F)
    (h : ∀ i, y ≠ target L x i) : (L.guard x).eval y ≠ 0 := by
  rw [IOP.Links.guard,eval_mul,eval_X,eval_prod]
  refine mul_ne_zero (h none) (prod_ne_zero_iff.mpr fun i _ => ?_)
  rw [IOP.Links.factor,eval_mul,eval_sub,eval_X,eval_C,eval_sub,eval_X,eval_C]
  exact mul_ne_zero (sub_ne_zero.mpr (h (some (i,true)))) (sub_ne_zero.mpr (h (some (i,false))))

def atomLaw (law : PMF Ω) (coins : Ω → IOP.Challenges F) (ρ : ℝ) :=
  ∀ (j : Fin 2) (g : F → F),
    (avg law fun x => let z := repCoin (coins x) j.val
                      if z.2 = g z.1 then 1 else 0) ≤ ρ

variable {I K : Type} [Field K]
theorem one_ideal (reg : Registered d) (sc : Scope d) (hm : d.masked = true)
    (input : ℕ → F) (bit : ℕ → Bool) (ξ : F) (D : IOP.Geometry cfg I M F K)
    (plan : Plan d) (w : IOP.Witness cfg M)
    (hw : IOP.Valid cfg (relOf d input bit ξ D (verifierZk d)) w)
    (law : PMF Ω) (frame : Ω → Option (Frame d)) (post : Ω → Outcome d → PMF V)
    (pole : Ω → PMF V) (coins : Ω → IOP.Challenges F) (ρ : ℝ)
    (agree : ∀ x s, frame x = some s → s.z.copy = coins x)
    (atoms : atomLaw law coins ρ) :
    Close (law.bind fun x =>
        if good bit D plan w (frame x) then
          (external reg input bit ξ D plan w (frame x)).bind (post x)
        else pole x)
      (law.bind fun x => (ideal reg input bit ξ (frame x)).bind (post x))
      (2 * (2 * ((cfg).links : ℝ) + 1) * ρ) := by
  let L := layoutOf d bit (IOP.liftTrace cfg D w)
  let bad := fun i : Fin 2 × SiteIndex cfg => fun x =>
    let z := repCoin (coins x) i.1.val
    z.2 = target L z.1 i.2
  refine (V2.ZK.union law _ _ bad ?_ (fun _ => ρ)
    (fun i => atoms i.1 (fun x => target L x i.2))).mono ?_
  · intro x h
    have pass : good bit D plan w (frame x) := by
      cases e : frame x with
      | none => trivial
      | some s =>
        cases plan with
        | empty => trivial
        | table u =>
          change noPoles d bit (IOP.liftTrace cfg D w) s.z.copy
          rw [agree x s e]
          intro j
          exact no_hit L _ _ (fun i => h (j,i))
    rw [ite_eq_left pass,ideal_eq reg input bit ξ D plan w sc hm hw _ pass]
  · simp [SiteIndex,mul_comm]

#print axioms no_hit
#print axioms one_ideal
end StarkGen.Zk.Prefix
