import StarkGen.Bytecode.PrefixView

/-! Construct the model prover's offsets from the degree theorem.
An arbitrary polynomial witness of the bounded slice suffices. -/
noncomputable section
namespace StarkGen.Zk.Prefix
open Polynomial Finset Bytecode
open scoped Classical
variable {F : Type} [Field F] {n k : ℕ}

def Interpolates (k : ℕ) (f : F → F) (v : Fin k → F) : Prop :=
  ∃ a : F, ∀ y, f y = a + ∑ j, v j * y^(j.val+1)

theorem exists_coeff {f : F → F} (h : Slice k f) : ∃ v, Interpolates k f v := by
  obtain ⟨p,hp,ep⟩ := h
  refine ⟨fun j => p.coeff (j.val+1),p.coeff 0,?_⟩
  intro y
  rw [← ep,p.eval_eq_sum_range' (Nat.lt_succ_of_le hp),sum_range_succ',
    Fin.sum_univ_eq_sum_range (fun i => p.coeff (i+1)*y^(i+1)),pow_zero,mul_one,add_comm]

def positive (k : ℕ) (f : F → F) : Fin k → F :=
  if h : Slice k f then Classical.choose (exists_coeff h) else 0

theorem slice_degree (f : (Fin n → F) → F) (x : Fin n → F) (i : Fin n)
    (deg : ∀ r, Slice k (fun y => f (Function.update r i y))) :
    Slice k (slice f x i) := by
  let r := fun (b : Fin n → Bool) (j : Fin n) =>
    if j.val < i.val+1 then x j else boolPt b j
  have arg (b : Fin n → Bool) (y : F) :
      Function.update (r b) i y =
      fun j => if j.val < i.val+1 then Function.update x i y j else boolPt b j := by
    funext j
    by_cases h : j = i
    · subst j; simp
    · simp [Function.update_of_ne h,r]
  choose p hp ep using fun b => deg (r b)
  refine ⟨C ((2^(i.val+1):F)⁻¹) * ∑ b, p b,
    (natDegree_C_mul_le _ _).trans (natDegree_sum_le_of_forall_le _ _ (fun b _ => hp b)),?_⟩
  intro y
  simp only [slice,level,eval_mul,eval_C,eval_finsetSum,ep,arg,div_eq_mul_inv]
  rw [mul_comm]

variable {d : Description} {M : Type} [Field M] [Algebra M F]
local notation "cfg" => cfgOf d

structure Coins (c : Config) (F : Type) where
  copy : IOP.Challenges F
  theta : F
  zeta : Fin c.n → F
  mu : F


def proverOf (d : Description) (input : ℕ → F) (bit : ℕ → Bool) (ξ : F)
    (t : Tape d M F) (r : Coins (cfgOf d) F)
    (build : IOP.Witness (cfgOf d) M → Helpers (cfgOf d) → Column (cfgOf d) F) :
    Prover d M F where
  helpers := build
  offset w p i := positive (cfgOf d).dR
    (slice (constraintAt d input bit ξ t r.copy r.theta r.zeta r.mu
      (fill (w,build w) p)) t.x i)

theorem interpolate (input : ℕ → F) (bit : ℕ → Bool) (ξ : F)
    (t : Tape d M F) (r : Coins cfg F) (reg : Registered d) (scope : Scope d)
    (build : IOP.Witness cfg M → Helpers cfg → Column cfg F)
    (w : IOP.Witness cfg M) (p : Pads d M F) (i : Fin (cfg).n) :
    Interpolates (cfg).dR
      (slice (constraintAt d input bit ξ t r.copy r.theta r.zeta r.mu
        (fill (w,build w) p)) t.x i)
      ((proverOf d input bit ξ t r build).offset w p i) := by
  let a : Ordinary cfg M F := fill (w,build w) p
  let f := constraintAt d input bit ξ t r.copy r.theta r.zeta r.mu a
  have h : Slice (cfg).dR (slice f t.x i) := by
    apply slice_degree
    intro y
    have hv := result_degree input bit ξ
      (chOf (cfg).n r.copy r.theta r.zeta r.mu t.eta) i reg.1 scope.2.2.2.1 (trace a) y
    exact ((Slice.const (n := 0) t.eta).mul hv).mono (Nat.zero_add _).le
  change Interpolates (cfg).dR (slice f t.x i) (positive (cfg).dR (slice f t.x i))
  rw [positive,dite_eq_left h]
  exact Classical.choose_spec (exists_coeff h)

#print axioms interpolate
end StarkGen.Zk.Prefix
