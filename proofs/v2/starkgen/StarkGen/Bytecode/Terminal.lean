import StarkGen.Bytecode.Total

open Polynomial Finset
open scoped Classical
open V2.Sound.IOP (dot)
noncomputable section
namespace StarkGen.Bytecode
variable {B E K I₂ : Type} [Field B] [Field E] [Field K] {d : Description} {c : Config}

/-- Verifier-build obligation. The description supplies no mask polynomial. -/
def MaskDegree (zk : ZkWeights c E K) : Prop :=
  ∀ r i k, Slice c.dR (fun t => zk.weight (Function.update r i t) k)

theorem mask_degree (tr : IOP.Trace c E) (zk : ZkWeights c E K) (h : MaskDegree zk)
    (r : Fin c.n → E) (i : Fin c.n) :
    Slice c.dR (fun t => maskAt d zk tr (Function.update r i t)) := by
  simp only [maskAt]
  split
  · rename_i hk
    choose p hp ep using h r i
    refine ⟨∑ k, C (tr ⟨_,hk⟩ k) * p k,
      natDegree_sum_le_of_forall_le _ _ (fun k _ => (natDegree_C_mul_le _ _).trans (hp k)),?_⟩
    intro t
    simp only [eval_finsetSum,eval_mul,eval_C,ep]
  · exact Slice.const _

variable (pub : ℕ → E) (bit : ℕ → Bool) (ξ : E)
    (tr : IOP.Trace (cfgOf d) E) (z : IOP.Challenges E) (θ : E) (ζ : Fin (cfgOf d).n → E) (μ η : E)
    (D : IOP.Geometry (cfgOf d) I₂ B E K) (zk : ZkWeights (cfgOf d) E K)

theorem summand_degree (hv : validOk d = true) (h11 : s11 d = true) (hm : MaskDegree zk)
    (r : Fin (cfgOf d).n → E) (i : Fin (cfgOf d).n) :
    Slice (cfgOf d).dR (fun t => summand pub bit ξ tr z θ ζ μ η zk (Function.update r i t)) := by
  have h := result_degree pub bit ξ (chOf (cfgOf d).n z θ ζ μ η) i hv h11 tr r
  exact (mask_degree (d := d) tr zk hm r i).add
    (((Slice.const (n := 0) η).mul h).mono (by rw [Nat.zero_add]; exact le_rfl))

def trueClaims (c : Config) (D : IOP.Geometry c I₂ B E K) (A : IOP.Air c I₂ E K)
    (t : IOP.Trace c E) (α : Fin c.n → E) (pts : Fin c.k → E) (o : Fin c.openings) (col : IOP.Col c) :=
  Function.invFun D.e (dot (fun r => D.e (t col r))
    (A.weight α pts (Fin.castLE (IOP.openings_le c) o)))

theorem claim_value (x : Fin (cfgOf d).n → E) (pts : Fin (cfgOf d).k → E)
    (o : Fin (cfgOf d).openings) (col : IOP.Col (cfgOf d)) :
    trueClaims (cfgOf d) D (airOf d pub bit ξ D zk) tr x pts o col =
      if o.val < d.shape.nOpen then ∑ r, tr col r * openW (d.openingAt o.val) x r
      else ∑ r, tr col r * zk.weight x r := by
  simp only [trueClaims,airOf,Fin.val_castLE,o.isLt,dite_true,dot]
  split <;> simp only [← map_mul,← map_sum, *] <;>
    exact Function.leftInverse_invFun D.e.injective _

theorem terminal_value (hs : scopeOk d = true) (x : Fin (cfgOf d).n → E) (pts : Fin (cfgOf d).k → E) :
    let A := airOf d pub bit ξ D zk
    summand pub bit ξ tr z θ ζ μ η zk x = A.terminal z θ ζ μ η x
      (trueClaims (cfgOf d) D A tr x pts) := by
  intro A
  let a := trueClaims (cfgOf d) D A tr x pts
  have op : d.shape.nOpen < (cfgOf d).openings := by
    change d.shape.nOpen < d.shape.nOpen + if d.protocol.zk then 1 else 0
    simp [(indices hs).2.2]
  have hcl : (fun o col : ℕ => if h : o < d.shape.nOpen ∧ col < (cfgOf d).cols then
      a ⟨o,lt_of_lt_of_le h.1 (nOpen_le d)⟩ ⟨col,h.2⟩ else 0) = claimsOf d tr x := by
    funext o col
    simp only [a,A,claimsOf,claimAt,claim_value]
    split_ifs <;> first | rfl | omega
  have hmk : (if h : d.shape.nOpen < (cfgOf d).openings ∧ d.protocol.maskCol < (cfgOf d).cols then
      a ⟨d.shape.nOpen,h.1⟩ ⟨d.protocol.maskCol,h.2⟩ else 0) = maskAt d zk tr x := by
    simp only [a,A,maskAt,claim_value,lt_self_iff_false,ite_false]
    split_ifs <;> first | rfl | omega
  unfold summand atPoint
  rw [← hcl, ← hmk]
  rfl

#print axioms terminal_value
#print axioms summand_degree
end StarkGen.Bytecode
