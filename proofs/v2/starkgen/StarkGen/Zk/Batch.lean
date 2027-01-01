import StarkGen.Zk.Uniform

/-! Reindex both hiding columns at once. The simulator samples the batch
first, retaining its correlations with the direct observations. -/
noncomputable section
namespace StarkGen.Zk
open V2.ZK
set_option autoImplicit false

variable {X O Q Y : Type} [AddCommGroup X] [AddCommGroup O] [AddCommGroup Q]

/-- Apply T to both components in the U,V basis. -/
def project (T : X →+ O) (basis : X × X ≃+ Q) : Q →+ O × O :=
  (T.prodMap T).comp basis.symm.toAddMonoidHom

/-- X is a column over F and Q a column over G. The two multipliers
give the additive equivalence (u,v) ↦ gᵤu + gᵥv. The remaining columns
contribute z, whose projection is known from their direct observations. -/
theorem batchUniform [Fintype X] [Fintype Q]
    (T : X →+ O) (basis : X × X ≃+ Q) (z : Q) (f : O × O → Q → PMF Y) :
    (uniformOfFintype X).bind (fun u =>
      (uniformOfFintype X).bind (fun v => f (T u, T v) (basis (u,v) + z))) =
    (uniformOfFintype Q).bind (fun q => f (project T basis q - project T basis z) q) := by
  let e := basis.toEquiv.trans (Equiv.addRight z)
  let g := fun q => f (project T basis q - project T basis z) q
  refine (uniform_prod_bind (fun p : X × X => f (T p.1, T p.2) (basis p + z))).trans ?_
  refine Eq.trans ?_ (bind_uniform_equiv e g)
  apply congrArg (PMF.bind _)
  funext p
  change f _ _ = f (project T basis (basis p + z) - project T basis z) (basis p + z)
  rw [map_add, add_sub_cancel_right]
  have h : project T basis (basis p) = (T p.1, T p.2) := by
    change (T.prodMap T) (basis.symm (basis p)) = _
    rw [basis.symm_apply_apply]
    rfl
  rw [h]

#print axioms batchUniform
end StarkGen.Zk
