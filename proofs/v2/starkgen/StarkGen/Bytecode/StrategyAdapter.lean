import StarkGen.Bytecode.PaymentMask
import StarkGen.StrategyDefs

/-! Joint build with the strategy interface at revision a533f22c7b2. The strategy
interface requires two LogUp lanes, hence the nonempty table premise. -/
namespace StarkGen.Bytecode
variable {B E K I₂ : Type} [Field B] [Field E] [Field K]
    {d : Description} (pub : ℕ → E) (bit : ℕ → Bool) (ξ : E)
    (D : IOP.Geometry (cfgOf d) I₂ B E K) (zk : ZkWeights (cfgOf d) E K)

theorem finalEval_of :
    ∀ (tail : 2 ^ ((cfgOf d).n - 4) = 2 ^ (cfgOf d).f) u r,
      (airOf d pub bit ξ D zk).finalEval u r =
        V2.Sound.IOP.Cube.evaluate (cfgOf d).f (fun j => u (Fin.cast tail.symm j)) r :=
  fun _ _ _ => rfl

theorem oodWeight_of :
    ∀ x pts (i : Fin (cfgOf d).k),
      (airOf d pub bit ξ D zk).weight x pts (IOP.slot (cfgOf d) i) =
        IOP.oodWeight (cfgOf d) D (pts i) := by
  intro x pts i
  have hi : (cfgOf d).openings ≤ (IOP.slot (cfgOf d) i).val := Nat.le_add_right _ _
  simp only [airOf, ite_eq_right (not_lt_of_ge ((nOpen_le d).trans hi)),
    dite_eq_right (not_lt_of_ge hi)]
  have he : (⟨(IOP.slot (cfgOf d) i).val - (cfgOf d).openings, by
      simp only [IOP.slot, Nat.add_sub_cancel_left, i.isLt]⟩ : Fin (cfgOf d).k) = i :=
    Fin.ext (Nat.add_sub_cancel_left _ _)
  rw [he]
  rfl

theorem airLaws_of [Fintype I₂] [Fintype E] (hf : Nat.card E = (2^31-1)^5)
    (hreg : Registered d) (scope : Scope d) (mask : MaskDegree zk)
    (hn : d.tables.length ≠ 0) :
    ∃ slots, IOP.AirLaws (cfgOf d) D (airOf d pub bit ξ D zk)
      (rowBits (dim hreg.1)).symm (layoutOf d bit) slots := by
  obtain ⟨a,ha⟩ := ready_site hreg.1 hreg.2.1 scope.1 scope.2.1 hn
  have shape := shape_slots hreg.1 hreg.2.1 scope.1 ha
  refine ⟨slotsOf (cfgOf d) shape, evaluation_of d pub bit ξ D zk, finalEval_of pub bit ξ D zk,
    oodWeight_of pub bit ξ D zk, ?_, char_of d hreg.2.1 hf, links_of d pub bit ξ D zk,
    linkDegree_of hreg.1 bit, ?_⟩
  · intro t z θ y μ η
    exact ⟨summand pub bit ξ t z θ y μ η zk,
      terminal_value pub bit ξ t z θ y μ η D zk hreg.2.1,
      boolean_total pub bit ξ t z θ y μ η D zk hreg.1 hreg.2.1 scope.1 scope.2.1,
      summand_degree pub bit ξ t z θ y μ η zk hreg.1 scope.2.2.2.1 mask⟩
  · intro t z
    exact copy_equations pub bit ξ D zk t (IOP.baseOf (cfgOf d) t) z hf hreg scope hn
      (IOP.baseOf_eq (cfgOf d) t) shape

namespace Payment
local notation "cfg" => cfgOf payment_description

theorem payment_airLaws [Fintype I₂] [Fintype E] (pub : ℕ → E) (bit : ℕ → Bool) (ξ : E)
    (D : IOP.Geometry cfg I₂ B E K) (hf : Nat.card E = (2^31-1)^5)
    (hreg : Registered payment_description) (scope : Scope payment_description) :
    ∃ slots, IOP.AirLaws cfg D (airOf payment_description pub bit ξ D paymentZk)
      (rowBits (dim hreg.1)).symm (layoutOf payment_description bit) slots :=
  airLaws_of pub bit ξ D paymentZk hf hreg scope mask_payment (by change 1 ≠ 0; omega)

end Payment
#print axioms Payment.payment_airLaws
#print axioms finalEval_of
#print axioms oodWeight_of
#print axioms airLaws_of
end StarkGen.Bytecode
