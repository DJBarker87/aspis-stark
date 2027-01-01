import StarkGen.Bytecode.Terminal
import StarkGen.Bytecode.Equations

/-! Partial sums at a fixed tape, following P8/Partial. The strategy only
has to record the indicated evaluations. -/
open Polynomial Finset
open scoped Classical
open V2.Sound.IOP (boundary dot)
noncomputable section
namespace StarkGen.Bytecode
variable {B E K I₂ : Type} [Field B] [Field E] [Field K] {n : ℕ}

def splice (k : ℕ) (r : Fin n → E) (b : Fin n → Bool) :=
  fun j : Fin n => if j.val < k then r j else boolPt b j

def partialSum (f : (Fin n → E) → E) (k : ℕ) (r : Fin n → E) :=
  (∑ b, f (splice k r b)) / 2^k

theorem split_bit (i : Fin n) (g : (Fin n → Bool) → E) :
    (∑ b, g (Function.update b i false)) + (∑ b, g (Function.update b i true)) = 2 * ∑ b, g b := by
  let flip := fun b : Fin n → Bool => Function.update b i (!(b i))
  have hf : Function.Involutive flip := by intro b; simp [flip]
  rw [two_mul]
  conv => rhs; rhs; rw [← Equiv.sum_comp (hf.toPerm flip) g]
  rw [← sum_add_distrib,← sum_add_distrib]
  apply sum_congr rfl
  intro b _
  change _ = g b + g (Function.update b i (!(b i)))
  have eq := Function.update_eq_self i b
  cases he : b i <;> rw [he] at eq <;> simp [eq,add_comm]

theorem partial_boundary (two : (2:E) ≠ 0) (i : Fin n) (f : (Fin n → E) → E) (r : Fin n → E) :
    partialSum f (i.val+1) (Function.update r i 0) +
      partialSum f (i.val+1) (Function.update r i 1) = partialSum f i.val r := by
  have eq (b : Fin n → Bool) (t : Bool) :
      splice (i.val+1) (Function.update r i (if t then 1 else 0)) b =
        splice i.val r (Function.update b i t) := by
    funext j
    by_cases h : j = i
    · subst j; simp [splice,boolPt]
    · simp only [splice,boolPt,Function.update_of_ne h,
        show (j.val < i.val+1) ↔ (j.val < i.val) by have := Fin.val_ne_of_ne h; omega]
  have h := split_bit i (fun b => f (splice i.val r b))
  simp only [← eq,Bool.false_eq_true,ite_false,ite_true] at h
  rw [partialSum,partialSum,partialSum,← add_div,h,pow_succ,mul_comm (2:E)]
  exact mul_div_mul_right _ _ two

theorem recorded_chain (two : (2:E) ≠ 0) (hn : 0 < n) (f : (Fin n → E) → E)
    (r : Fin n → E) (s : Fin n → E[X])
    (he : ∀ i t, (s i).eval t = partialSum f (i.val+1) (Function.update r i t)) :
    IOP.ChainN s r (∑ b, f (boolPt b)) (f r) := by
  constructor
  · omega
  · intro _
    rw [boundary,he,he,partial_boundary two]
    have h (b : Fin n → Bool) : splice 0 r b = boolPt b := by funext j; simp [splice]
    simp [partialSum,h]
  · intro i hi
    rw [boundary,he,he,partial_boundary two,he,Function.update_eq_self]
  · intro _
    rw [he,Function.update_eq_self]
    have eq (b : Fin n → Bool) : splice n r b = r := by funext j; simp [splice,j.isLt]
    simp only [Nat.sub_add_cancel hn,partialSum,eq,sum_const,card_univ,
      Fintype.card_fun,Fintype.card_bool,Fintype.card_fin,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat]
    exact mul_div_cancel_left₀ _ (pow_ne_zero _ two)

section Endpoint
open StarkGen.IOP
variable {d : Description} [Fintype E] [Fintype K] [Fintype I₂]
    (pub : ℕ → E) (bit : ℕ → Bool) (ξ : E)
    (D : Geometry (cfgOf d) I₂ B E K) (zk : ZkWeights (cfgOf d) E K)
    (m : Finset E) [Nonempty (V2.Sound.Outside m)] [Nonempty (StarkGen.Sample (cfgOf d) I₂)]
    (w : Coins (cfgOf d) D m)

theorem denominator (hf : Nat.card E = (2^31-1)^5) (t : E) : 1+t^2 ≠ 0 := by
  intro h
  have hc : Fintype.card E % 4 = 3 := by
    rw [← Nat.card_eq_fintype_card,hf]
    have he : 2^31-1 ≡ 3 [MOD 4] := by
      have hx : 2^31-1 = 4 * (2^29 - 1) + 3 := by
        rw [show 31 = 2 + 29 by rfl,pow_add]; omega
      unfold Nat.ModEq; rw [hx,Nat.mul_add_mod]
    exact (he.pow 5).trans (by unfold Nat.ModEq; rfl)
  exact FiniteField.isSquare_neg_one_iff.mp ⟨t,by rw [← sq]; linear_combination -h⟩ hc

theorem endpoint_of (hf : Nat.card E = (2^31-1)^5) (v : Tuple (cfgOf d) E)
    (code : InCode (cfgOf d) D v) :
    EndpointLaw (cfgOf d) D (airOf d pub bit ξ D zk) m w v := by
  intro j i
  let c := cfgOf d
  let t := points c D m w i
  let den := (1+t^2)^(c.dO/2)
  have hden : den ≠ 0 := pow_ne_zero _ (denominator hf t)
  have hslot : forms c D (airOf d pub bit ξ D zk) m w (slot c i) =
      fun r => basisWeight D.circle (D.e t) r / D.e den := by
    funext r
    have ho := nOpen_le d
    have h1 : ¬ (cfgOf d).openings + i.val < d.shape.nOpen := by omega
    have h2 : ¬ (cfgOf d).openings + i.val < (cfgOf d).openings := by omega
    simp only [forms,airOf,slot,c,h1,h2,ite_false,dite_false,Nat.add_sub_cancel_left]
    rfl
  have hs : ∑ r, D.e (data c D v j r) * basisWeight D.circle (D.e t) r = D.e ((v j).eval t) := by
    have e := basis_dot D.circle (D.e t) (fun r => D.e (data c D v j r))
    unfold dot at e
    rw [e,code j,eval_map_apply]
  have h : dot (fun r => D.e (data c D v j r))
      (forms c D (airOf d pub bit ξ D zk) m w (slot c i)) = D.e ((v j).eval t / den) := by
    rw [hslot]
    simp only [dot,div_eq_mul_inv,← mul_assoc,← sum_mul,hs,map_mul,map_inv₀]
  rw [trueAnswers,h,Function.leftInverse_invFun D.e.injective]
  exact (mul_div_cancel₀ _ hden).symm

end Endpoint

#print axioms recorded_chain
#print axioms endpoint_of
end StarkGen.Bytecode
