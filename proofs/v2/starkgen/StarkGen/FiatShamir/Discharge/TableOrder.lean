import StarkGen.FiatShamir.Discharge.TableEval
import StarkGen.FiatShamir.Reindex

/-! The digit stored at coefficient position i is read at logical position τ(i).
The order within each two-bit digit is unchanged. -/
open V2.Sound V2.Sound.RO Finset
open StarkGen.Bytecode
open scoped Classical V2.Sound.Concrete
noncomputable section
namespace StarkGen.FiatShamir.Discharge.Rust

private def numeral (k : ℕ) (f : ℕ → ℕ) := ∑ i ∈ range k, f i * 4^i

private theorem numeral_spec (k : ℕ) (f : ℕ → ℕ) (h : ∀ i, f i < 4) :
    numeral k f < 4^k ∧ ∀ i < k, numeral k f / 4^i % 4 = f i := by
  induction k generalizing f with
  | zero => simp [numeral]
  | succ k ih =>
    let g := fun j => f (j+1)
    obtain ⟨lt,dig⟩ := ih g (fun j => h (j+1))
    have lo := h 0
    have e : numeral (k+1) f = f 0 + numeral k g * 4 := by
      simp only [numeral,g,sum_range_succ',pow_zero,mul_one,sum_mul,pow_succ,mul_assoc,add_comm]
    rw [e,pow_succ]
    refine ⟨by omega,?_⟩
    rintro (_|i) hi
    · rw [pow_zero,Nat.div_one]; omega
    · rw [pow_succ',← Nat.div_div_eq_div_mul,
        show (f 0 + numeral k g * 4) / 4 = numeral k g by omega]
      exact dig i (by omega)

private theorem shuffle (k j : ℕ) (τ : ℕ → ℕ)
    (inj : Set.InjOn τ (↑(range k))) (img : (range k).image τ = range k) :
    let s := ∑ i ∈ range k, (j / 4^i % 4) * 4^(τ i)
    s < 4^k ∧ ∀ i < k, s / 4^(τ i) % 4 = j / 4^i % 4 := by
  intro s
  let f := fun i => j / 4^(Function.invFunOn τ (↑(range k)) i) % 4
  have read (i : ℕ) (hi : i ∈ range k) : f (τ i) = j / 4^i % 4 := by
    unfold f
    rw [inj.leftInvOn_invFunOn hi]
  have eq : numeral k f = s := by
    unfold numeral
    rw [← img,sum_image inj]
    exact sum_congr rfl fun i hi => by rw [read i hi]
  obtain ⟨lt,dig⟩ := numeral_spec k f (fun _ => Nat.mod_lt _ (by decide))
  rw [← eq]
  refine ⟨lt,fun i hi => ?_⟩
  have mem := mem_range.mpr hi
  have lt' : τ i ∈ range k := img ▸ mem_image_of_mem τ mem
  exact (dig _ (mem_range.mp lt')).trans (read i mem)

private theorem pair_bit (j i b : ℕ) (hb : b < 2) :
    (j / 4^i % 4).testBit b = j.testBit (2*i+b) := by
  rw [show (4:ℕ)^i = 2^(2*i) by rw [pow_mul]; rfl,
    show (4:ℕ) = 2^2 by decide,Nat.testBit_mod_two_pow,Nat.testBit_div_two_pow]
  simp [hb,add_comm]

theorem shuffled_picks (k j : ℕ) (τ : ℕ → ℕ)
    (inj : Set.InjOn τ (↑(range k))) (img : (range k).image τ = range k)
    (q : ℕ → F) :
    let s := ∑ i ∈ range k, (j / 4^i % 4) * 4^(τ i)
    s < 4^k ∧ pickProduct q (2*k) s =
      pickProduct (fun i => q (2*τ (i/2)+i%2)) (2*k) j := by
  intro s
  obtain ⟨bound,dig⟩ := shuffle k j τ inj img
  refine ⟨bound,?_⟩
  unfold pickProduct
  rw [pair_prod,pair_prod]
  conv_lhs => rw [← img,prod_image inj]
  refine prod_congr rfl fun i hi => ?_
  have e (b : ℕ) (hb : b < 2) : s.testBit (2*τ i+b) = j.testBit (2*i+b) := by
    rw [← pair_bit _ _ _ hb,← pair_bit j i _ hb]
    exact congrArg (fun x : ℕ => x.testBit b) (dig i (mem_range.mp hi))
  have e₀ := e 0 (by decide)
  simp only [Nat.add_zero] at e₀
  dsimp only
  rw [e₀,e 1 (by decide),show 2*i/2 = i by omega,show (2*i+1)/2 = i by omega,
    show 2*i%2 = 0 by omega,show (2*i+1)%2 = 1 by omega,Nat.add_zero (2*τ i)]

private theorem reverse_picks {n : ℕ} (x : Fin n → F) (j : ℕ) :
    eqAt n x j = pickProduct (fun i => (List.ofFn x).getD (n-1-i) 0) n j := by
  unfold pickProduct
  rw [← Fin.prod_univ_eq_prod_range,eqAt,← Equiv.prod_comp (Fin.revPerm (n := n))]
  refine prod_congr rfl fun i _ => ?_
  have h : n-1-i.val < n := by omega
  have e : (Fin.revPerm i).val = n-1-i.val := by
    change n - (i.val+1) = _
    omega
  dsimp only
  rw [e,show n-1-(n-1-i.val) = i.val by omega,List.getD_eq_getElem _ _ (by simpa using h),
    List.getElem_ofFn]
  exact congrArg (fun l => pick (j.testBit i.val) (x l)) (Fin.ext e)

def coord (d : Description) (q : List F) (i : ℕ) :=
  q.getD (d.shape.n-1-2*d.shape.tau.getD (i/2) 0-i%2) 0

theorem logical_picks {d : Description} (reg : Registered d)
    (x : Fin (cfgOf d).n → F) (r : StarkGen.IOP.Row (cfgOf d)) :
    eqAt (cfgOf d).n x (rowIdx (logicalRows reg r)) =
      pickProduct (coord d (List.ofFn x)) (cfgOf d).n (rowIdx r) := by
  have shape : shapeOk d.shape = true := by
    have hv := reg.1
    simp only [validOk,Bool.and_eq_true] at hv
    tauto
  simp only [shapeOk,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq,List.all_eq_true] at shape
  obtain ⟨⟨⟨hs,len⟩,nd⟩,lt⟩ := shape
  let k := d.shape.n / 2
  let τ := fun i => d.shape.tau.getD i 0
  have hn : 2*k = (cfgOf d).n := by change 2*k = d.shape.n; unfold k; omega
  have atIdx (i : ℕ) (hi : i < k) : τ i = d.shape.tau[i]'(by omega) :=
    List.getD_eq_getElem _ _ (by omega)
  have inj : Set.InjOn τ (↑(range k)) := by
    intro i hi j hj e
    rw [atIdx _ (mem_range.mp hi),atIdx _ (mem_range.mp hj)] at e
    exact (List.Nodup.getElem_inj_iff nd).mp e
  have img : (range k).image τ = range k := by
    apply eq_of_subset_of_card_le
    · intro j hj
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
      rw [atIdx i (mem_range.mp hi)]
      exact mem_range.mpr (lt _ (List.getElem_mem _))
    · rw [card_image_of_injOn inj]
  obtain ⟨bound,h⟩ := shuffled_picks k (rowIdx r) τ inj img
    (fun i => (List.ofFn x).getD ((cfgOf d).n-1-i) 0)
  rw [show (4:ℕ)^k = 2^(cfgOf d).n by rw [← hn,pow_mul]; rfl] at bound
  change logicalIndex d (rowIdx r) < 2^(cfgOf d).n at bound
  rw [logicalRows_apply,index_inverse (dim reg.1) bound,reverse_picks]
  rw [hn] at h
  simp only [← Nat.sub_sub] at h
  exact h

#print axioms shuffled_picks
#print axioms logical_picks
end StarkGen.FiatShamir.Discharge.Rust
