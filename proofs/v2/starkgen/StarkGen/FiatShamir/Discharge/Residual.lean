import StarkGen.FiatShamir.Discharge.Packing

/-! Rust weights the first occurrence at index j by rho^j. The
sorting permutation for the Merkle paths does not enter the sum. -/
open V2.Sound V2.Sound.RO Finset
open V2.Sound.Record (excluded)
open StarkGen.Bytecode StarkGen.Domain
open scoped Classical V2.Sound.Concrete
noncomputable section
namespace StarkGen.FiatShamir.Discharge.Rust

theorem power_at (r : F) (n : ℕ) (i : Fin n) :
    (powersF r n).getD i.val 0 = r^i.val := by
  simp [powersF,List.getD,i.isLt]

def wireWeighted (qs : List ℕ) (r : F) (v : ℕ → G) : G :=
  ∑ j ∈ range qs.length, v (qs.getD j 0) * toG ((powersF r qs.length).getD j 0)

variable (d : Description) (reg : Registered d)
local notation "c" => cfgOf d
local notation "I" => Last (depthOf d reg)
local notation "D₀" => geometry (cfgOf d) (depthOf d reg)
local instance : Nonempty (StarkGen.Sample c I) := sample_exists d reg

def onFibre (v : First (depthOf d reg) → G) (u : ℕ) : G :=
  if h : u < 2^treeLevels d then v ((lineCardEquiv d reg).symm ⟨u,h⟩) else 0

theorem on_index (v : First (depthOf d reg) → G) (i : First (depthOf d reg)) :
    onFibre d reg v (idx i) = v i := by
  rw [← line_index d reg i, onFibre, dite_eq_left (lineCardEquiv d reg i).isLt]
  exact congrArg v ((lineCardEquiv d reg).symm_apply_apply i)

open StarkGen.IOP in
theorem residual_sum (w : Coins c D₀ excluded) (qs : List ℕ)
    (order : qs = List.ofFn (fun j => idx (d := depthOf d reg) (index c D₀ excluded w j)))
    (v : First (depthOf d reg) → G) :
    wireWeighted qs (w .residual) (onFibre d reg v) =
      (residual c D₀ excluded w v).eval (rho c D₀ excluded w) := by
  have len : qs.length = (cfgOf d).q := by rw [order,List.length_ofFn]
  delta wireWeighted
  rw [len,← Fin.sum_univ_eq_sum_range]
  refine Eq.trans ?_ (eval_ordered (index c D₀ excluded w) v (rho c D₀ excluded w)).symm
  refine sum_congr rfl fun i _ => ?_
  have q : qs.getD i.val 0 = idx (d := depthOf d reg) (index c D₀ excluded w i) := by
    rw [order]; simp [List.getD,i.isLt]
  rw [q,on_index]
  exact congrArg (_ * ·) ((congrArg toG (power_at (w .residual) _ i)).trans
    (map_pow toG _ _))

/- Both propagation tests and the final query-weight polynomial use
the same list that queries returned, even after discarded words. -/
open StarkGen.IOP in
theorem ordered_residual (hash : Hash) (x : GenRaw (genSchedule d reg fieldEnum))
    (pad : GenPad d reg fieldEnum) (s a last : Digest) (payload : Bytes) (qs : List ℕ)
    (absorb : hash (absorbInput s 34 payload) = some a)
    (supply : Served d hash (fun b => genBundle d reg fieldEnum (x,pad) ⟨.queries,(0 : Fin 1),b⟩)
      d.protocol.queryBlocks 0 a [] 0)
    (ok : queries hash s d 34 payload = some (qs,last))
    (w : Coins c D₀ excluded)
    (coin : genGrouped (packing d reg) .queries x = some (w .queries))
    (T : Messages c I M F G) (A : Air c I F G) :
    (wireWeighted qs (w .residual) (onFibre d reg (left c D₀ excluded T w)) =
      (residual c D₀ excluded w (left c D₀ excluded T w)).eval (rho c D₀ excluded w)) ∧
    (wireWeighted qs (w .residual) (onFibre d reg (rightValue c D₀ excluded T w)) =
      queryClaim c D₀ excluded T w) ∧
    ∀ i, wireWeighted qs (w .residual) (onFibre d reg (fun u => A.queryWeight u.1 i)) =
      query c D₀ A excluded w i := by
  have order := grouped_indices d reg hash x pad s a last payload qs absorb supply ok w coin
  exact ⟨residual_sum d reg w qs order _,residual_sum d reg w qs order _,
    fun _ => residual_sum d reg w qs order _⟩

#print axioms power_at
#print axioms on_index
#print axioms residual_sum
#print axioms ordered_residual
end StarkGen.FiatShamir.Discharge.Rust
