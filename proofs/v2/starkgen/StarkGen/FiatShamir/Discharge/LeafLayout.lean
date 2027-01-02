import StarkGen.FiatShamir.Restoration
import StarkGen.FiatShamir.Schedule
import StarkGen.FiatShamir.Discharge.ProofBytes

/-! A path runs from root to leaf. The folded tree keeps the height
of the other trees. Its first two position bits are zero. The raw
circle values are converted to evaluations of the polynomial with
cleared denominators before either the decision or extraction. -/

open V2.Sound V2.Sound.RO
open V2.Sound.RO.Exchange.Payload (word)
open V2.Sound.RO.Exchange.Strict.Sequential (readF readG)
open StarkGen.Bytecode StarkGen.Domain
open scoped Classical V2.Sound.Concrete
noncomputable section
namespace StarkGen.FiatShamir.Discharge.Rust

def pathBits (n i : ℕ) : List Bool := List.ofFn (bitsOf n i)

theorem pathBits_inj {n a b : ℕ} (ha : a < 2^n) (hb : b < 2^n)
    (e : pathBits n a = pathBits n b) : a = b :=
  bits_inj ha hb (List.ofFn_injective e)

theorem pathBits_step (n i : ℕ) :
    pathBits (n+1) i = pathBits n (i/2) ++ [i.testBit 0] := by
  unfold pathBits
  rw [List.ofFn_succ', List.concat_eq_append]
  congr 1
  · apply congrArg List.ofFn
    funext j
    change i.testBit (n+1-1-j.val) = (i/2).testBit (n-1-j.val)
    rw [Nat.testBit, Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow,
      Nat.div_div_eq_div_mul, ← pow_succ', show n-1-j.val+1 = n+1-1-j.val by omega]
  · simp [bitsOf]

def factorAt {depth : Depth} (n : ℕ) (u : First depth) (k : Fin 4) : M :=
  (1 + tNode (u,k)^2) ^ (lineDegree (n-4)*2+2)

theorem factorAt_ne {depth : Depth} (n : ℕ) (u : First depth) (k : Fin 4) :
    factorAt n u k ≠ 0 :=
  pow_ne_zero _ (Geom.one_add_sq_ne_zero_M _)

theorem factor_cancel {depth : Depth} (n : ℕ) (u : First depth) (k : Fin 4) (x : G) :
    Geom.toG (factorAt n u k) * x /
      ((1 + Geom.toG (tNode (u,k))^2) ^ (lineDegree (n-4)*2+2)) = x := by
  have nz : Geom.toG (factorAt n u k) ≠ 0 :=
    fun h => factorAt_ne n u k (Geom.toG.injective (h.trans (map_zero _).symm))
  have e : Geom.toG (factorAt n u k) =
      (1 + Geom.toG (tNode (u,k))^2) ^ (lineDegree (n-4)*2+2) := by
    rw [factorAt, map_pow, map_add, map_one, map_pow]
  rw [← e, mul_comm, mul_div_cancel_right₀ _ nz]

variable (d : Description) (reg : Registered d)
local notation "I" => Last (depthOf d reg)

theorem folded_lt (i : I) : i.val < 2 ^ treeLevels d := by
  apply lt_of_lt_of_le i.isLt
  apply Nat.pow_le_pow_right (by decide : 0 < 2)
  unfold depthOf treeLevels
  dsimp
  omega

def leafLayout : GenLayout (cfgOf d) I M F G Bytes where
  zero := []
  c1 u x k :=
    let pos := 2 + k.val * (4*d.shape.nBase + 20*d.shape.nC1)
    let s := factorAt d.shape.n u k
    (fun j => s * (word x (pos + 4*j.val) : M),
      toF s * readF (x.drop (pos + 4*d.shape.nBase)) 0)
  c2 u x k j :=
    toF (factorAt d.shape.n u k) * readF (x.drop 2) (k.val*d.shape.nC2 + j.val)
  fold x k := readG (x.drop 2) k.val
  height := treeLevels d
  path u := pathBits (treeLevels d) (lineCardEquiv d reg u).val
  pathLen _ := List.length_ofFn
  distinct i j h := (lineCardEquiv d reg).injective (Fin.ext
    (pathBits_inj (lineCardEquiv d reg i).isLt (lineCardEquiv d reg j).isLt h))
  foldedPath i := pathBits (treeLevels d) i.val
  foldedLen _ := List.length_ofFn
  foldedDistinct i j h := Fin.ext (pathBits_inj (folded_lt d reg i) (folded_lt d reg j) h)

def lineScan : StarkGen.IOP.Scan I where
  order := (List.finRange (2^treeLevels d)).map (lineCardEquiv d reg).symm
  distinct := (List.nodup_finRange _).map (lineCardEquiv d reg).symm.injective
  all := by
    ext i
    simp only [List.mem_toFinset, Finset.mem_univ, iff_true, List.mem_map]
    exact ⟨lineCardEquiv d reg i, List.mem_finRange _, Equiv.symm_apply_apply _ _⟩

theorem scan_line (j : Fin (2^treeLevels d)) :
    idx ((lineCardEquiv d reg).symm j) = j.val := by
  rw [← line_index d reg, Equiv.apply_symm_apply]

#print axioms pathBits_step
#print axioms factor_cancel
#print axioms leafLayout
#print axioms lineScan
#print axioms scan_line
end StarkGen.FiatShamir.Discharge.Rust
