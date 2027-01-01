import StarkGen.Nodes
import StarkGen.Circle

/-! # Stereographic coordinates and the local evaluation identity -/
open Polynomial
open V2.Sound.IOP (Lane)
open V2.Sound (M)
open V2.ZK.Honest.Trial.Domain
open V2.Sound.Geom (stereo fromStereo fromStereo_stereo two_ne_zero_M
  one_add_sq_ne_zero_M inv₀Equiv)
open scoped Classical V2.Sound.Concrete
noncomputable section
namespace StarkGen.Domain
variable {d : Depth} {k : ℕ}

def storedPt (c : Points d) : Point :=
  if c.2.val = 0 then ((fibrePt c.1).1, (fibrePt c.1).2)
  else if c.2.val = 1 then ((fibrePt c.1).1, -(fibrePt c.1).2)
  else if c.2.val = 2 then (-(fibrePt c.1).1, -(fibrePt c.1).2)
  else (-(fibrePt c.1).1, (fibrePt c.1).2)

theorem stored_sq (c : Points d) :
    (storedPt c).1^2 = (fibrePt c.1).1^2 ∧ (storedPt c).2^2 = (fibrePt c.1).2^2 := by
  unfold storedPt
  split_ifs <;> simp only [neg_sq, and_self]

theorem storedPt_unit (c : Points d) : unit (storedPt c) := by
  unfold unit
  rw [(stored_sq c).1, (stored_sq c).2]
  exact onCircle _

theorem storedPt_inj : Function.Injective (storedPt (d := d)) := by
  rintro ⟨u,a⟩ ⟨v,b⟩ h
  have eq := (stored_sq (u,a)).1.symm.trans ((congrArg (fun p : Point => p.1^2) h).trans
    (stored_sq (v,b)).1)
  have e : u = v := yNode_inj (congrArg (fun x : M => 2*x-1) eq)
  subst v
  have ne (x : M) (hx : x ≠ 0) : x ≠ -x := by
    intro h
    exact mul_ne_zero two_ne_zero_M hx (by linear_combination h)
  have x := ne _ (fibrePt_fst_ne_zero u)
  have y := ne _ (fibrePt_snd_ne_zero u)
  have nx := Ne.symm x
  have ny := Ne.symm y
  unfold storedPt at h
  dsimp only at h
  split_ifs at h <;> simp only [Prod.mk.injEq, x, y, nx, ny, and_false, false_and] at h
  all_goals exact Prod.ext rfl (Fin.ext (show a.val = b.val by omega))

def tNode (c : Points d) := stereo (storedPt c)

theorem fromStereo_tNode (c : Points d) : fromStereo (tNode c) = storedPt c := by
  apply fromStereo_stereo (storedPt_unit c)
  intro h
  have e : (storedPt c).1 = -1 := by linear_combination h
  have eq := storedPt_unit c
  unfold unit at eq
  rw [e, (stored_sq c).2] at eq
  exact pow_ne_zero 2 (fibrePt_snd_ne_zero c.1) (by linear_combination eq)

theorem tNode_inj : Function.Injective (tNode (d := d)) := by
  intro c₁ c₂ h
  apply storedPt_inj
  rw [← fromStereo_tNode c₁, ← fromStereo_tNode c₂, h]

private theorem fromStereo_map_fst {K : Type} [Field K] (φ : M →+* K) (u : First d) (s : Lane) :
    (1 - (φ (tNode (u, s))) ^ 2) / (1 + (φ (tNode (u, s))) ^ 2) = φ (storedPt (u, s)).1 := by
  have hxM := congrArg Prod.fst (fromStereo_tNode (u, s))
  change (1 - (tNode (u, s)) ^ 2) / (1 + (tNode (u, s)) ^ 2) = _ at hxM
  rw [← hxM]; simp only [map_div₀, map_sub, map_add, map_one, map_pow]

private theorem fromStereo_map_snd {K : Type} [Field K] (φ : M →+* K) (u : First d) (s : Lane) :
    (2 * φ (tNode (u, s))) / (1 + (φ (tNode (u, s))) ^ 2) = φ (storedPt (u, s)).2 := by
  have hyM := congrArg Prod.snd (fromStereo_tNode (u, s))
  change (2 * tNode (u, s)) / (1 + (tNode (u, s)) ^ 2) = _ at hyM
  rw [← hyM]; simp only [map_div₀, map_mul, map_ofNat, map_add, map_one, map_pow]

private theorem fst_of_eq {p : M × M} {a b : M} (h : p = (a, b)) : p.1 = a := by
  cases h; rfl

private theorem snd_of_eq {p : M × M} {a b : M} (h : p = (a, b)) : p.2 = b := by
  cases h; rfl

private theorem storedPt_lane0_fst (u : First d) : (storedPt (u, 0)).1 = (fibrePt u).1 :=
  fst_of_eq (by simp only [storedPt, Fin.val_zero, ↓reduceIte]; rfl)

private theorem storedPt_lane0_snd (u : First d) : (storedPt (u, 0)).2 = (fibrePt u).2 :=
  snd_of_eq (by simp only [storedPt, Fin.val_zero, ↓reduceIte]; rfl)

private theorem storedPt_lane1_fst (u : First d) : (storedPt (u, 1)).1 = (fibrePt u).1 :=
  fst_of_eq (by simp only [storedPt, Fin.val_one, show (1 : ℕ) ≠ 0 by decide, ↓reduceIte]; rfl)

private theorem storedPt_lane1_snd (u : First d) : (storedPt (u, 1)).2 = -(fibrePt u).2 :=
  snd_of_eq (by simp only [storedPt, Fin.val_one, show (1 : ℕ) ≠ 0 by decide, ↓reduceIte]; rfl)

private theorem storedPt_lane2_fst (u : First d) : (storedPt (u, 2)).1 = -(fibrePt u).1 :=
  fst_of_eq (by simp only [storedPt, show (2 : Lane).val = 2 from rfl,
    show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide, ↓reduceIte]; rfl)

private theorem storedPt_lane2_snd (u : First d) : (storedPt (u, 2)).2 = -(fibrePt u).2 :=
  snd_of_eq (by simp only [storedPt, show (2 : Lane).val = 2 from rfl,
    show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide, ↓reduceIte]; rfl)

private theorem storedPt_lane3_fst (u : First d) : (storedPt (u, 3)).1 = -(fibrePt u).1 :=
  fst_of_eq (by simp only [storedPt, show (3 : Lane).val = 3 from rfl,
    show (3 : ℕ) ≠ 0 by decide, show (3 : ℕ) ≠ 1 by decide, show (3 : ℕ) ≠ 2 by decide, ↓reduceIte]; rfl)

private theorem storedPt_lane3_snd (u : First d) : (storedPt (u, 3)).2 = (fibrePt u).2 :=
  snd_of_eq (by simp only [storedPt, show (3 : Lane).val = 3 from rfl,
    show (3 : ℕ) ≠ 0 by decide, show (3 : ℕ) ≠ 1 by decide, show (3 : ℕ) ≠ 2 by decide, ↓reduceIte]; rfl)

theorem firstLocal {K : Type} [Field K] (h2 : (2 : K) ≠ 0)
    (φ : M →+* K) (u : First d) (c : Full k → K) (b : Lane) :
    let xu := φ (fibrePt u).1
    let yu := φ (fibrePt u).2
    let ds : Lane → K := fun s => (1 + (φ (tNode (u, s))) ^ 2) ^ (lineDegree k * 2 + 2)
    have hx : xu ≠ 0 := fun h => fibrePt_fst_ne_zero u (φ.injective (h.trans (map_zero φ).symm))
    have hy : yu ≠ 0 := fun h => fibrePt_snd_ne_zero u (φ.injective (h.trans (map_zero φ).symm))
    have hds : ∀ s, ds s ≠ 0 := fun s => pow_ne_zero (lineDegree k * 2 + 2) (by
      have h1 := one_add_sq_ne_zero_M (tNode (u, s))
      intro h0
      apply h1
      apply φ.injective
      simpa only [map_add, map_one, map_pow, map_zero] using h0)
    inv₀Equiv h2 hx hy hds (fun s => ((circlePoly k K).poly c).eval (φ (tNode (u, s)))) b =
      ((middlePoly k K).poly (fun m => c (m, b))).eval (φ (yNode u)) := by
  intro xu yu ds hx hy hds
  have ht : ∀ s, 1 + (φ (tNode (u, s))) ^ 2 ≠ 0 := fun s h0 =>
    one_add_sq_ne_zero_M (tNode (u, s))
      (φ.injective (by simpa only [map_add, map_one, map_pow, map_zero] using h0))
  have hyv : 2 * xu ^ 2 - 1 = φ (yNode u) := by
    simp only [xu, yNode, map_sub, map_mul, map_pow, map_ofNat, map_one]
  exact circlePoly_localEval h2 c xu yu (φ (yNode u)) (fun s => φ (tNode (u, s)))
    hx hy ht hyv
    (by rw [fromStereo_map_fst, storedPt_lane0_fst])
    (by rw [fromStereo_map_snd, storedPt_lane0_snd])
    (by rw [fromStereo_map_fst, storedPt_lane1_fst])
    (by rw [fromStereo_map_snd, storedPt_lane1_snd, map_neg])
    (by rw [fromStereo_map_fst, storedPt_lane2_fst, map_neg])
    (by rw [fromStereo_map_snd, storedPt_lane2_snd, map_neg])
    (by rw [fromStereo_map_fst, storedPt_lane3_fst, map_neg])
    (by rw [fromStereo_map_snd, storedPt_lane3_snd]) b
#print axioms tNode_inj
#print axioms firstLocal
end StarkGen.Domain
