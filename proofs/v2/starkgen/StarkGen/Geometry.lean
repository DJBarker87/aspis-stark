import StarkGen.Points
import StarkGen.IOPRecon
import StarkGen.Registration
import Geom.Codes

/-! # The M31 geometry for two four-point folds
The tail basis has 2^(n−4) entries. The evaluation domain has 2^(d+4)
points, independently of the trace length. -/

open Polynomial Finset
open scoped Classical V2.Sound.Concrete
open V2.Sound (M F G)
open V2.Sound.IOP (Lane)
open V2.Sound.Geom (toG bHom eHom two_ne_zero_F two_ne_zero_G two_ne_zero_M
  four_ne_zero_G one_add_sq_ne_zero_M inv₀Equiv inv₁Equiv Dpoly dblPoly)
noncomputable section
namespace StarkGen.Domain
variable {d : Depth} {k : ℕ}

def nodes (d : Depth) : Nodes G (Last d) where
  x c := toG (tNode c)
  y u := toG (yNode u)
  z v := toG (zNode v)
  ix := toG.injective.comp tNode_inj
  iy := toG.injective.comp yNode_inj
  iz := toG.injective.comp zNode_inj

def invCircle (k : ℕ) (u : First d) : (Lane → G) ≃ (Lane → G) :=
  @inv₀Equiv G _ two_ne_zero_G (toG (fibrePt u).1) (toG (fibrePt u).2)
    (fun s => (1 + (toG (tNode (u, s))) ^ 2) ^ (lineDegree k * 2 + 2))
    (fun h => fibrePt_fst_ne_zero u (toG.injective (h.trans (map_zero toG).symm)))
    (fun h => fibrePt_snd_ne_zero u (toG.injective (h.trans (map_zero toG).symm)))
    (fun s => pow_ne_zero (lineDegree k * 2 + 2) (fun h => one_add_sq_ne_zero_M (tNode (u, s))
      (toG.injective (by simpa only [map_add, map_one, map_pow, map_zero] using h))))

def invLine (v : Last d) : (Lane → G) ≃ (Lane → G) :=
  @inv₁Equiv G _ two_ne_zero_G (toG (lineX v)) (toG (lineY v)) (toG (lineZ v))
    (fun h => lineX_ne_zero v (toG.injective (h.trans (map_zero toG).symm)))
    (fun h => lineY_ne_zero v (toG.injective (h.trans (map_zero toG).symm)))
    (fun h => lineZ_ne_zero v (toG.injective (h.trans (map_zero toG).symm)))

theorem parity_map {K₁ K₂ : Type} [Field K₁] [Field K₂] (φ : K₁ →+* K₂) (P : K₁[X]) :
    parity k K₂ (P.map φ) = φ (parity k K₁ P) := by
  rw [parity_apply, parity_apply, map_sum]
  refine sum_congr rfl fun m _ => ?_
  rw [coeff_map, φ.map_mul, φ.map_pow, φ.map_neg, φ.map_one]

def readCoeff (k : ℕ) (K : Type) [Field K] (P : K[X]) : Full k → K :=
  if h : ∃ c, (circlePoly k K).poly c = P then h.choose else 0

theorem readCoeff_circlePoly {K : Type} [Field K] (h2 : (2 : K) ≠ 0) (c : Full k → K) :
    readCoeff k K ((circlePoly k K).poly c) = c := by
  unfold readCoeff
  split_ifs with h
  · exact circlePoly_inj h2 h.choose_spec
  · exact (h ⟨c, rfl⟩).elim

theorem readCoeff_map {K₁ K₂ : Type} [Field K₁] [Field K₂]
    (h2₁ : (2 : K₁) ≠ 0) (h2₂ : (2 : K₂) ≠ 0) (φ : K₁ →+* K₂) (P : K₁[X]) (i : Full k) :
    readCoeff k K₂ (P.map φ) i = φ (readCoeff k K₁ P i) := by
  by_cases h : ∃ c : Full k → K₁, (circlePoly k K₁).poly c = P
  · obtain ⟨c, rfl⟩ := h
    rw [circlePoly_map, readCoeff_circlePoly h2₂, readCoeff_circlePoly h2₁]
  · have hnot : ¬ ∃ c : Full k → K₂, (circlePoly k K₂).poly c = P.map φ := by
      rintro ⟨c₂, hc₂⟩
      have hdeg : P.natDegree ≤ (4*(lineDegree k+1)) := by
        rw [← Polynomial.natDegree_map_eq_of_injective φ.injective, ← hc₂]
        exact circlePoly_natDegree c₂
      have hpar : parity k K₁ P = 0 := by
        apply φ.injective
        rw [← parity_map, ← hc₂, parity_circlePoly, map_zero]
      exact h (circlePoly_spans h2₁ P hdeg hpar)
    unfold readCoeff
    rw [dite_eq_right_iff.mpr (fun hc => (hnot hc).elim),
      dite_eq_right_iff.mpr (fun hc => (h hc).elim), Pi.zero_apply, Pi.zero_apply, map_zero]

def geometry (cfg : Config) (d : Depth) : IOP.Geometry cfg (Last d) M F G where
  b := bHom
  e := eHom
  t := tNode
  nodes := nodes d
  circle := circlePoly (cfg.n - 4) G
  line := middlePoly (cfg.n - 4) G
  last := tailPoly (cfg.n - 4) G
  inv₀ := invCircle (cfg.n - 4)
  inv₁ := invLine
  read := readCoeff (cfg.n - 4) F
  baseRead := readCoeff (cfg.n - 4) M
  parity := parity (cfg.n - 4) G

private theorem secondLocal (c : Middle k → G) (v : Last d) (a : Lane) :
    invLine v (fun i => ((middlePoly k G).poly c).eval (toG (yNode (v, i)))) a =
      ((tailPoly k G).poly (fun t => c (t, a))).eval (toG (zNode v)) := by
  refine middlePoly_localEval two_ne_zero_G
    (fun h => lineX_ne_zero v (toG.injective (h.trans (map_zero toG).symm)))
    (fun h => lineY_ne_zero v (toG.injective (h.trans (map_zero toG).symm)))
    (fun h => lineZ_ne_zero v (toG.injective (h.trans (map_zero toG).symm)))
    (fun k => toG (yNode (v, k)))
    (congrArg toG (yNode_fibre_0 v))
    (by rw [yNode_fibre_1, map_neg])
    (by rw [yNode_fibre_2, map_neg])
    (congrArg toG (yNode_fibre_3 v))
    (by simp only [lineZ, map_sub, map_mul, map_pow, map_ofNat, map_one])
    (by have := congrArg toG (double_lineY v)
        simpa only [map_sub, map_mul, map_pow, map_ofNat, map_one, map_neg] using this)
    (fun k => by
      have hD : (Dpoly G 2).eval (toG (yNode (v, k))) =
          8 * (toG (yNode (v, k))) ^ 4 - 8 * (toG (yNode (v, k))) ^ 2 + 1 := by
        simp only [Dpoly, dblPoly, eval_sub, eval_mul, eval_pow, eval_C, eval_X, eval_one]
        ring
      have hphi := congrArg toG (phi_eval_yNode v k)
      simpa only [hD, map_add, map_sub, map_mul, map_pow, map_ofNat, map_one] using hphi)
    c a

theorem codes (cfg : Config) (d : Depth) (wf : cfg.WF) :
    IOP.Codes cfg (geometry cfg d) := by
  let k := cfg.n - 4
  have shape : cfg.n = k + 4 := (Nat.sub_add_cancel wf.shape.1).symm
  have size : cfg.dO = 2^k * 16 := by rw [wf.rows, shape, pow_add, show (2:ℕ)^4 = 16 by omega]
  have a := wf.fold₀.2
  have b := wf.fold₁.2
  have e₁ : cfg.d₁ = lineDegree k := by unfold lineDegree; rw [pow_add]; omega
  have e₂ : cfg.d₂ = 2^k - 1 := by omega
  have e₀ : cfg.dO = 4*(lineDegree k + 1) := by rw [← e₁, a]
  refine ⟨fun _ => rfl, ?_, ?_, readCoeff_map two_ne_zero_M two_ne_zero_F bHom,
    parity_circlePoly, ?_, four_ne_zero_G⟩
  · rw [e₁, e₀]
    dsimp only [geometry, nodes]
    exact ⟨middlePoly_degree two_ne_zero_G, middlePoly_inj two_ne_zero_G,
      middlePoly_spans two_ne_zero_G, circlePoly_natDegree, fun c i j => firstLocal two_ne_zero_G toG i c j⟩
  · rw [e₂, e₁]
    dsimp only [geometry, nodes]
    exact ⟨tailPoly_degree two_ne_zero_G, tailPoly_inj two_ne_zero_G,
      tailPoly_spans two_ne_zero_G, middlePoly_degree two_ne_zero_G, secondLocal (d := d) (k := k)⟩
  · intro p hp hpar
    rw [e₀] at hp
    dsimp only [geometry] at hpar ⊢
    have hparF : parity k F p = 0 := by
      apply eHom.injective
      rw [← parity_map, hpar, map_zero]
    obtain ⟨c, rfl⟩ := circlePoly_spans two_ne_zero_F p hp hparF
    rw [readCoeff_circlePoly two_ne_zero_F, circlePoly_map]

theorem last_card (cfg : Config) (d : Depth) (wf : cfg.WF)
    (size : cfg.N₀ = 2^(d.val + 4)) : Fintype.card (Last d) = cfg.N₂ := by
  rw [pow_add, wf.fold₀.1, wf.fold₁.1] at size
  rw [Fintype.card_fin]
  omega

/-- Registration fixes the degree bounds. The domain size identifies
the last index type with the prescribed cardinality. -/
theorem registered_codes (cfg : Config) (d : Depth) (ok : cfg.withM31.ok128 = true)
    (size : cfg.N₀ = 2^(d.val + 4)) :
    IOP.Codes cfg.withM31 (geometry cfg.withM31 d) ∧ Fintype.card (Last d) = cfg.N₂ := by
  have wf := (Config.ok128_sound ok).1
  exact ⟨codes _ d wf, last_card cfg.withM31 d wf size⟩

#print axioms registered_codes
#print axioms codes
#print axioms last_card
end StarkGen.Domain
