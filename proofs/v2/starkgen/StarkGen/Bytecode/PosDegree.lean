import StarkGen.Bytecode.Degree

open Finset
noncomputable section
namespace StarkGen.Bytecode

variable {E : Type} [Field E] {j : ℕ} {a b : Deg} {t : E → St E}

def StateBound (j : ℕ) (a : Deg) (t : E → St E) := ∀ i, Bd j a (fun x => t x i)

theorem StateBound.extL (h : StateBound j a t) :
    StateBound j a (fun x => Bytecode.extL (t x)) := by
  have hm (g : Fin 6) (k : Fin 4) : Bd j a (fun x => m4At (t x) g k) := by
    have h0 := h (lane g 0)
    have h1 := h (lane g 1)
    have h2 := h (lane g 2)
    have h3 := h (lane g 3)
    fin_cases k
    · exact (((h0.scale 2).plus (h1.scale 3)).plus h2).plus h3
    · exact ((h0.plus (h1.scale 2)).plus (h2.scale 3)).plus h3
    · exact ((h0.plus h1).plus (h2.scale 2)).plus (h3.scale 3)
    · exact (((h0.scale 3).plus h1).plus h2).plus (h3.scale 2)
  intro i
  unfold Bytecode.extL
  exact (hm _ _).plus (Bd.sum fun g _ => hm g _)

theorem StateBound.intRound (P : Poseidon2) {y : E → E} (ht : StateBound j a t) (hy : Bd j b y) :
    StateBound j (dmax (dscale b 5) a) (fun x => Bytecode.intRound P (t x) (y x)) := by
  have hv : StateBound j (dmax (dscale b 5) a) (fun x => Function.update (t x) 0 (sbox (y x))) := by
    intro i
    by_cases hi : i = 0
    · subst i; simp only [Function.update_self]; exact (hy.pow 5).left a
    · simp only [Function.update_of_ne hi]; exact (ht i).right _
  have hs := Bd.sum (s := univ) (v := fun x => Function.update (t x) 0 (sbox (y x))) fun i _ => hv i
  intro i
  simp only [Bytecode.intRound, intL]
  split
  · exact hs.minus ((hv i).scale 2)
  · exact hs.plus ((hv i).scale _)

theorem StateBound.full {c : E → St E} (ht : StateBound j a t) (hc : StateBound j b c) :
    StateBound j (dscale (dmax a b) 5) (fun x => fullStep (c x) (t x)) :=
  StateBound.extL (t := fun x i => sbox (t x i + c x i)) fun i => ((ht i).add (hc i)).pow 5

theorem StateBound.fixed (ht : StateBound j a t) (c : St E) :
    StateBound j (dscale a 5) (fun x => fullStep c (t x)) :=
  StateBound.extL (t := fun x i => sbox (t x i + c i)) fun i => ((ht i).plus (Bd.const _)).pow 5

theorem StateBound.pack (ht : StateBound j a t) (ξ : E) (k : Fin 6) :
    Bd j a (fun x => packed ξ (t x) k) :=
  Bd.pack ξ (ht _) (ht _) (ht _) (ht _)

set_option maxHeartbeats 800000 in
/-- The output-specific bound in section 6, including all three quad residuals. -/
theorem pos2_degree (P : Poseidon2) (ξ : E) (z s x : E → St E) (u : E → Fin 3 → E)
    (blk : E → E) (loc : E → Fin 16 → E) (rate : ℕ)
    (za z0 xr sa bl : Deg) (ud ld : ℕ → Deg)
    (hz : StateBound j za z) (hz0 : Bd j z0 (fun t => z t 0))
    (hx : ∀ i : Fin 24, i.val < rate → Bd j xr (fun t => x t i))
    (hs : StateBound j sa s) (hu : ∀ i : Fin 3, Bd j (ud i.val) (fun t => u t i))
    (hb : Bd j bl blk) (hl : ∀ i : Fin 16, Bd j (ld i.val) (fun t => loc t i)) (g : Fin 7) :
    Bd j (pos2Deg za z0 xr sa ud bl ld g.val)
      (fun t => pos2Out P ξ (z t) (s t) (x t) (u t) (blk t) (loc t) rate g) := by
  let cf := dmaxL ([1,9,10].map ld)
  let cq := dmaxL ([2,3,4,5].map ld)
  let cd := dmaxL ([6,7,8].map ld)
  have hloc (l : List ℕ) (i : Fin 16) (h : i.val ∈ l) :
      Bd j (dmaxL (l.map ld)) (fun t => loc t i) :=
    (hl i).mono (le_dmaxL (List.mem_map.mpr ⟨_, h, rfl⟩) _)
  have lf := hloc [1,9,10]
  have lq := hloc [2,3,4,5]
  have ldbl := hloc [6,7,8]
  have h1 := lf 1 (by simp)
  have h9 := lf 9 (by simp)
  have h10 := lf 10 (by simp)
  have h2 := lq 2 (by simp)
  have h3 := lq 3 (by simp)
  have h4 := lq 4 (by simp)
  have h5 := lq 5 (by simp)
  have h6 := ldbl 6 (by simp)
  have h7 := ldbl 7 (by simp)
  have h8 := ldbl 8 (by simp)
  have hq (k : ℕ) : Bd j cq (fun t => posQ P (loc t) k) :=
    (((h2.times _).plus (h3.times _)).plus (h4.times _)).plus (h5.times _)
  have ht1 := hz.intRound P (hz0.add (hq 0))
  have ht2 := ht1.intRound P ((hu 0).add (hq 1))
  have ht3 := ht2.intRound P ((hu 1).add (hq 2))
  have wq := ((h2.plus h3).plus h4).plus h5
  simp only [pos2Out, pos2Deg]
  split
  · rename_i hg
    let k : Fin 6 := ⟨g.val,hg⟩
    have hlead : StateBound j (dmax za xr)
        (fun t i => if i.val < rate then z t i + x t i else z t i) := by
      intro i
      simp only
      split
      · exact (hz i).add (hx i ‹_›)
      · exact (hz i).left _
    have lead := (hlead.extL.fixed (rcI P 0)).fixed (rcI P 1)
    have hc1 : StateBound j cf (fun t => posC₁ P (loc t)) :=
      fun i => ((h1.times _).plus (h9.times _)).plus (h10.times _)
    have hc2 : StateBound j cf (fun t => posC₂ P (loc t)) :=
      fun i => ((h1.times _).plus (h9.times _)).plus (h10.times _)
    have full := (hz.full hc1).full hc2
    have quad := ht3.intRound P ((hu 2).add (hq 3))
    have he : Bd j cd (fun t => posE P (loc t)) :=
      ((h6.times _).plus (h7.times _)).plus (h8.times _)
    have ho : Bd j cd (fun t => posO P (loc t)) :=
      ((h6.times _).plus (h7.times _)).plus (h8.times _)
    have hd1 := hz.intRound P (hz0.add he)
    have dbl := hd1.intRound P ((hd1 0).add ho)
    have target := hs.pack ξ k
    have wl := (hl 0).mul (target.sub (lead.pack ξ k))
    have wf := ((h1.plus h9).plus h10).mul (target.sub (full.pack ξ k))
    have wquad := wq.mul (target.sub (quad.pack ξ k))
    have wd := ((h6.plus h7).plus h8).mul (target.sub (dbl.pack ξ k))
    exact hb.mul (((wl.add wf).add wquad).add wd)
  · have r1 := (hu 0).sub (ht1 0)
    have r2 := (hu 1).sub (ht2 0)
    have r3 := (hu 2).sub (ht3 0)
    exact hb.mul (wq.mul (Bd.pack ξ (r1.left _) ((r2.left _).right _) ((r3.right _).right _) (Bd.const 0)))

#print axioms pos2_degree
end StarkGen.Bytecode
