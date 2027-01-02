import StarkGen.FiatShamir.Discharge.Outside
import StarkGen.FiatShamir.Discharge.ClaimReads

/-! Successful checks of the five supplied inverses at a sampled fibre. -/
open V2.Sound V2.Sound.RO
open V2.Sound.RO.Exchange.Payload (word)
open V2.ZK.Honest.Trial.Domain (power rev)
open StarkGen.Bytecode StarkGen.Domain
open scoped Classical V2.Sound.Concrete
noncomputable section
namespace StarkGen.FiatShamir.Discharge.Rust

theorem fibre_point (d : Description) (reg : Registered d) (u : First (depthOf d reg)) :
    fibrePoint (d.shape.n+d.protocol.logBlowup) (idx u) = fibrePt u := by
  have lo : 4 ≤ d.shape.n := (StarkGen.Config.ok128_sound reg.2.2).1.shape.1
  have hi := depth_bound d reg
  let L := d.shape.n + d.protocol.logBlowup
  have e₁ : 30-L = 26-(depthOf d reg).val := by unfold L depthOf; dsimp; omega
  have e₂ : 32-L = 26-(depthOf d reg).val + 2 := by unfold L depthOf; dsimp; omega
  have e₃ : L-2 = (depthOf d reg).val + 2 := by unfold L depthOf; dsimp; omega
  unfold fibrePoint fibrePt fibreExp scale
  apply congrArg power
  rw [e₁,e₂,e₃,pow_add]
  ring

private def hint (bytes : Bytes) (i : ℕ) (q : M × ℕ) : Option M := do
  let w := word bytes (20*i+4*q.2)
  guard (w < p ∧ (w:M)*q.1 = 1)
  return (w:M)

private theorem hint_value {bytes : Bytes} {i k : ℕ} {x y : M}
    (h : hint bytes i (x,k) = some y) : y = x⁻¹ := by
  unfold hint at h
  simp only [Option.bind_eq_bind,Option.bind_eq_some_iff] at h
  obtain ⟨_,hg,he⟩ := h
  cases Option.some.inj he
  refine eq_inv_of_mul_eq_one_left ?_
  by_contra hn
  simp [guard,hn] at hg

private theorem hint_list {bytes : Bytes} {i : ℕ} {xs ys : List M}
    (h : xs.zipIdx.mapM (hint bytes i) = some ys) :
    ys = xs.map (·⁻¹) := by
  obtain ⟨len,each⟩ := successful_map h
  apply List.ext_getElem
  · simpa using len
  · intro j hj hj'
    obtain ⟨v,hv,eq⟩ := each j (by omega)
    rw [List.getElem_zipIdx] at hv
    rw [List.getElem?_eq_getElem hj] at eq
    rw [Option.some.inj eq,List.getElem_map]
    exact hint_value hv

theorem geometry_row (d : Description) (reg : Registered d)
    (qs : List ℕ) (hints : Bytes) (geo : Geometry)
    (ok : checkedGeometry d qs hints = some geo)
    (j : Fin (cfgOf d).q) (u : First (depthOf d reg)) (hq : qs.getD j.val 0 = idx u) :
    geo.inverses.getD j.val [] =
      [(fibrePt u).1⁻¹,(fibrePt u).2⁻¹,(lineX u.1)⁻¹,(lineY u.1)⁻¹,(lineZ u.1)⁻¹] ∧
    geo.lineZ.getD j.val 0 = lineZ u.1 := by
  unfold checkedGeometry at ok
  simp only [Option.bind_eq_bind,Option.bind_eq_some_iff] at ok
  obtain ⟨_,_,rows,hm,he⟩ := ok
  cases Option.some.inj he
  obtain ⟨_,each⟩ := successful_map hm
  obtain ⟨⟨vs,z⟩,h,e⟩ := each j.val (by rw [List.length_range]; exact j.isLt)
  have lx : idx u / 4 * 4 = idx (d := depthOf d reg) (u.1,0) := by
    unfold idx
    have := u.2.isLt
    change (4*u.1.val+u.2.val)/4*4 = 4*u.1.val+0
    omega
  have ly : idx u / 4 * 4 + 3 = idx (d := depthOf d reg) (u.1,3) := by rw [lx]; rfl
  rw [List.getElem_range,hq,ly,lx] at h
  simp only [fibre_point,Option.bind_eq_some_iff] at h
  obtain ⟨_,_,inv,hi,he⟩ := h
  cases Option.some.inj he
  have ht := hint_list (bytes := hints) (i := j.val) (xs :=
    [(fibrePt u).1,(fibrePt u).2,lineX u.1,lineY u.1,lineZ u.1]) (ys := vs) hi
  simp only [List.getD,List.getElem?_map,e,Option.map_some,Option.getD_some]
  exact ⟨ht,rfl⟩

#print axioms fibre_point
#print axioms geometry_row
end StarkGen.FiatShamir.Discharge.Rust
