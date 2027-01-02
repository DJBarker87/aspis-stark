import StarkGen.FiatShamir.Discharge.Attempts
import StarkGen.FiatShamir.Discharge.Packing

/-! Consequences of successful OOD sampling. At a served draw the
successful counter selects exactly the scheduled parameter. -/
open V2.Sound V2.Sound.RO
open V2.Sound.Record (excluded)
open StarkGen.Bytecode StarkGen.Domain
open scoped Classical V2.Sound.Concrete
noncomputable section
namespace StarkGen.FiatShamir.Discharge.Rust

theorem successful_map {X Y : Type} {f : X → Option Y} {xs : List X} {ys : List Y}
    (h : xs.mapM f = some ys) :
    ys.length = xs.length ∧ ∀ i (hi : i < xs.length), ∃ y, f xs[i] = some y ∧ ys[i]? = some y := by
  induction xs generalizing ys with
  | nil =>
    simp at h
    subst ys
    simp
  | cons x xs ih =>
    rw [List.mapM_cons] at h
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨y,hy,zs,hz,h⟩ := h
    have e : y :: zs = ys := Option.some.inj h
    subst ys
    obtain ⟨le,rel⟩ := ih hz
    refine ⟨by simp [le],?_⟩
    rintro (_|i) hi
    · exact ⟨y,hy,rfl⟩
    · simpa using rel i (by simpa using hi)

theorem packed_id {X Y : Type} {n : ℕ} (f : X → Option Y) (x : Fin n → X)
    {y : Fin n → Y} (h : pack f (Equiv.refl _) x = some y) (i : Fin n) :
    f (x i) = some (y i) := by
  unfold pack at h
  split at h
  · rename_i ok
    cases Option.some.inj h
    exact (ok i).choose_spec
  · contradiction

theorem outside_at {n : ℕ} (request : ℕ → Option Digest) (x : Fin n → Digest)
    (served : ∀ i : Fin n, ∀ b, request i.val = some b → b = x i)
    (pt : F × F) (k : UInt8) (ok : retry request (circlePoint ∘ ordinarySampleF) n 0 = some (pt,k))
    (t : Outside excluded) (coin : outsideDraw excluded ordinarySampleF n x = some t) :
    pt = parameter t := by
  obtain ⟨v,hv,e⟩ := retry_spec request (circlePoint ∘ ordinarySampleF)
    excluded ordinarySampleF parameter
    (fun b h => by rw [Function.comp_apply,circle_draw,dite_eq_left h])
    (fun b h => by rw [Function.comp_apply,circle_draw,dite_eq_right h])
    n 0 x (by simpa using served) pt k ok
  exact e.trans (congrArg parameter (Option.some.inj (hv.symm.trans coin)))

theorem outside_list {n k : ℕ} (request : ℕ → ℕ → Option Digest) (x : Fin n → Fin k → Digest)
    (served : ∀ (j : Fin n) (i : Fin k) b, request j.val i.val = some b → b = x j i)
    (hits : List ((F × F) × UInt8))
    (ok : (List.range n).mapM (fun j =>
      retry (request j) (circlePoint ∘ ordinarySampleF) k 0) = some hits)
    (t : Fin n → Outside excluded)
    (coin : pack (outsideDraw excluded ordinarySampleF k) (Equiv.refl _) x = some t) :
    hits.map Prod.fst = List.ofFn (parameter ∘ t) := by
  obtain ⟨len,rel⟩ := successful_map ok
  rw [List.length_range] at len
  apply List.ext_getElem
  · simp [len]
  · intro i h h'
    let j : Fin n := ⟨i,by simpa using h'⟩
    obtain ⟨⟨pt,c⟩,hit,e⟩ := rel i (by simpa using h')
    rw [List.getElem_range] at hit
    have hv := outside_at (request i) (x j) (served j) pt c hit (t j)
      (packed_id _ _ coin j)
    rw [List.getElem?_eq_getElem (by simpa using h)] at e
    rw [List.getElem_map,Option.some.inj e,List.getElem_ofFn]
    exact hv

theorem nodup_points {n : ℕ} (t : Fin n → Outside excluded)
    (nd : (List.ofFn (parameter ∘ t)).Nodup) :
    ∀ i j, i ≠ j → (t i).val ≠ (t j).val := by
  intro i j ne h
  apply ne
  exact List.nodup_ofFn.mp nd (congrArg parameter (Subtype.ext h : t i = t j))

variable (d : Description) (reg : Registered d)
local notation "c" => cfgOf d
local notation "D₀" => geometry (cfgOf d) (depthOf d reg)
local instance : Nonempty (StarkGen.Sample c (Last (depthOf d reg))) := sample_exists d reg

theorem grouped_outside (hash : Hash) (x : GenRaw (genSchedule d reg fieldEnum))
    (s a last : Digest) (row : ℕ) (record : Bytes) (z : List (F × F))
    (absorb : hash (semanticInput s row record) = some a)
    (served : ∀ (j : Fin d.protocol.oodPoints) (i : Fin d.protocol.oodMaxAttempts) b,
      hash (octets a ++ [1,j.val.toUInt8,i.val.toUInt8]) = some b → b = x .ood j i)
    (ok : sampleOOD d s row record hash = some (last,z))
    (w : StarkGen.IOP.Coins c D₀ excluded) (coin : genGrouped (packing d reg) .ood x = some (w .ood)) :
    z = List.ofFn (parameter ∘ (w .ood : Fin (cfgOf d).k → Outside excluded)) ∧
      ∀ i j : Fin (cfgOf d).k, i ≠ j →
        StarkGen.IOP.points c D₀ excluded w i ≠ StarkGen.IOP.points c D₀ excluded w j := by
  unfold sampleOOD at ok
  rw [Option.bind_eq_bind, Option.bind_eq_some_iff] at ok
  obtain ⟨a',ha,ok⟩ := ok
  rw [Option.some.inj (ha.symm.trans absorb), Option.bind_eq_bind,
    Option.bind_eq_some_iff] at ok
  obtain ⟨hits,h,ok⟩ := ok
  have e := outside_list (fun j i => hash (octets a ++ [1,j.toUInt8,i.toUInt8]))
    (x .ood : Fin d.protocol.oodPoints → Fin d.protocol.oodMaxAttempts → Digest)
    served hits h (w .ood) coin
  have nd : (hits.map Prod.fst).Nodup := by
    by_contra hn
    simp [guard,hn] at ok
  have he : hits.map Prod.fst = z := by
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at ok
    obtain ⟨_,_,_,_,out⟩ := ok
    exact (Prod.mk.inj (Option.some.inj out)).2
  exact ⟨he.symm.trans e,nodup_points _ (e ▸ nd)⟩

#print axioms outside_at
#print axioms outside_list
#print axioms grouped_outside
end StarkGen.FiatShamir.Discharge.Rust
