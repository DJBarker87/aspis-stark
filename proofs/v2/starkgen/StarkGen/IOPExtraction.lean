import StarkGen.IOPCore

/-!
# Layer 6b, part 8: extraction of a witness and the guarantee, for any configuration

The counterparts of `Sound/Extraction.lean` and of the `Generic` section of
`Sound/Guarantee.lean`. The extractor keeps the first `d₁ + 1` successful
first-line positions of a scan (V2: 256 = 255 + 1), interpolates each base
column in the first line basis and checks the relation. The relation has
`width` row lanes, read through an injection `lane : Fin width ↪ Fin lanes`
into the AIR lanes (V2: the first 31 of 33, `Fin.castLEEmb`).

Statement classes: `extract`, `checked`, `read_trace`, `extract_solution`,
`extraction`, `inclusion`, `no_witness` are model theorems about one tape;
`guarantee` is the composed model theorem.
-/

open Polynomial Finset
open scoped Classical
open V2.Sound
open V2.Sound.IOP (dot boundary fold dual channels Basis Block Lane foldIn Recorded keep unpack)

set_option linter.unusedSectionVars false
noncomputable section
namespace StarkGen.IOP

variable {B E K I J : Type} [Field B] [Field E] [Field K]
variable (cfg : Config)

abbrev Witness (B : Type) := Fin cfg.base → Row cfg → B

/-- The scan may visit the fibres in any order, without replacement. -/
structure Scan (I₂ : Type) [Fintype I₂] where
  order : List (Line₁ I₂)
  distinct : order.Nodup
  all : order.toFinset = univ

def takeGood [DecidableEq I] (l : List I) (S : Finset I) (k : ℕ) :=
  ((l.filter fun i => decide (i ∈ S)).take k).toFinset

theorem select [Fintype I] [DecidableEq I] (l : List I) (nd : l.Nodup)
    (all : l.toFinset = univ) (S : Finset I) {k : ℕ} (h : k ≤ S.card) :
    takeGood l S k ⊆ S ∧ (takeGood l S k).card = k := by
  let good := l.filter fun i => decide (i ∈ S)
  have eq : good.toFinset = S := by
    ext i
    have mem : i ∈ l := List.mem_toFinset.mp (all.symm ▸ mem_univ i : i ∈ l.toFinset)
    simp [good, mem]
  have hn : good.Nodup := nd.filter _
  have size := List.toFinset_card_of_nodup hn
  rw [eq] at size
  refine ⟨fun i hi => ?_, ?_⟩
  · rw [← eq]
    exact List.mem_toFinset.mpr (List.mem_of_mem_take (List.mem_toFinset.mp hi))
  · change (good.take k).toFinset.card = _
    rw [List.toFinset_card_of_nodup (hn.take), List.length_take, min_eq_left (h.trans_eq size)]

variable {I₂ : Type} [Fintype I₂] (D : Geometry cfg I₂ B E K) (A : Air cfg I₂ E K)
  (m : Finset E) [Nonempty (Outside m)] [Nonempty (Sample cfg I₂)]
  [Fintype E] [Fintype K] (T : Messages cfg I₂ B E K) (w : Coins cfg D m)
variable (p : Strategy (Game cfg D m))

variable (scan : Scan I₂) (perm : Row cfg ≃ Row cfg)

def saved := takeGood scan.order (support cfg D m T w) (cfg.d₁ + 1)

def observation (j : Fin cfg.base) (k : Fin 4) (i : Line₁ I₂) : K :=
  D.inv₀ i (fun a => D.e (D.b (T.base (i, a) j))) k

/-- The unique solution in the first line basis. On singular input the
total inverse has an arbitrary value, so the caller checks the AIR. -/
def solve (S : Finset (Line₁ I₂)) (j : Fin cfg.base) (k : Fin 4) : Mid cfg → K :=
  Function.invFun D.line.poly (Lagrange.interpolate S D.nodes.y (observation cfg D T j k))

def decode (S : Finset (Line₁ I₂)) : Witness cfg B :=
  fun j r => Function.invFun (D.e.comp D.b) (solve cfg D T S j r.2 r.1)

def liftTrace (a : Witness cfg B) : BaseTrace cfg E := fun j r => D.b (a j r)
def unpermute (a : Witness cfg B) : Witness cfg B := fun j i => a j (perm i)

attribute [local irreducible] support

theorem solve_eq (wf : cfg.WF) (C : Codes cfg D) {v} (s : Solution cfg D A m T w v)
    {S : Finset (Line₁ I₂)} (sub : S ⊆ support cfg D m T w) (size : S.card = cfg.d₁ + 1)
    (j : Fin cfg.base) (k : Fin 4) :
    solve cfg D T S j k = fun i => D.e (trace cfg D v j (i, k)) := by
  have hj : j.val < cfg.cols := lt_trans j.isLt wf.base_lt
  let c := fun i => D.e (trace cfg D v j i)
  let u := fun i => c (i, k)
  have hit (i : Line₁ I₂) (hi : i ∈ S) :
      (D.line.poly u).eval (D.nodes.y i) = observation cfg D T j k i := by
    rw [show (D.line.poly u).eval (D.nodes.y i) = _ from (C.first.localEval c i k).symm]
    have he : D.circle.poly c = (v ⟨j.val, hj⟩).map D.e := by
      show D.circle.poly (fun i => D.e (trace cfg D v j i)) = _
      simp only [trace_eq cfg D v j hj]
      exact s.code ⟨j.val, hj⟩
    rw [he]
    have vals (a : Fin 4) : ((v ⟨j.val, hj⟩).map D.e).eval (D.nodes.x (i, a)) =
        D.e (D.b (T.base (i, a) j)) := by
      rw [C.coord, eval_map_apply, s.samples (i, a) (show (i, a) ∈ children (support cfg D m T w) by
        unfold children
        rw [mem_product]
        exact ⟨sub hi, mem_univ _⟩), word_base cfg D T (i, a) j hj]
    unfold observation
    simp only [vals]
  have degree : (D.line.poly u).degree < ↑S.card := by
    rw [size]
    exact degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.mpr
      ((C.first.degree u).trans_lt (Nat.lt_succ_self _)))
  have eq := Lagrange.eq_interpolate_of_eval_eq _ D.nodes.iy.injOn degree hit
  unfold solve
  rw [← eq, Function.leftInverse_invFun C.first.injective]

theorem read_trace (wf : cfg.WF) (C : Codes cfg D) {v} (s : Solution cfg D A m T w v)
    {S : Finset (Line₁ I₂)} (sub : S ⊆ support cfg D m T w) (size : S.card = cfg.d₁ + 1) :
    liftTrace cfg D (decode cfg D T S) = trace cfg D v := by
  obtain ⟨a, ha⟩ := s.base
  ext j i
  unfold liftTrace decode
  simp only [solve_eq cfg D A m T w wf C s sub size, Prod.mk.eta, ha]
  exact congrArg D.b (Function.leftInverse_invFun (D.e.comp D.b).injective (a j i))

/-- Statement-dependent equations on unpermuted trace columns: `width` row
lanes (V2: seven permutation and 24 payment constraints, `width = 31`) and
the copy differences. Relation lane `j` is AIR lane `lane j`. -/
structure Relation (B E : Type) [Field E] where
  width : ℕ
  lane : Fin width ↪ Fin cfg.lanes
  lanes : Witness cfg B → Row cfg → Fin width → E
  copies : Witness cfg B → Fin cfg.links → E[X]

variable (R : Relation cfg B E)

def Valid (a : Witness cfg B) := (∀ i j, R.lanes a i j = 0) ∧ ∀ i, R.copies a i = 0

/-- The public row functions agree with the relation lanes independently
of helper and mask data. Copy differences depend on the base trace alone. -/
structure RowLayout : Prop where
  rows : ∀ z (t : Trace cfg E) (a : Witness cfg B),
    (∀ j i, baseOf cfg t j i = D.b (a j i)) →
    ∀ i j, R.lanes (unpermute cfg perm a) i j = A.rows z t (perm i) (R.lane j)
  copies : ∀ a, R.copies (unpermute cfg perm a) = A.link (liftTrace cfg D a)

def extract : Option (Witness cfg B) :=
  let S := saved cfg D m T w scan
  let a := unpermute cfg perm (decode cfg D T S)
  if S.card = cfg.d₁ + 1 ∧ Valid cfg R a then some a else none

theorem checked {a} (h : extract cfg D m T w scan perm R = some a) : Valid cfg R a := by
  unfold extract at h
  dsimp only at h
  split at h
  · rename_i ha
    exact (Option.some.inj h) ▸ ha.2
  · contradiction

theorem extract_solution (wf : cfg.WF) (C : Codes cfg D) (air : RowLayout cfg D A perm R) {v}
    (s : Solution cfg D A m T w v) :
    ∃ a, extract cfg D m T w scan perm R = some a ∧ Valid cfg R a ∧
      ∀ j i, D.b (a j i) = trace cfg D v j (perm i) := by
  let S := saved cfg D m T w scan
  obtain ⟨sub, size⟩ := select scan.order scan.distinct scan.all (support cfg D m T w)
    ((Nat.succ_le_of_lt wf.d₁_lt).trans s.folds.size)
  have eq : liftTrace cfg D (decode cfg D T S) = trace cfg D v :=
    read_trace cfg D A m T w wf C s sub size
  have hb : ∀ k r, baseOf cfg (data cfg D v) k r = D.b (decode cfg D T S k r) := by
    intro k r
    have hk : k.val < cfg.cols := lt_trans k.isLt wf.base_lt
    have e := congrFun (congrFun eq k) r
    rw [trace_eq cfg D v k hk r] at e
    rw [baseOf_eq cfg _ k hk]
    exact e.symm
  let a := unpermute cfg perm (decode cfg D T S)
  have valid : Valid cfg R a := by
    constructor
    · intro i j
      rw [show R.lanes a i j = _ from air.rows (w .copy) (data cfg D v) (decode cfg D T S) hb i j]
      exact unpack (s.rows.1 _) _
    · intro i
      show R.copies (unpermute cfg perm (decode cfg D T S)) i = 0
      rw [air.copies, eq]
      exact s.links i
  exact ⟨a, if_pos ⟨size, valid⟩, valid, fun j i => congrFun (congrFun eq j) (perm i)⟩

theorem extraction {bits layout slots} (wf : cfg.WF) (C : Codes cfg D)
    (air : RowLayout cfg D A perm R)
    (laws : Identities cfg D A m T w p bits layout slots) (acc : Accept cfg D A m T w)
    (outside : w ∉ modelFailure cfg D m p) :
    ∃ a, extract cfg D m T w scan perm R = some a ∧ Valid cfg R a := by
  obtain ⟨v, s⟩ := core cfg D A m T w p bits layout slots wf C laws acc outside
  obtain ⟨a, ha, hv, _⟩ := extract_solution cfg D A m T w scan perm R wf C air s
  exact ⟨a, ha, hv⟩

/-! ## The guarantee (the `Generic` section of `Sound/Guarantee.lean`) -/

/-- An acceptance must have a unique pinned tuple, correct claims, and a
valid trace extracted from the same tuple. None of the event tables enter
this predicate. -/
def Unexplained :=
  Accept cfg D A m T w ∧ ¬ ∃ v a, Solution cfg D A m T w v ∧
    extract cfg D m T w scan perm R = some a ∧ Valid cfg R a ∧
      ∀ j i, D.b (a j i) = trace cfg D v j (perm i)

theorem inclusion (wf : cfg.WF) {bits layout slots} (C : Codes cfg D)
    (rows : RowLayout cfg D A perm R)
    (laws : Identities cfg D A m T w p bits layout slots)
    (bad : Unexplained cfg D A m T w scan perm R) : w ∈ modelFailure cfg D m p := by
  by_contra h
  obtain ⟨v, hv⟩ := core cfg D A m T w p bits layout slots wf C laws bad.1 h
  obtain ⟨a, ha⟩ := extract_solution cfg D A m T w scan perm R wf C rows hv
  exact bad.2 ⟨v, a, hv, ha⟩

theorem no_witness (acc : Accept cfg D A m T w) (empty : ¬ ∃ a, Valid cfg R a) :
    Unexplained cfg D A m T w scan perm R := by
  refine ⟨acc, ?_⟩
  rintro ⟨_, a, _, _, ha, _⟩
  exact empty ⟨a, ha⟩

attribute [local irreducible] modelFailure

/-- Composed model theorem. For any well-formed configuration, prover,
strategy, codes, row layout and identities, an unexplained acceptance has
probability at most `ErrorBound cfg`. The proximity premise for the three
codes is a hypothesis here and is discharged in `StarkGen/IOPClosed.lean`. -/
theorem guarantee (P : Prover cfg D m) (wf : cfg.WF) {bits layout slots}
    (C : Codes cfg D) (rows : RowLayout cfg D A perm R)
    (laws : ∀ r, Identities cfg D A m (run cfg D m P r) r p bits layout slots)
    (p₀ : Prox K cfg.N₀ cfg.dO cfg.T₀ 1 cfg.K₀) (p₁ : Prox K cfg.N₁ cfg.d₁ cfg.T₁ 3 cfg.K₁)
    (p₂ : Prox K cfg.N₂ cfg.d₂ cfg.T₂ 3 cfg.K₂) (len : Fintype.card I₂ = cfg.N₂)
    (ha : 1 / (Fintype.card E : ℚ) ≤ cfg.a) (hb : 1 / (Fintype.card K : ℚ) ≤ cfg.b)
    (hc : 1 / (Fintype.card (Outside m) : ℚ) ≤ cfg.c) :
    prob (event fun r : Coins cfg D m =>
      Unexplained cfg D A m (run cfg D m P r) r scan perm R) ≤ ErrorBound cfg :=
  (bind_event (fun r => Unexplained cfg D A m (run cfg D m P r) r scan perm R)
    (modelFailure cfg D m p)
    (fun r => inclusion cfg D A m (run cfg D m P r) r p scan perm R wf C rows (laws r))).trans
    (model_bound cfg D m p wf p₀ p₁ p₂ len ha hb hc)

#print axioms select
#print axioms checked
#print axioms read_trace
#print axioms extract_solution
#print axioms extraction
#print axioms inclusion
#print axioms no_witness
#print axioms guarantee

end StarkGen.IOP
