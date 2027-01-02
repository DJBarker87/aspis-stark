import StarkGen.IOPExtraction
import StarkGen.V2Transcript
import Sound.Guarantee

/-!
# The V2 payment model as an instance of the parametric extraction chain: translations

The V2 objects of `Sound/Decision.lean` to `Sound/Extraction.lean` are mapped
to the parametric objects at the configuration `v2`:

* `nodesOf`, `geo : V2 Geometry → Geometry v2 (Fin 524288)`, `airOf`
  (the out-of-domain points `Triple E` become `Fin 3 → E`), `msgsOf`,
  `linksOf`, `relOf` (width 31), `scanOf`, `slotsV2` (lanes 31, 32 and sums
  `(0, 1)`, `(2, 3)`);
* the tape equivalence `tapeEquiv`, which pairs a V2 tape with a permutation
  of the query positions. The fixed V2 enumeration uses the identity.
  The OOD draw uses `tripleEquiv`;
* `stratTo` and `proverTo`, which read the V2 strategy and prover through
  the inverse history map, with the message conversions `ofV2`, `candOfV2`,
  `batchOfV2`, `foldOfV2` of layers 1 to 4.

All other types coincide definitionally (`Fin 29 = Fin (30 - 1)`,
`Fin 7 = Fin (4 + 3)`, `Fin 64 = Fin (2^(10-4))`, ...). The definitions that
differ propositionally are the affine batch (`batch_v2`, V2 writes it with
`Fin.succ`), the contraction (`contract_v2`), the trace read
(`trace_to`), chains (`chainN_of_chain`) and the out-of-domain pins. From
these, `accept_to`, `codes_to`, `rowLayout_to` and `identities_to` carry the V2
hypotheses to the parametric ones.

Statement class: definitions and translation lemmas (deterministic).
-/

open Polynomial Finset
open scoped Classical
open V2.Sound

set_option linter.unusedSectionVars false
set_option maxHeartbeats 400000
noncomputable section
namespace StarkGen.IOP.AtV2

instance sampleV2 : Nonempty (Sample v2 (Fin 524288)) := V2.Sound.sample_nonempty

variable {B E K : Type} [Field B] [Field E] [Field K]

def nodesOf (x : V2.Sound.Nodes K) : Nodes K (Fin 524288) := ⟨x.x, x.y, x.z, x.ix, x.iy, x.iz⟩

def geo (D : V2.Sound.IOP.Geometry B E K) : Geometry v2 (Fin 524288) B E K where
  b := D.b
  e := D.e
  t := D.t
  nodes := nodesOf D.nodes
  circle := D.circle
  line := D.line
  last := D.last
  inv₀ := D.inv₀
  inv₁ := D.inv₁
  read := D.read
  baseRead := D.baseRead
  parity := D.parity

def airOf (A : V2.Sound.IOP.Air E K) : Air v2 (Fin 524288) E K where
  terminal := A.terminal
  weight := fun r pts => A.weight r (pts ⟨0, by decide⟩, pts ⟨1, by decide⟩, pts ⟨2, by decide⟩)
  inactive := A.inactive
  finalEval := A.finalEval
  queryWeight := A.queryWeight
  rows := A.rows
  sums := A.sums
  maskTotal := A.maskTotal
  link := A.link

def msgsOf (T : V2.Sound.IOP.Messages B E K) : Messages v2 (Fin 524288) B E K :=
  ⟨T.base, T.mask, T.helpers, T.total, T.semantic, T.answers, T.inactive, T.first, T.V,
    T.second, T.final, T.certificate⟩

def linksOf (L : V2.Sound.IOP.Links E) : Links v2 E := ⟨L.enabled, L.src, L.dst, L.shared, L.tags⟩

def relOf (R : V2.Sound.IOP.Relation B E) : Relation v2 B E := ⟨31, Fin.castLEEmb (by decide), R.lanes, R.copies⟩

def scanOf (s : V2.Sound.IOP.Scan) : Scan (Fin 524288) := ⟨s.order, s.distinct, by convert s.all⟩

/-- V2's LogUp lanes 31, 32 and helper sums `(0, 1)`, `(2, 3)`. -/
def slotsV2 : LogUpSlots v2 :=
  ⟨⟨31, by decide⟩, ⟨32, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩⟩

/-! ## Tapes, histories, strategies and provers -/

variable [Fintype E] [Fintype K] (D : V2.Sound.IOP.Geometry B E K) (m : Finset E)
  [Nonempty (Outside m)]

def coinTo : (i : Test) → (V2.Sound.IOP.Game D m i).coins → (Game v2 (geo D) m i).coins
  | .copy, c => c
  | .theta, c => c
  | .equality, c => c
  | .mu, c => c
  | .eta, c => c
  | .masked, c => c
  | .ood, c => (StarkGen.V2.tripleEquiv (Outside m)).symm c
  | .affineBatch, c => c
  | .kappa, c => c
  | .fold₀, c => c
  | .fold₁, c => c
  | .queries, c => (c, Equiv.refl _)
  | .residual, c => c
  | .finalBatch, c => c
  | .finalRounds, c => c

def coinFrom : (i : Test) → (Game v2 (geo D) m i).coins → (V2.Sound.IOP.Game D m i).coins
  | .copy, c => c
  | .theta, c => c
  | .equality, c => c
  | .mu, c => c
  | .eta, c => c
  | .masked, c => c
  | .ood, c => StarkGen.V2.tripleEquiv (Outside m) c
  | .affineBatch, c => c
  | .kappa, c => c
  | .fold₀, c => c
  | .fold₁, c => c
  | .queries, c => c.1
  | .residual, c => c
  | .finalBatch, c => c
  | .finalRounds, c => c

theorem coin_from_to (i : Test) (c : (V2.Sound.IOP.Game D m i).coins) :
    coinFrom D m i (coinTo D m i c) = c := by
  cases i <;> rfl

def tapeTo (r : V2.Sound.IOP.Coins D m) : Coins v2 (geo D) m := fun i => coinTo D m i (r i)
def tapeFrom (r : Coins v2 (geo D) m) : V2.Sound.IOP.Coins D m := fun i => coinFrom D m i (r i)

abbrev QueryPerm := Equiv.Perm (Fin 21)

/-- V2 uses a fixed enumeration. Include an independent permutation when
transporting counting measure to the ordered game. -/
def tapeEquiv : (V2.Sound.IOP.Coins D m × QueryPerm) ≃ Coins v2 (geo D) m where
  toFun r := by
    intro i
    cases i
    case queries => exact (r.1 .queries,r.2)
    all_goals exact tapeTo D m r.1 _
  invFun r := (tapeFrom D m r, (r .queries : OrderedSample v2 (Fin 524288)).2)
  left_inv r := by
    apply Prod.ext
    · funext i
      cases i <;> rfl
    · rfl
  right_inv r := by
    funext i
    cases i <;> try rfl
    exact (StarkGen.V2.tripleEquiv (Outside m)).symm_apply_apply (r .ood)

def histFrom {i : Test} (h : History (Game v2 (geo D) m) i) : History (V2.Sound.IOP.Game D m) i :=
  fun j => coinFrom D m j.val (h j)

theorem hist_before (i : Test) (r : V2.Sound.IOP.Coins D m) :
    histFrom D m (before _ i (tapeTo D m r)) = before _ i r :=
  funext fun j => coin_from_to D m j.val (r j.val)

def msgTo : (i : Test) → (V2.Sound.IOP.Game D m i).message → (Game v2 (geo D) m i).message
  | .copy, t => t
  | .theta, t => t
  | .equality, t => t
  | .mu, t => t
  | .eta, t => t
  | .masked, t => StarkGen.V2.ofV2 t
  | .ood, t => StarkGen.V2.candOfV2 t
  | .affineBatch, t => StarkGen.V2.batchOfV2 t
  | .kappa, t => t
  | .fold₀, t => StarkGen.V2.foldOfV2 t
  | .fold₁, t => StarkGen.V2.foldOfV2 t
  | .queries, t => t
  | .residual, t => t
  | .finalBatch, t => t
  | .finalRounds, t => t

def stratTo (p : Strategy (V2.Sound.IOP.Game D m)) : Strategy (Game v2 (geo D) m) :=
  fun i h => msgTo D m i (p i (histFrom D m h))

theorem msg_to (p : Strategy (V2.Sound.IOP.Game D m)) (r : V2.Sound.IOP.Coins D m) (i : Test) :
    msg v2 (geo D) m (tapeTo D m r) (stratTo D m p) i = msgTo D m i (V2.Sound.IOP.msg D m r p i) := by
  show msgTo D m i (p i (histFrom D m (before _ i (tapeTo D m r)))) = _
  rw [hist_before]
  rfl

def proverTo (P : V2.Sound.IOP.Prover D m) : Prover v2 (geo D) m where
  base := P.base
  mask := P.mask
  helpers h := P.helpers (histFrom D m h)
  total h := P.total (histFrom D m h)
  semantic h := P.semantic (histFrom D m h)
  claims h := P.claims (histFrom D m h)
  endpoints h := P.endpoints (histFrom D m h)
  inactive h := P.inactive (histFrom D m h)
  first h := P.first (histFrom D m h)
  V h := P.V (histFrom D m h)
  second h := P.second (histFrom D m h)
  final h := P.final (histFrom D m h)
  certificate h := P.certificate (histFrom D m h)

theorem run_to (P : V2.Sound.IOP.Prover D m) (r : V2.Sound.IOP.Coins D m) :
    run v2 (geo D) m (proverTo D m P) (tapeTo D m r) = msgsOf (V2.Sound.IOP.run D m P r) := by
  unfold run proverTo msgsOf V2.Sound.IOP.run
  simp only [hist_before]
  try rfl

/-! ## Definitions that agree propositionally -/

theorem batch_v2 {V : Type} [AddCommMonoid V] [Module K V] (g : Coeff K (v2.cols - 1))
    (v : Col v2 → V) : batch v2 g v = V2.Sound.IOP.batch g v := by
  rw [batch_split v2 (by decide) g v]
  rfl

theorem contract_v2 (r : Fin v2.n → E) (f : (Fin v2.n → Bool) → E) (k : ℕ) :
    StarkGen.contract r f k = V2.Sound.IOP.contract r f k :=
  StarkGen.V2.contract_eq r f k

theorem erase_v2 (r : Fin v2.n → E) (f : (Fin v2.n → Bool) → E) (i : Fin v2.n) :
    StarkGen.erasePoly r f i = V2.Sound.IOP.erasePoly r f i :=
  StarkGen.V2.erasePoly_eq r f i

theorem chainN_of_chain {n : ℕ} {s : Fin (n+1) → K[X]} {r : Fin (n+1) → K} {a z : K}
    (h : V2.Sound.IOP.Chain s r a z) : ChainN s r a z where
  empty := fun e => absurd e (Nat.succ_ne_zero n)
  first := fun _ => h.first
  step := fun i hi => h.step ⟨i, by omega⟩
  last := fun _ => h.last

variable (A : V2.Sound.IOP.Air E K) (T : V2.Sound.IOP.Messages B E K) (w : V2.Sound.IOP.Coins D m)

theorem Bword_to : Bword v2 (geo D) m (msgsOf T) (tapeTo D m w) = V2.Sound.IOP.Bword D m T w :=
  funext fun _ => batch_v2 _ _

theorem U_to : U v2 (geo D) m (msgsOf T) (tapeTo D m w) = V2.Sound.IOP.U D m T w := by
  unfold U V2.Sound.IOP.U
  rw [Bword_to]
  rfl

theorem left_to : left v2 (geo D) m (msgsOf T) (tapeTo D m w) = V2.Sound.IOP.left D m T w := by
  unfold left V2.Sound.IOP.left
  rw [U_to]
  rfl

theorem support_to :
    support v2 (geo D) m (msgsOf T) (tapeTo D m w) = V2.Sound.IOP.support D m T w := by
  unfold support V2.Sound.IOP.support
  rw [left_to]
  rfl

theorem claimPoly_to :
    claimPoly v2 (geo D) m (msgsOf T) (tapeTo D m w) = V2.Sound.IOP.claimPoly D m T w := by
  have e : (fun j => batch v2 (γ v2 (geo D) m (tapeTo D m w))
      (fun c => (geo D).e ((msgsOf T).answers j c))) =
      (fun j => V2.Sound.IOP.batch (w .affineBatch : V2.Sound.Coeff K)
        (fun c => D.e (T.answers j c))) :=
    funext fun _ => batch_v2 _ _
  unfold claimPoly combined
  rw [e]
  rfl

theorem primal_to (v : Tuple v2 E) :
    primal v2 (geo D) m (tapeTo D m w) v = V2.Sound.IOP.primal D m w v :=
  batch_v2 _ _

theorem truePoly_to (v : Tuple v2 E) :
    truePoly v2 (geo D) (airOf A) m (tapeTo D m w) v = V2.Sound.IOP.truePoly D A m w v := by
  unfold truePoly
  rw [primal_to]
  rfl

theorem weights_to :
    weights v2 (geo D) (airOf A) m (tapeTo D m w) = V2.Sound.IOP.weights D A m w := rfl

theorem firstError_to (v : Tuple v2 E) :
    firstError v2 (geo D) (airOf A) m (msgsOf T) (tapeTo D m w) v =
      V2.Sound.IOP.firstError D A m T w v := by
  unfold firstError V2.Sound.IOP.firstError
  rw [primal_to, weights_to]
  congr 1

theorem secondError_to (v : Tuple v2 E) :
    secondError v2 (geo D) (airOf A) m (msgsOf T) (tapeTo D m w) v =
      V2.Sound.IOP.secondError D A m T w v := by
  unfold secondError V2.Sound.IOP.secondError
  rw [primal_to, weights_to]
  congr 1

theorem trace_to (v : Tuple v2 E) : trace v2 (geo D) v = V2.Sound.IOP.trace D v := by
  funext j i
  rw [trace_eq v2 (geo D) v j (by have h : j.val < 27 := j.isLt; show j.val < 30; omega) i]
  rfl

theorem interp_to (bits : V2.Sound.IOP.Bits ≃ V2.Sound.IOP.Row) (v : Tuple v2 E) :
    interp v2 (geo D) (airOf A) m (tapeTo D m w) bits v = V2.Sound.IOP.interp D A m w bits v := by
  unfold interp V2.Sound.IOP.interp
  exact congrFun (StarkGen.V2.contract_eq (w .equality) _ 10) _

theorem helperPoly_to (bits : V2.Sound.IOP.Bits ≃ V2.Sound.IOP.Row) (v : Tuple v2 E) :
    helperPoly v2 (geo D) (airOf A) m (tapeTo D m w) bits v =
      V2.Sound.IOP.helperPoly D A m w bits v := by
  unfold helperPoly
  rw [interp_to]
  rfl

/-! ## The hypotheses -/

omit [Fintype E] [Fintype K] in
theorem codes_to (C : V2.Sound.IOP.Codes D) : Codes v2 (geo D) :=
  ⟨C.coord, C.first, C.second, C.readBase, C.parityZero, C.inverse, C.four⟩

omit [Fintype E] [Fintype K] in
theorem rowLayout_to {perm : V2.Sound.IOP.Row ≃ V2.Sound.IOP.Row} {R : V2.Sound.IOP.Relation B E}
    (rows : V2.Sound.IOP.RowLayout D A perm R) : RowLayout v2 (geo D) (airOf A) perm (relOf R) where
  rows z t a h i j := rows.rows z t a (fun j' i' => by
    have e := h j' i'
    rw [baseOf_eq v2 t j' (by have h : j'.val < 27 := j'.isLt; show j'.val < 30; omega)] at e
    exact e) i j
  copies a := rows.copies a

theorem accept_to (acc : V2.Sound.IOP.Accept D A m T w) :
    Accept v2 (geo D) (airOf A) m (msgsOf T) (tapeTo D m w) where
  semantic := chainN_of_chain acc.semantic
  distinct := by
    obtain ⟨h01, h02, h12⟩ := acc.distinct
    intro i j hij
    match i, j, hij with
    | ⟨0, _⟩, ⟨0, _⟩, hij => exact absurd rfl hij
    | ⟨0, _⟩, ⟨1, _⟩, _ => exact h01
    | ⟨0, _⟩, ⟨2, _⟩, _ => exact h02
    | ⟨1, _⟩, ⟨0, _⟩, _ => exact fun e => h01 e.symm
    | ⟨1, _⟩, ⟨1, _⟩, hij => exact absurd rfl hij
    | ⟨1, _⟩, ⟨2, _⟩, _ => exact h12
    | ⟨2, _⟩, ⟨0, _⟩, _ => exact fun e => h02 e.symm
    | ⟨2, _⟩, ⟨1, _⟩, _ => exact fun e => h12 e.symm
    | ⟨2, _⟩, ⟨2, _⟩, hij => exact absurd rfl hij
    | ⟨n+3, h⟩, _, _ => exact absurd h (show ¬ (n + 3 < 3) by omega)
    | ⟨_, _⟩, ⟨n+3, h⟩, _ => exact absurd h (show ¬ (n + 3 < 3) by omega)
  first := by
    unfold claim
    rw [claimPoly_to]
    exact acc.first
  second := acc.second
  check := by
    rw [left_to]
    exact acc.check
  final := chainN_of_chain acc.final

variable (p : Strategy (V2.Sound.IOP.Game D m))

theorem dirTest_to {I : Type} (a : V2.Sound.Batch K) (g : Coeff K (v2.cols - 1))
    (v : I → Col v2 → K) (h : V2.Sound.IOP.DirectionTest a g v) :
    DirectionTest v2 (StarkGen.V2.batchOfV2 a) g v := by
  intro hn
  obtain ⟨i, hi, k, h1, h2⟩ := h hn
  exact ⟨i, hi, k, h1, by rw [batch_v2]; exact h2⟩

theorem oracles_to (o : V2.Sound.IOP.Oracles D m T w p) :
    Oracles v2 (geo D) m (msgsOf T) (tapeTo D m w) (stratTo D m p) where
  set := by rw [msg_to, support_to]; exact o.set
  first := by rw [msg_to, U_to]; exact o.first
  second := by rw [msg_to]; exact o.second
  slope j := by rw [msg_to]; exact o.slope j
  value j := by rw [msg_to, Bword_to]; exact o.value j

theorem final_to (f : V2.Sound.IOP.FinalTests D A m T w p) :
    FinalTests v2 (geo D) (airOf A) m (msgsOf T) (tapeTo D m w) (stratTo D m p) where
  evaluation := f.evaluation
  residuals := by rw [msg_to, left_to]; exact f.residuals
  pair := by rw [msg_to]; exact f.pair
  partialSums := by
    obtain ⟨t, ht, hreg⟩ := f.partialSums
    exact ⟨t, chainN_of_chain ht, fun i => by rw [msg_to]; exact hreg i⟩

theorem opening_to (o : V2.Sound.IOP.OpeningTests D A m T w p) :
    OpeningTests v2 (geo D) (airOf A) m (msgsOf T) (tapeTo D m w) (stratTo D m p) where
  parity v hv := by rw [msg_to]; exact dirTest_to _ _ _ (o.parity v hv)
  values v hv hc := by rw [msg_to]; exact dirTest_to _ _ _ (o.values v hv hc)
  kappa v hv hc := by rw [msg_to, claimPoly_to, truePoly_to]; exact o.kappa v hv hc
  first v hv hc := by
    rw [msg_to, firstError_to]
    exact o.first v hv hc
  second v hv hc := by
    rw [msg_to, secondError_to]
    exact o.second v hv hc
  list v hv := by rw [msg_to]; exact o.list v hv

theorem endpoint_to {v : Tuple v2 E} (h : V2.Sound.IOP.EndpointLaw D A m w v) :
    EndpointLaw v2 (geo D) (airOf A) m (tapeTo D m w) v := by
  intro j i
  obtain ⟨h0, h1, h2⟩ := h j
  match i with
  | ⟨0, _⟩ => exact h0
  | ⟨1, _⟩ => exact h1
  | ⟨2, _⟩ => exact h2
  | ⟨n+3, h⟩ => exact absurd h (show ¬ (n + 3 < 3) by omega)

theorem semantic_to {bits : V2.Sound.IOP.Bits ≃ V2.Sound.IOP.Row} {v : Tuple v2 E}
    (s : V2.Sound.IOP.SemanticTests D A m T w p bits v) :
    SemanticTests v2 (geo D) (airOf A) m (msgsOf T) (tapeTo D m w) (stratTo D m p) bits v where
  row := by rw [msg_to]; exact s.row
  eq i := by
    have h := s.eq i
    have e := StarkGen.V2.erasePoly_eq (w .equality) (V2.Sound.IOP.table D A m w bits v) i
    rw [← e] at h
    rw [msg_to]
    exact h
  sums := by rw [msg_to, helperPoly_to]; exact s.sums
  total := by
    rw [msg_to]
    unfold totalError
    rw [helperPoly_to]
    exact s.total
  sent i := by rw [msg_to]; exact s.sent i
  partialSums := by
    obtain ⟨j, hj⟩ := s.partialSums
    refine ⟨j, ?_⟩
    rw [msg_to]
    unfold trueTotal
    rw [helperPoly_to]
    exact chainN_of_chain hj

theorem copy_to {layout : (Fin 27 → V2.Sound.IOP.Row → E) → V2.Sound.IOP.Links E}
    (c : V2.Sound.IOP.CopyTests D A m T w p layout) :
    CopyTests v2 (geo D) (airOf A) m (msgsOf T) (tapeTo D m w) (stratTo D m p)
      (fun t => linksOf (layout t)) slotsV2 where
  char := c.char
  links := c.links
  tests u hu := by rw [msg_to]; exact c.tests u hu
  equations v hv hc := by rw [trace_to]; exact c.equations v hv hc

theorem identities_to {bits : V2.Sound.IOP.Bits ≃ V2.Sound.IOP.Row}
    {layout : (Fin 27 → V2.Sound.IOP.Row → E) → V2.Sound.IOP.Links E}
    (laws : V2.Sound.IOP.Identities D A m T w p bits layout) :
    Identities v2 (geo D) (airOf A) m (msgsOf T) (tapeTo D m w) (stratTo D m p) bits
      (fun t => linksOf (layout t)) slotsV2 where
  oracles := oracles_to D m T w p laws.oracles
  final := final_to D m A T w p laws.final
  opening := opening_to D m A T w p laws.opening
  endpoint v hv hc := endpoint_to D m A w (laws.endpoint v hv hc)
  semantic v hv hc := semantic_to D m A T w p (laws.semantic v hv hc)
  copy := copy_to D m A T w p laws.copy

#print axioms tapeEquiv
#print axioms run_to
#print axioms batch_v2
#print axioms accept_to
#print axioms codes_to
#print axioms rowLayout_to
#print axioms identities_to

end StarkGen.IOP.AtV2
