import StarkGen.FiatShamir.Reindex
import StarkGen.Bytecode.Model
import StarkGen.Bytecode.Declared
import P4.Merkle
import P4.Draw

/-!
# Generalised Merkle path completion, restoration, and clean-log extraction

Generalises `P4/Paths.lean`, `P4/Restoration.lean`, and `P4/Transform.lean`
to `StarkGen.IOP` for every registered scoped description `d : Description`
(`Registered d ∧ Scope d`) and every masking weight family `zk` with
`MaskDegree zk` (covering ordinary, prefix, interval, runs via `verifierZk d`,
and declared layouts via `declaredZk a`).

On any clean random-oracle log `l`:
1. `genReplace` replaces supplied Merkle leaves with the Merkle-completed
   oracles frozen at root absorption while preserving `IOP.Accept`.
2. `gen_outside` uses `GenRestored` to show `w ∉ rowEvent` for every stage.
3. `gen_explained` applies `Bytecode.Model` (`strategyOf`) + `inclusion_scoped`
   to conclude `¬ IOP.Unexplained` on the completed transcript.
4. `gen_extractable` rules out `genWin` (an accepted proof with checked Merkle
   paths and no valid extracted witness) on every clean log.
-/

open Finset
open V2.Sound V2.Sound.RO
open V2.Sound.Record (excluded excluded_size)
open StarkGen StarkGen.IOP StarkGen.Bytecode StarkGen.Domain
open scoped Classical V2.Sound.Concrete

noncomputable section
namespace StarkGen.FiatShamir

/-! ## 1. Parametric Merkle layout, completion, and acceptance preservation (`P4/Paths.lean`) -/

structure GenLayout (cfg : Config) (I₂ B E K P : Type) [Field B] [Field E] [Field K] where
  zero : P
  c1 : IOP.Line₁ I₂ → P → Fin 4 → (Fin cfg.base → B) × E
  c2 : IOP.Line₁ I₂ → P → Fin 4 → Fin (cfg.cols - cfg.base - 1) → E
  fold : P → Fin 4 → K
  height : ℕ
  path : IOP.Line₁ I₂ → List Bool
  pathLen : ∀ i, (path i).length = height
  distinct : Function.Injective path
  foldedPath : I₂ → List Bool
  foldedLen : ∀ i, (foldedPath i).length = height
  foldedDistinct : Function.Injective foldedPath

structure GenRoot (P X : Type) where
  pre : Log P X
  state : Digest
  digest : Digest
  payload : P
  answer : Answer X

def GenRoot.absorbed {P X : Type} (r : GenRoot P X) (l : Log P X) (i : Test) : Prop :=
  At l r.pre (.ask i 0 r.payload r.state r.digest) r.answer

def GenRoot.value {P X : Type} (r : GenRoot P X) (bs : List Bool) (zero : P) : P :=
  read r.pre r.digest bs zero

theorem GenRoot.correct {P X : Type} {l : Log P X} {bad : Fault P X} (ok : Clean bad l)
    (r : GenRoot P X) {i : Test} (h : r.absorbed l i)
    {bs : List Bool} {v : P} (op : Opens l r.digest bs v) (zero : P) :
    r.value bs zero = v :=
  authenticated ok h (by simp [refs]) op zero

structure GenLeaves (I₂ P : Type) where
  first : IOP.Line₁ I₂ → P
  second : IOP.Line₁ I₂ → P
  folded : I₂ → P

structure GenRoots (P X : Type) where
  first : GenRoot P X
  second : GenRoot P X
  folded : GenRoot P X

def genFill {cfg : Config} {I₂ B E K P : Type} [Field B] [Field E] [Field K]
    (layout : GenLayout cfg I₂ B E K P) (T : Messages cfg I₂ B E K) (leaves : GenLeaves I₂ P) :
    Messages cfg I₂ B E K :=
  { T with
    base := fun i => (layout.c1 i.1 (leaves.first i.1) i.2).1
    mask := fun i => (layout.c1 i.1 (leaves.first i.1) i.2).2
    helpers := fun i => layout.c2 i.1 (leaves.second i.1) i.2
    V := fun i => layout.fold (leaves.folded i.1) i.2 }

def genComplete {cfg : Config} {I₂ B E K P X : Type} [Field B] [Field E] [Field K]
    (layout : GenLayout cfg I₂ B E K P) (roots : GenRoots P X) : GenLeaves I₂ P where
  first i := roots.first.value (layout.path i) layout.zero
  second i := roots.second.value (layout.path i) layout.zero
  folded i := roots.folded.value (layout.foldedPath i) layout.zero

structure GenPaths {cfg : Config} {I₂ B E K P X : Type} [Field B] [Field E] [Field K]
    [Fintype E] [Fintype K] [Fintype I₂]
    (D : Geometry cfg I₂ B E K) (m : Finset E) [Nonempty (Outside m)]
    [Nonempty (StarkGen.Sample cfg I₂)]
    (w : Coins cfg D m) (layout : GenLayout cfg I₂ B E K P)
    (roots : GenRoots P X) (leaves : GenLeaves I₂ P) (l : Log P X) : Prop where
  first : roots.first.absorbed l .copy
  second : roots.second.absorbed l .theta
  folded : roots.folded.absorbed l .fold₁
  paths : ∀ j : Fin cfg.q, let i := index cfg D m w j
    Opens l roots.first.digest (layout.path i) (leaves.first i) ∧
    Opens l roots.second.digest (layout.path i) (leaves.second i) ∧
    Opens l roots.folded.digest (layout.foldedPath i.1) (leaves.folded i.1)

theorem genReplace {cfg : Config} {I₂ B E K P X : Type} [Field B] [Field E] [Field K]
    [Fintype E] [Fintype K] [Fintype I₂]
    (D : Geometry cfg I₂ B E K) (A : Air cfg I₂ E K) (m : Finset E)
    [Nonempty (Outside m)] [Nonempty (StarkGen.Sample cfg I₂)]
    (w : Coins cfg D m) (layout : GenLayout cfg I₂ B E K P)
    (T : Messages cfg I₂ B E K) (roots : GenRoots P X) (leaves : GenLeaves I₂ P)
    {l : Log P X} {bad : Fault P X} (ok : Clean bad l)
    (auth : GenPaths D m w layout roots leaves l)
    (acc : Accept cfg D A m (genFill layout T leaves) w) :
    Accept cfg D A m (genFill layout T (genComplete layout roots)) w := by
  let all := genComplete layout roots
  have same (j : Fin cfg.q) :
      let i := index cfg D m w j
      all.first i = leaves.first i ∧ all.second i = leaves.second i ∧
      all.folded i.1 = leaves.folded i.1 := by
    obtain ⟨a, b, c⟩ := auth.paths j
    exact ⟨GenRoot.correct ok _ auth.first a _, GenRoot.correct ok _ auth.second b _,
      GenRoot.correct ok _ auth.folded c _⟩
  have eq (j : Fin cfg.q) :
      let i := index cfg D m w j
      left cfg D m (genFill layout T all) w i = left cfg D m (genFill layout T leaves) w i ∧
      rightValue cfg D m (genFill layout T all) w i =
        rightValue cfg D m (genFill layout T leaves) w i := by
    obtain ⟨ha, hb, hc⟩ := same j
    dsimp only
    simp only [left, U, mix, V2.Sound.IOP.channels, Bword, word, genFill, rightValue, Vchan,
      ha, hb, hc, and_self]
  have lEq : residual cfg D m w (left cfg D m (genFill layout T all) w) =
      residual cfg D m w (left cfg D m (genFill layout T leaves) w) :=
    congrArg (Polynomial.ofFn cfg.q) (funext fun j => (eq j).1)
  have rEq : queryClaim cfg D m (genFill layout T all) w =
      queryClaim cfg D m (genFill layout T leaves) w := by
    unfold queryClaim IOP.residual
    rw [show (fun j => rightValue cfg D m (genFill layout T all) w (index cfg D m w j)) =
      (fun j => rightValue cfg D m (genFill layout T leaves) w (index cfg D m w j)) from
        funext fun j => (eq j).2]
  refine ⟨acc.semantic, acc.distinct, acc.first, acc.second, ?_, ?_⟩
  · rw [show genComplete layout roots = all from rfl, lEq]
    exact acc.check
  · rw [show genComplete layout roots = all from rfl, lastClaim, rEq]
    exact acc.final

/-! ## 2. Generalised restoration (`P4/Restoration.lean`) -/

def GenLogged {cfg : Config} {I₂ B E K P X : Type} [Field B] [Field E] [Field K]
    [Fintype E] [Fintype K] [Fintype I₂]
    (D : Geometry cfg I₂ B E K) (m : Finset E) [Nonempty (Outside m)]
    [Nonempty (StarkGen.Sample cfg I₂)]
    (sample : Sampler (Game cfg D m) X) (book : Book (Game cfg D m) P X)
    (l : Log P X) (i : Test) (n : ℕ)
    (t : (Game cfg D m i).message) (y : (Game cfg D m i).coins) : Prop :=
  ∃ pre p dig r a, At l pre (.ask i n p dig r) a ∧
    sample i a.2 = some y ∧ book pre (.ask i n p dig r) i = t

theorem gen_clean_draw {cfg : Config} {I₂ B E K P X : Type} [Field B] [Field E] [Field K]
    [Fintype E] [Fintype K] [Fintype I₂]
    (D : Geometry cfg I₂ B E K) (m : Finset E) [Nonempty (Outside m)]
    [Nonempty (StarkGen.Sample cfg I₂)]
    (sample : Sampler (Game cfg D m) X) (book : Book (Game cfg D m) P X)
    (l : Log P X) (ok : Clean (fault (Game cfg D m) sample book) l)
    {i n t y} (call : GenLogged D m sample book l i n t y) :
    ¬(Game cfg D m i).bad t y := by
  obtain ⟨pre, p, dig, r, a, h, hs, rfl⟩ := call
  intro hb
  exact (prior_clean ok h).2 ⟨y, hs, hb⟩

structure GenRestored {cfg : Config} {I₂ B E K P X : Type} [Field B] [Field E] [Field K]
    [Fintype E] [Fintype K] [Fintype I₂]
    (D : Geometry cfg I₂ B E K) (m : Finset E) [Nonempty (Outside m)]
    [Nonempty (StarkGen.Sample cfg I₂)]
    (sample : Sampler (Game cfg D m) X) (book : Book (Game cfg D m) P X)
    (l : Log P X) (w : Coins cfg D m) (s : Strategy (Game cfg D m)) : Prop where
  block : ∀ i, i ≠ .masked → i ≠ .finalRounds →
    GenLogged D m sample book l i 0 (play (Game cfg D m) s i w) (w i)
  semantic : ∀ j : Fin cfg.n, ∃ (t : Rounds E cfg.n cfg.L cfg.dR) (y : Fin cfg.n → E),
    GenLogged D m sample book l .masked j.val t y ∧ y j = (w .masked : Fin cfg.n → E) j ∧
    t.sent j (prefixAt j y) =
      (play (Game cfg D m) s .masked w : Rounds E cfg.n cfg.L cfg.dR).sent j (prefixAt j (w .masked)) ∧
    ∀ u, t.truth j u (prefixAt j y) =
      (play (Game cfg D m) s .masked w : Rounds E cfg.n cfg.L cfg.dR).truth j u (prefixAt j (w .masked))
  last : ∀ j : Fin cfg.f, ∃ (t : Sequence E K cfg.f 1 2) (y : Fin cfg.f → E),
    GenLogged D m sample book l .finalRounds j.val t y ∧
    y j = (w .finalRounds : Fin cfg.f → E) j ∧
    t j (prefixAt j y) =
      (play (Game cfg D m) s .finalRounds w : Sequence E K cfg.f 1 2) j (prefixAt j (w .finalRounds))

attribute [local irreducible] rowEvent

attribute [-instance] Fintype.decidablePiFintype in
theorem gen_outside {cfg : Config} {I₂ B E K P X : Type} [Field B] [Field E] [Field K]
    [Fintype E] [Fintype K] [Fintype I₂]
    (D : Geometry cfg I₂ B E K) (m : Finset E) [Nonempty (Outside m)]
    [Nonempty (StarkGen.Sample cfg I₂)]
    (sample : Sampler (Game cfg D m) X) (book : Book (Game cfg D m) P X)
    (l : Log P X) (w : Coins cfg D m) (s : Strategy (Game cfg D m))
    (ok : Clean (fault (Game cfg D m) sample book) l)
    (h : GenRestored D m sample book l w s) :
    ∀ i, w ∉ rowEvent (Game cfg D m) s i := by
  intro i hi
  unfold rowEvent at hi
  rw [occurs] at hi
  by_cases a : i = .masked
  · subst i
    obtain ⟨j, u, ne, eq⟩ := hi
    obtain ⟨t, y, call, coin, sent, truth⟩ := h.semantic j
    apply gen_clean_draw D m sample book l ok call
    change wrong t y
    refine ⟨j, u, ?_⟩
    dsimp only
    rw [sent, truth, coin]
    exact ⟨ne, eq⟩
  by_cases b : i = .finalRounds
  · subst i
    obtain ⟨j, cancelled⟩ := hi
    obtain ⟨t, y, call, coin, poly⟩ := h.last j
    apply gen_clean_draw D m sample book l ok call
    change erased D.e t y
    exact ⟨j, by rw [poly, coin]; exact cancelled⟩
  exact gen_clean_draw D m sample book l ok (h.block i a b) hi

/-! ## 3. Bytecode model extraction under a clean log (`P4/Transform.lean` for any registered `d`) -/

section RegisteredModel

variable (d : Description) (hreg : Registered d)

local notation "c" => cfgOf d
local notation "I" => Last (depthOf d hreg)
local notation "D₀" => geometry (cfgOf d) (depthOf d hreg)

local instance instSample : Nonempty (StarkGen.Sample c I) := sample_exists d hreg

/-- Restoration of a completed transcript against the fixed bytecode strategy `strategyOf`
for a registered description `d` and masking weights `zk`. -/
def GenRegistered {P X : Type}
    (pub : ℕ → F) (bit : ℕ → Bool) (ξ : F) (zk : ZkWeights c F G)
    (sample : Sampler (Game c D₀ excluded) X) (book : Book (Game c D₀ excluded) P X)
    (l : Log P X) (w : Coins c D₀ excluded) (T : Messages c I M F G) : Prop :=
  ∃ prover : IOP.Prover c D₀ excluded,
    T = IOP.run c D₀ excluded prover w ∧
    GenRestored D₀ excluded sample book l w
      (strategyOf c D₀ (coefficientAir (logicalRows hreg) (airOf d pub bit ξ D₀ zk)) excluded
        ((rowBits (dim hreg.1)).symm.trans (logicalRows hreg).symm) (fun t => layoutOf d bit (logicalTrace (logicalRows hreg) t))
        (firstDirection (Config.ok128_sound hreg.2.2).1) prover)

attribute [-instance] Fintype.decidablePiFintype in
theorem gen_explained {P X : Type} (scope : Scope d)
    (pub : ℕ → F) (bit : ℕ → Bool) (ξ : F) (zk : ZkWeights c F G) (mask : MaskDegree zk)
    (scan : IOP.Scan I)
    (sample : Sampler (Game c D₀ excluded) X) (book : Book (Game c D₀ excluded) P X)
    (l : Log P X) (w : Coins c D₀ excluded) (T : Messages c I M F G)
    (ok : Clean (fault (Game c D₀ excluded) sample book) l)
    (h : GenRegistered d hreg pub bit ξ zk sample book l w T) :
    ¬ Unexplained c D₀ (coefficientAir (logicalRows hreg) (airOf d pub bit ξ D₀ zk)) excluded T w scan (logicalRows hreg).symm
      (relOf d pub bit ξ D₀ zk) := by
  obtain ⟨prover, rfl, hrest⟩ := h
  obtain ⟨wf, _⟩ := Config.ok128_sound hreg.2.2
  obtain ⟨C, len⟩ := description_codes d hreg
  let p₀ := logicalRows hreg
  let A₀ := airOf d pub bit ξ D₀ zk
  let A := coefficientAir p₀ A₀
  let b₀ := (rowBits (dim hreg.1)).symm
  let bits := b₀.trans p₀.symm
  let L : BaseTrace c F → Links c F := fun t => layoutOf d bit (logicalTrace p₀ t)
  let j := firstDirection wf
  let p := strategyOf c D₀ A excluded bits L j prover
  have laws : SumcheckLaws c D₀ A bits := by
    apply coefficient_sumchecks p₀ D₀ A₀ b₀
    refine ⟨evaluation_of d pub bit ξ D₀ zk, finalEval_of pub bit ξ D₀ zk,
      oodWeight_of pub bit ξ D₀ zk, ?_⟩
    intro t z θ y μ η
    exact ⟨summand pub bit ξ t z θ y μ η zk,
      terminal_value pub bit ξ t z θ y μ η D₀ zk hreg.2.1,
      boolean_total pub bit ξ t z θ y μ η D₀ zk hreg.1 hreg.2.1 scope.1 scope.2.1,
      summand_degree pub bit ξ t z θ y μ η zk hreg.1 scope.2.2.2.1 mask⟩
  have hscoped : ScopedTests c D₀ A excluded (IOP.run c D₀ excluded prover w) w p bits L := by
    refine ⟨strategy_oracles c D₀ A excluded bits L j prover w,
      strategy_final c D₀ A excluded bits L j prover w wf laws,
      strategy_opening c D₀ A excluded bits L j prover w wf C len,
      fun _ _ => endpoint_of_weight c D₀ A excluded w card_f laws.oodWeight,
      fun v hv _ => strategy_semantic c D₀ A excluded bits L j prover w wf C len laws v hv, ?_⟩
    by_cases hn : d.tables.length = 0
    · exact Or.inl (no_links hreg.1 hn)
    obtain ⟨slots, full⟩ := airLaws_of pub bit ξ D₀ zk card_f hreg scope mask hn
    exact Or.inr ⟨slots, strategy_copy c D₀ A excluded bits L slots j prover w wf C len
      (coefficient_laws p₀ D₀ A₀ b₀ (layoutOf d bit) full)⟩
  intro bad
  have hmem := inclusion_scoped c D₀ A excluded (IOP.run c D₀ excluded prover w) w p scan
    (logicalRows hreg).symm (relOf d pub bit ξ D₀ zk) wf C
    (coefficient_rows p₀ D₀ A₀ (rowLayout d hreg.1 scope.1 pub bit ξ D₀ zk))
    hscoped bad
  have hcov := covered c D₀ excluded p wf hmem
  unfold groups at hcov
  rw [mem_biUnion] at hcov
  obtain ⟨i, _, hi⟩ := hcov
  exact gen_outside D₀ excluded sample book l w p ok hrest i hi

/-- A submitted proof in the general verifier model: the public input `(pub, bit, ξ)`
may vary across submissions within the same campaign. -/
structure GenSubmission (P X : Type) where
  pub : ℕ → F
  bit : ℕ → Bool
  ξ : F
  w : Coins c D₀ excluded
  roots : GenRoots P X
  leaves : GenLeaves I P
  messages : Messages c I M F G

/-- Acceptance without valid witness extraction on the Merkle-completed oracles. -/
def genWin {P X : Type} (zk : ZkWeights c F G) (layout : GenLayout c I M F G P)
    (scan : IOP.Scan I) (submit : Log P X → GenSubmission d hreg P X → Prop) (l : Log P X) : Prop :=
  ∃ u, submit l u ∧ GenPaths D₀ excluded u.w layout u.roots u.leaves l ∧
    Accept c D₀ (coefficientAir (logicalRows hreg) (airOf d u.pub u.bit u.ξ D₀ zk)) excluded
      (genFill layout u.messages u.leaves) u.w ∧
    ¬ ∃ a, extract c D₀ excluded (genFill layout u.messages (genComplete layout u.roots)) u.w
      scan (logicalRows hreg).symm (relOf d u.pub u.bit u.ξ D₀ zk) = some a ∧
      Valid c (relOf d u.pub u.bit u.ξ D₀ zk) a

/-- Deterministic restoration certificate for a submission rule on a clean log. -/
structure GenRestoration {P X : Type} (zk : ZkWeights c F G)
    (layout : GenLayout c I M F G P) (submit : Log P X → GenSubmission d hreg P X → Prop)
    (sample : Sampler (Game c D₀ excluded) X) (book : Book (Game c D₀ excluded) P X) : Prop where
  recover : ∀ (l : Log P X) (u : GenSubmission d hreg P X), submit l u →
    GenPaths D₀ excluded u.w layout u.roots u.leaves l →
    Clean (fun _ _ _ => False) l →
    GenRegistered d hreg u.pub u.bit u.ξ zk sample book l u.w
      (genFill layout u.messages (genComplete layout u.roots))

theorem gen_unmarked {P X : Type} {bad : Fault P X} {l : Log P X} (ok : Clean bad l) :
    Clean (fun _ _ _ => False) l := by
  induction l with
  | nil => trivial
  | cons e l ih => exact ⟨ih ok.1, ok.2.1, id⟩

theorem gen_extractable {P X : Type} (scope : Scope d)
    (zk : ZkWeights c F G) (mask : MaskDegree zk)
    (layout : GenLayout c I M F G P) (scan : IOP.Scan I)
    (submit : Log P X → GenSubmission d hreg P X → Prop)
    (sample : Sampler (Game c D₀ excluded) X) (book : Book (Game c D₀ excluded) P X)
    (restore : GenRestoration d hreg zk layout submit sample book)
    (l : Log P X) (ok : Clean (fault (Game c D₀ excluded) sample book) l) :
    ¬ genWin d hreg zk layout scan submit l := by
  rintro ⟨u, hs, hp, ha, hx⟩
  have reg := restore.recover l u hs hp (gen_unmarked ok)
  have accept := genReplace D₀ (coefficientAir (logicalRows hreg) (airOf d u.pub u.bit u.ξ D₀ zk)) excluded u.w layout
    u.messages u.roots u.leaves ok hp ha
  apply gen_explained d hreg scope u.pub u.bit u.ξ zk mask scan sample book l u.w _ ok reg
  refine ⟨accept, ?_⟩
  rintro ⟨_, a, _, h, v, _⟩
  exact hx ⟨a, h, v⟩

end RegisteredModel

#print axioms GenRoot.correct
#print axioms genReplace
#print axioms gen_clean_draw
#print axioms gen_outside
#print axioms gen_explained
#print axioms gen_extractable

end StarkGen.FiatShamir
