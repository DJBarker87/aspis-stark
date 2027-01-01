import StarkGen.Bytecode.Registered
import StarkGen.IOPClosed
import P7.Quadratic

/-!
# The denotation `airOf` of a description

For a description `d`, a public input (`pub`, `bit`), the element `ξ = X` of
`F`, a geometry `D` and the zero-knowledge weight table `zk` of the verifier
build, `airOf` is the `Air` of the parametric model at the configuration
`(configOf d).withM31`:

* `terminal` is the verifier's value `mask + η · result` (format section 2),
  with `result` the interpreter `Bytecode.result` of `Eval.lean` on the
  claims, the point and the challenge vector laid out by rule S3;
* `rows z t r i` is constraint `C_i` of the same program run at the Boolean
  point of row `r`, with the claims computed from the trace by the same
  opening weights, the copy coins `z` in challenge rows `0..3` and zero in
  every other challenge row;
* `sums` are the cube sums of the four helper terms of rule S9, `link` the
  copy differences of the table (`layoutOf`), `maskTotal` the mask total of
  `zk`;
* `weight`, `inactive`, `finalEval` and `queryWeight` come from the opening
  kinds, `zk` and the geometry, as in V2's `completeAir`
  (`lean436/P7/Air.lean`).

Format version 1 does not describe the zero-knowledge weight tables
(`AIR-FORMAT.md` section 2, "supplied with the verifier build"); `zk` is
therefore a parameter.
-/

open Polynomial Finset
open scoped Classical
open V2.Sound
open V2.Sound.IOP (dot Basis)

noncomputable section
namespace StarkGen.Bytecode

variable (d : Description)

/-- The configuration of the theorem. -/
abbrev cfgOf : Config := (configOf d).withM31

section Rows
variable {E : Type} [Field E]

/-- Row number of a model row: `(tail, a, b) ↦ 16 tail + 4 a + b`. -/
def rowIdx {c : Config} (r : IOP.Row c) : ℕ := (r.1.1.val * 4 + r.1.2.val) * 4 + r.2.val

/-- `eq_row(y, k)` at a point of `E^n`. -/
def eqAt (n : ℕ) (y : Fin n → E) (k : ℕ) : E :=
  ∏ j : Fin n, pick (k.testBit (n - 1 - j.val)) (y j)

/-- The successor map `s(x)`: `s_j = x_j + c_j - 2 x_j c_j` with the carry
`c_j = prod_{k > j} x_k` (format section 2). -/
def succPt (n : ℕ) (x : Fin n → E) : Fin n → E := fun j =>
  let c := ∏ k : Fin n, if j < k then x k else 1
  x j + c - 2 * x j * c

/-- The opening map `π_o` of format section 2. -/
def openPt (n : ℕ) : Opening → (Fin n → E) → Fin n → E
  | .identity, x => x
  | .successor, x => succPt n x
  | .xor m, x => fun j => if m.testBit (n - 1 - j.val) then 1 - x j else x j

/-- The Boolean point of row number `k`. -/
def bitPt (n k : ℕ) : Fin n → E := fun j => if k.testBit (n - 1 - j.val) then 1 else 0

variable {c : Config}

/-- The weight of model row `r` in the claim of opening kind `o` at `x`. -/
def openW (o : Opening) (x : Fin c.n → E) (r : IOP.Row c) : E := eqAt c.n (openPt c.n o x) (rowIdx r)

/-- The claim of column `col` at opening `o` of the description. -/
def claimAt (t : IOP.Trace c E) (x : Fin c.n → E) (o col : ℕ) : E :=
  if h : col < c.cols then ∑ r, t ⟨col, h⟩ r * openW (d.openingAt o) x r else 0

end Rows

section Env
variable {E : Type} [Field E]

/-- The challenge vector of rule S3: copy pairs, θ, ζ, μ, η. -/
def chOf (n : ℕ) (z : IOP.Challenges E) (θ : E) (ζ : Fin n → E) (μ η : E) : ℕ → E := fun i =>
  if i = 0 then z.1.1 else if i = 1 then z.1.2 else if i = 2 then z.2.1 else if i = 3 then z.2.2
  else if i = 4 then θ
  else if h : 5 ≤ i ∧ i - 5 < n then ζ ⟨i - 5, h.2⟩
  else if i = n + 5 then μ else if i = n + 6 then η else 0

/-- The interpreter inputs of the verifier's evaluation. -/
def termEnv (pub : ℕ → E) (bit : ℕ → Bool) (ξ : E) (n : ℕ) (ch : ℕ → E) (α : Fin n → E)
    (cl : ℕ → ℕ → E) : Env E :=
  { xi := ξ, pub := pub, bit := bit, claims := cl,
    alpha := fun j => if h : j < n then α ⟨j, h⟩ else 0, ch := ch }

end Env

/-! ## Copy layout -/

section Layout
variable {E : Type} [Field E]

/-- The `LOGUP` operand record of the description, as the S8 walk saw it
(`none` without `LOGUP`). -/
def logupRec : Option LogupRec := (scope'Walk d).logup

/-- The column loaded into window lane `i` at the time of the `LOGUP`. -/
def laneCol (i : ℕ) : ℕ :=
  match logupRec d with
  | some lr => lr.col i
  | none => 0

def theTable : Table := d.tables.getD 0 default
def producers : List Entry := (theTable d).entries.filter fun e => e.side < (theTable d).nP

/-- The consumer entry with the tag of producer `e` (or `e` itself if none). -/
def partner (e : Entry) : Entry :=
  ((theTable d).entries.find? fun f => f.tagDelta = e.tagDelta ∧ ¬ f.side < (theTable d).nP).getD e

variable {c : Config}

/-- The model row of row number `k`. -/
def rowOf (k : ℕ) : IOP.Row c :=
  ((⟨k / 16 % 2 ^ (c.n - 4), Nat.mod_lt _ (Nat.two_pow_pos _)⟩, ⟨k / 4 % 4, by omega⟩), ⟨k % 4, by omega⟩)

/-- The fingerprint polynomial of entry `e` in `λ`:
`tag_base + tag_delta + sum_{i < len} X^{i+1} z[start + i]`, with the window
lanes read from the base columns at the entry's row. -/
def fingerprint (tr : IOP.BaseTrace c E) (e : Entry) : E[X] :=
  let tb := theTable d
  let row : IOP.Row c := rowOf (e.block * 2 ^ tb.nl + e.lo)
  let sp := tb.span e.window
  C ((tb.tagBase : E) + (e.tagDelta : E)) +
    ∑ i ∈ range sp.2, X ^ (i + 1) * C (
      let col := laneCol d (sp.1 + i)
      if h : col < c.base then tr ⟨col, h⟩ row else 0)

def pairEntry (i : Fin c.links) : Entry := (producers d).getD i.val default

theorem partner_tag (e : Entry) : (partner d e).tagDelta = e.tagDelta := by
  unfold partner
  cases hf : (theTable d).entries.find? (fun f => decide (f.tagDelta = e.tagDelta ∧
      ¬ f.side < (theTable d).nP)) with
  | none => rfl
  | some f =>
    have := List.find?_some hf
    simp only [decide_eq_true_eq] at this
    exact this.1

theorem window_coeff_zero (f : ℕ → E) (l : ℕ) :
    (∑ k ∈ range l, (X ^ (k + 1) * C (f k) : E[X])).coeff 0 = 0 := by
  rw [coeff_zero_eq_eval_zero, eval_finsetSum]
  simp

/-- The condition of pair `i` under the public bits. -/
def pairOn (bit : ℕ → Bool) (i : Fin c.links) : Prop :=
  let e := pairEntry d i
  e.cond = 0 ∨ (e.cond = 1 ∧ bit e.condPub = true) ∨ (e.cond = 2 ∧ bit e.condPub = false)

/-- The copy layout of the description. A pair is enabled when its condition
holds and its constant coefficient (tag base plus tag) differs from those of
every other enabled pair, which `Links.tags` requires. Under the pairing rule
of S4 (distinct tags across pairs) and tags below `p`, the second clause holds
for every pair whose condition holds; that lemma belongs to the proof of
`copy.equations` and is not proved here. -/
def layoutOf (bit : ℕ → Bool) (tr : IOP.BaseTrace c E) : IOP.Links c E :=
  let src := fun i : Fin c.links => fingerprint d tr (pairEntry d i)
  let dst := fun i : Fin c.links => fingerprint d tr (partner d (pairEntry d i))
  { enabled := univ.filter fun i => pairOn d bit i ∧
      ∀ j : Fin c.links, j ≠ i → pairOn d bit j → (src i).coeff 0 ≠ (dst j).coeff 0 ∧
        (src j).coeff 0 ≠ (dst i).coeff 0
    src := src
    dst := dst
    shared := by
      intro i _
      simp only [src, dst, fingerprint, coeff_add, coeff_C_zero, window_coeff_zero,
        partner_tag]
    tags := by
      intro i hi j hj ne
      simp only [mem_filter, mem_univ, true_and] at hi hj
      exact (hi.2 j (Ne.symm ne) hj.1).1 }

end Layout

/-! ## Zero-knowledge weights and the AIR -/

/-- The zero-knowledge weight table of the verifier build: the mask-slot
weight at the sumcheck point and the inactive-claim weight. -/
structure ZkWeights (c : Config) (E K : Type) [Field E] [Field K] where
  weight : (Fin c.n → E) → IOP.Row c → E
  inactive : IOP.Row c → K

/-- `basisWeight b x i = (b.poly (δ_i)).eval x` (V2 `P7/Air.lean`). -/
def basisWeight {I K : Type} [Field K] [DecidableEq I] (b : Basis I K) (x : K) (i : I) : K :=
  (b.poly (Pi.single i 1)).eval x

variable {B E K I₂ : Type} [Field B] [Field E] [Field K]

/-- The four helper terms of rule S9 at a register file: `h₁`, `(1 - act) h₁`,
`h₂`, `(1 - act) h₂`. -/
def helperTerm (regs : ℕ → E) (j : ℕ) : E :=
  match logupRec d with
  | some lr =>
    if j = 0 then regs lr.h₁ else if j = 1 then (1 - regs lr.act) * regs lr.h₁
    else if j = 2 then regs lr.h₂ else if j = 3 then (1 - regs lr.act) * regs lr.h₂ else 0
  | none => 0

/-- S9 permits the last multiply to overwrite a helper or the activity.
Read the three operands before executing the seven-instruction tail. -/
def beforeTail (env : Env E) : State E :=
  (d.code.take (d.code.length - 7)).foldl (step d env) State.init

/-- The claims the program may read: openings below `n_open` (rule 4 via
`operandOk`), zero elsewhere. -/
def claimsOf {c : Config} (t : IOP.Trace c E) (x : Fin c.n → E) (o col : ℕ) : E :=
  if o < d.shape.nOpen then claimAt d t x o col else 0

/-- The Boolean point of a bit vector. -/
def boolPt {n : ℕ} (b : Fin n → Bool) : Fin n → E := fun j => if b j then 1 else 0

/-- The mask claim at a point: the mask column weighted by the ZK table. -/
def maskAt {c : Config} (zk : ZkWeights c E K) (t : IOP.Trace c E) (x : Fin c.n → E) : E :=
  if h : d.protocol.maskCol < c.cols then ∑ r, t ⟨d.protocol.maskCol, h⟩ r * zk.weight x r else 0

theorem nOpen_le : d.shape.nOpen ≤ (cfgOf d).openings := Nat.le_add_right _ _

def padding (r : IOP.Row (cfgOf d)) : Bool :=
  d.masked && (rowIdx r).testBit (d.shape.n - 1)

/-- The denotation of a description. -/
def airOf (pub : ℕ → E) (bit : ℕ → Bool) (ξ : E) (D : IOP.Geometry (cfgOf d) I₂ B E K)
    (zk : ZkWeights (cfgOf d) E K) : IOP.Air (cfgOf d) I₂ E K where
  terminal z θ ζ μ η α a :=
    let cl : ℕ → ℕ → E := fun o col =>
      if h : o < d.shape.nOpen ∧ col < (cfgOf d).cols then
        a ⟨o, lt_of_lt_of_le h.1 (nOpen_le d)⟩ ⟨col, h.2⟩ else 0
    let mk : E := if h : d.shape.nOpen < (cfgOf d).openings ∧ d.protocol.maskCol < (cfgOf d).cols then
      a ⟨d.shape.nOpen, h.1⟩ ⟨d.protocol.maskCol, h.2⟩ else 0
    mk + η * result d (termEnv pub bit ξ (cfgOf d).n (chOf (cfgOf d).n z θ ζ μ η) α cl)
  weight x pts j r :=
    if j.val < d.shape.nOpen then D.e (openW (d.openingAt j.val) x r)
    else if h₂ : j.val < (cfgOf d).openings then D.e (zk.weight x r)
    else
      let t := pts ⟨j.val - (cfgOf d).openings, by have := j.isLt; unfold Config.claims at this; omega⟩
      basisWeight D.circle (D.e t) r / D.e ((1 + t ^ 2) ^ ((cfgOf d).dO / 2))
  inactive := zk.inactive
  finalEval := V2.Sound.IOP.Cube.evaluate (cfgOf d).f
  queryWeight i := basisWeight D.last (D.nodes.z i)
  rows z t r i :=
    let x : Fin (cfgOf d).n → E := bitPt (cfgOf d).n (rowIdx r)
    if padding d r then 0 else ((run d (termEnv pub bit ξ (cfgOf d).n (chOf (cfgOf d).n z 0 0 0 0) x
      (claimsOf d t x))).cs).getD i.val 0
  sums t j := ∑ r : IOP.Row (cfgOf d),
    let x : Fin (cfgOf d).n → E := bitPt (cfgOf d).n (rowIdx r)
    if padding d r then 0 else helperTerm d (beforeTail d (termEnv pub bit ξ (cfgOf d).n (chOf (cfgOf d).n ((0, 0), 0, 0) 0 0 0 0) x
      (claimsOf d t x))).regs j.val
  maskTotal t := ∑ b : Fin (cfgOf d).n → Bool, maskAt d zk t (boolPt b)
  link tr i := if i ∈ (layoutOf d bit tr).enabled then
    (layoutOf d bit tr).src i - (layoutOf d bit tr).dst i else 0

/-! ## The relation extracted for a description -/

/-- The width of the relation: the lanes before the two `LOGUP` outputs when
there is a table, all lanes otherwise, counted by the S8 walk (rule S8 makes
these the clean lanes), and at most the declared lane count. -/
def width : ℕ :=
  min d.protocol.lanes
    (if d.tables.length = 0 then (scope'Walk d).lanes.length else (scope'Walk d).lanes.length - 2)

/-- The relation: the first `width` lanes on the lifted witness (helper and
mask columns zero, copy coins zero) and the copy differences. -/
def relOf (pub : ℕ → E) (bit : ℕ → Bool) (ξ : E) (D : IOP.Geometry (cfgOf d) I₂ B E K)
    (zk : ZkWeights (cfgOf d) E K) : IOP.Relation (cfgOf d) B E where
  width := width d
  lane := Fin.castLEEmb (min_le_left _ _)
  lanes a r j :=
    (airOf d pub bit ξ D zk).rows ((0, 0), 0, 0)
      (fun col row => if h : col.val < (cfgOf d).base then D.b (a ⟨col.val, h⟩ row) else 0) r
      (Fin.castLE (min_le_left _ _) j)
  copies a := (airOf d pub bit ξ D zk).link (IOP.liftTrace (cfgOf d) D a)

end StarkGen.Bytecode
