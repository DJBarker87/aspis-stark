import StarkGen.Bytecode.Syntax
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Ring.Basic

/-!
# The interpreter as a fold over the program

`run d env` executes the instruction list of a description over any
commutative ring `F`; `result d env` is the evaluation of section 2 of
`AIR-FORMAT.md`:

    result = gate * (eq(zeta, alpha) * sum_i theta^i C_i + sum_j S_j).

This is the model of `crates/solmath-stark-air/src/eval.rs` (`evaluate`),
`src/logup.rs` and `src/poseidon.rs`. Registers start at zero except
register 1, which holds one; rule 6 (no read before a write) makes the
initial value of the other registers irrelevant. A block instruction
computes all its outputs from the registers before it writes any of them
(rule 7 makes its output block disjoint from its inputs, so this is the
order-free reading). Constants `k < P` are the natural-number casts into `F`;
`ξ` is the element `X` of `F = M[X]/(X^5 - X - 6)` used by `pack4`.
-/

open Finset

namespace StarkGen.Bytecode

variable {F : Type} [CommRing F]

/-- The run-time inputs of one evaluation (section 2). `pub p` is public
input `p` lifted to `F`; `bit p` is the value of a bit-typed input (its `pub`
is `1` or `0` accordingly); `claims o c` is the evaluation of column `c` at
opening `o`; `alpha j` and `ch i` are the sumcheck point and the challenges. -/
structure Env (F : Type) where
  xi : F
  pub : ℕ → F
  bit : ℕ → Bool
  claims : ℕ → ℕ → F
  alpha : ℕ → F
  ch : ℕ → F

/-- Registers, the constraint list `C` and the sum-term list `S`. -/
structure State (F : Type) where
  regs : ℕ → F
  cs : List F
  ss : List F

namespace State

def init : State F := ⟨fun i => if i = 1 then 1 else 0, [], []⟩

def set (s : State F) (d : ℕ) (v : F) : State F :=
  { s with regs := Function.update s.regs d v }

def setBlock (s : State F) (d m : ℕ) (f : ℕ → F) : State F :=
  { s with regs := fun i => if d ≤ i ∧ i < d + m then f (i - d) else s.regs i }

end State

/-- `pack4(a, b, c, d) = a + X b + X^2 c + X^3 d` (section 1). -/
def pack4 (ξ a b c e : F) : F := a + ξ * b + ξ ^ 2 * c + ξ ^ 3 * e

/-- `b ? x : 1 - x`. -/
def pick (b : Bool) (x : F) : F := if b then x else 1 - x

/-- `eq_row(x, r)` with `x_0` the most significant bit (section 1). -/
def eqRow (x : ℕ → F) (n r : ℕ) : F := ∏ j ∈ range n, pick (r.testBit (n - 1 - j)) (x j)

/-- `SELPROD` output `i` (section 4.5). -/
def selprodAt (x : ℕ → F) (first len i : ℕ) : F :=
  ∏ j ∈ range len, pick (i.testBit (len - 1 - j)) (x (first + j))

/-- Horner form of `sum_i theta^i C_i` (section 2). -/
def combine (θ : F) : List F → F
  | [] => 0
  | c :: cs => c + θ * combine θ cs

def sref (env : Env F) : SRef → F
  | .const k => (k : F)
  | .pub p => env.pub p

/-- Element `i` of a scalar block (section 4). -/
def bref (d : Description) (env : Env F) : BRef → ℕ → F
  | .pool j, i => ((d.consts.getD (j + i) 0 : ℕ) : F)
  | .pub p, i => env.pub (p + i)

def gateOpen (env : Env F) : Gate → Bool
  | .always => true
  | .ifOne p => env.bit p
  | .ifZero p => !env.bit p

/-! ## Poseidon2 (sections 3.6 and 4.7, `src/poseidon.rs`) -/

abbrev St (F : Type) := Fin 24 → F

def sbox (y : F) : F := y ^ 5

/-- The circulant `M4` with rows `(2,3,1,1), (1,2,3,1), (1,1,2,3), (3,1,1,2)`. -/
def m4 (a b c e : F) : Fin 4 → F :=
  ![2 * a + 3 * b + c + e, a + 2 * b + 3 * c + e, a + b + 2 * c + 3 * e, 3 * a + b + c + 2 * e]

def lane (g : Fin 6) (k : Fin 4) : Fin 24 := ⟨4 * g.val + k.val, by omega⟩

def m4At (t : St F) (g : Fin 6) : Fin 4 → F :=
  m4 (t (lane g 0)) (t (lane g 1)) (t (lane g 2)) (t (lane g 3))

/-- The external layer `E` as `external_linear` computes it: the `M4` output
of lane `i` plus the sum over the six groups of their `(i mod 4)`-th output. -/
def extL (t : St F) : St F := fun i =>
  let k : Fin 4 := ⟨i.val % 4, by omega⟩
  let g : Fin 6 := ⟨i.val / 4, by omega⟩
  m4At t g k + ∑ h : Fin 6, m4At t h k

/-- The internal layer `I`: `s'_0 = S - 2 s_0`, `s'_i = S + 2^{shifts[i-1]} s_i`. -/
def intL (P : Poseidon2) (t : St F) : St F := fun i =>
  if h : i.val = 0 then (∑ j, t j) - 2 * t i
  else (∑ j, t j) + 2 ^ (P.shifts ⟨i.val - 1, by omega⟩) * t i

def fullStep (c : St F) (t : St F) : St F := extL fun i => sbox (t i + c i)

def packed (ξ : F) (t : St F) (g : Fin 6) : F :=
  pack4 ξ (t (lane g 0)) (t (lane g 1)) (t (lane g 2)) (t (lane g 3))

/-! The `POS2` pieces of section 4.7 as separate definitions: the round
constants, the two-round lead (absorption `z + x` on the rate lanes), the
two-full-round step `full`, the quad chain of four internal rounds with its
three residuals, and the two-internal-round step `dbl`. -/

section Pos2
variable (P : Poseidon2)

def rcI (r : Fin 4) : St F := fun i => (P.rcInitial r i : F)
def rcF (r : Fin 4) : St F := fun i => (P.rcFinal r i : F)
def rcN (j : ℕ) : F := if h : j < 22 then (P.rcInternal ⟨j, h⟩ : F) else 0

def posLead (z x : St F) (rate : ℕ) : St F :=
  fullStep (rcI P 1) (fullStep (rcI P 0) (extL fun i => if i.val < rate then z i + x i else z i))

def posC₁ (loc : Fin 16 → F) : St F := fun i => loc 1 * rcI P 2 i + loc 9 * rcF P 0 i + loc 10 * rcF P 2 i
def posC₂ (loc : Fin 16 → F) : St F := fun i => loc 1 * rcI P 3 i + loc 9 * rcF P 1 i + loc 10 * rcF P 3 i

def posFull (z : St F) (loc : Fin 16 → F) : St F := fullStep (posC₂ P loc) (fullStep (posC₁ P loc) z)

def posQ (loc : Fin 16 → F) (j : ℕ) : F :=
  loc 2 * rcN P j + loc 3 * rcN P (4 + j) + loc 4 * rcN P (8 + j) + loc 5 * rcN P (12 + j)

/-- One internal round with S-box input `y` on lane 0 of `t`. -/
def intRound (t : St F) (y : F) : St F := intL P (Function.update t 0 (sbox y))

def posT₁ (z : St F) (loc : Fin 16 → F) : St F := intRound P z (z 0 + posQ P loc 0)
def posT₂ (z : St F) (u : Fin 3 → F) (loc : Fin 16 → F) : St F :=
  intRound P (posT₁ P z loc) (u 0 + posQ P loc 1)
def posT₃ (z : St F) (u : Fin 3 → F) (loc : Fin 16 → F) : St F :=
  intRound P (posT₂ P z u loc) (u 1 + posQ P loc 2)
def posQuad (z : St F) (u : Fin 3 → F) (loc : Fin 16 → F) : St F :=
  intRound P (posT₃ P z u loc) (u 2 + posQ P loc 3)

def posE (loc : Fin 16 → F) : F := loc 6 * rcN P 16 + loc 7 * rcN P 18 + loc 8 * rcN P 20
def posO (loc : Fin 16 → F) : F := loc 6 * rcN P 17 + loc 7 * rcN P 19 + loc 8 * rcN P 21
def posD₁ (z : St F) (loc : Fin 16 → F) : St F := intRound P z (z 0 + posE P loc)
def posDbl (z : St F) (loc : Fin 16 → F) : St F := intRound P (posD₁ P z loc) (posD₁ P z loc 0 + posO P loc)

/-- The seven `POS2` outputs (section 4.7). -/
def pos2Out (ξ : F) (z s x : St F) (u : Fin 3 → F) (blk : F) (loc : Fin 16 → F)
    (rate : ℕ) : Fin 7 → F := fun g =>
  let wl := loc 0
  let wf := loc 1 + loc 9 + loc 10
  let wq := loc 2 + loc 3 + loc 4 + loc 5
  let wd := loc 6 + loc 7 + loc 8
  if h : g.val < 6 then
    let k : Fin 6 := ⟨g.val, h⟩
    let target := packed ξ s k
    blk * (wl * (target - packed ξ (posLead P z x rate) k) + wf * (target - packed ξ (posFull P z loc) k) +
      wq * (target - packed ξ (posQuad P z u loc) k) + wd * (target - packed ξ (posDbl P z loc) k))
  else blk * (wq * pack4 ξ (u 0 - posT₁ P z loc 0) (u 1 - posT₂ P z u loc 0) (u 2 - posT₃ P z u loc 0) 0)

end Pos2

/-! ## LogUp (sections 3.8 and 4.8) -/

/-- `(start, len)` of window `w`; a concatenation refers to earlier windows. -/
def span (ws : List Window) : ℕ → ℕ → ℕ × ℕ
  | 0, _ => (0, 0)
  | fuel + 1, w =>
    match ws[w]? with
    | some (.direct st len) => (st, len)
    | some (.concat a b) => ((span ws fuel a).1, (span ws fuel a).2 + (span ws fuel b).2)
    | none => (0, 0)

def Table.span (tb : Table) (w : ℕ) : ℕ × ℕ := Bytecode.span tb.windows tb.windows.length w

/-- `W_w(λ) = sum_{i < len_w} λ^{i+1} z[start_w + i]`. -/
def windowValue (tb : Table) (zv : ℕ → F) (w : ℕ) (lam : F) : F :=
  ∑ i ∈ range (tb.span w).2, lam ^ (i + 1) * zv ((tb.span w).1 + i)

/-- The weight `[cond(e)]`. -/
def condVal (env : Env F) (e : Entry) : F :=
  if e.cond = 0 then 1 else if e.cond = 1 then (if env.bit e.condPub then 1 else 0)
  else (if env.bit e.condPub then 0 else 1)

/-- `ρ(e) · fp(e)` for one entry: the row indicator `hi[block] · lo[lo]` times
the fingerprint `tag_base + tag_delta + W_w(λ)`. -/
def entryVal (tb : Table) (zv hiv lov : ℕ → F) (lam : F) (e : Entry) : F :=
  hiv e.block * lov e.lo * ((tb.tagBase : F) + (e.tagDelta : F) + windowValue tb zv e.window lam)

/-- The sum of `f` over the entries of side `σ`. -/
def sideV (tb : Table) (f : Entry → F) (σ : ℕ) : F :=
  ((tb.entries.filter fun e => e.side = σ).map f).sum

/-- `d = act · DP · DC · (DP (h DC + NC) − DC NP)` from the side values `v` and
weights `w` (section 4.8). -/
def logupFinal (tb : Table) (v w : ℕ → F) (act chi h : F) : F :=
  let δ := fun σ => chi - v σ
  let P := range tb.nP
  let C := Ico tb.nP (tb.nP + tb.nC)
  let DP := ∏ σ ∈ P, δ σ
  let NP := ∑ σ ∈ P, w σ * ∏ τ ∈ P.erase σ, δ τ
  let DC := ∏ σ ∈ C, δ σ
  let NC := ∑ σ ∈ C, w σ * ∏ τ ∈ C.erase σ, δ τ
  act * DP * DC * (DP * (h * DC + NC) - DC * NP)

/-- Output `d[j]` of `LOGUP` for one repetition. `zv`, `hiv`, `lov` read the
window, `hi` and `lo` blocks. -/
def logupOut (tb : Table) (env : Env F) (zv hiv lov : ℕ → F) (act lam chi h : F) : F :=
  logupFinal tb (sideV tb (entryVal tb zv hiv lov lam))
    (sideV tb fun e => hiv e.block * lov e.lo * condVal env e) act chi h

/-! ## One instruction and the program -/

/-- The effect of one instruction (section 4). -/
def step (d : Description) (env : Env F) (s : State F) : Instr → State F
  | .add t a b => s.set t (s.regs a + s.regs b)
  | .sub t a b => s.set t (s.regs a - s.regs b)
  | .mul t a b => s.set t (s.regs a * s.regs b)
  | .sqr t a => s.set t (s.regs a ^ 2)
  | .mulc t a k => s.set t ((k : F) * s.regs a)
  | .addc t a k => s.set t (s.regs a + (k : F))
  | .fma t a b c => s.set t (s.regs a * s.regs b + s.regs c)
  | .sqsub t a => s.set t (s.regs a ^ 2 - s.regs a)
  | .pack4 t a b c e => s.set t (pack4 env.xi (s.regs a) (s.regs b) (s.regs c) (s.regs e))
  | .pma t acc k a b c e =>
    s.set t (s.regs acc + s.regs k * pack4 env.xi (s.regs a) (s.regs b) (s.regs c) (s.regs e))
  | .sum t rs => s.set t (rs.map s.regs).sum
  | .lanes t ts => s.set t (ts.map fun q =>
      if gateOpen env q.2.2 then sref env q.2.1 * s.regs q.1 else 0).sum
  | .linc t ts => s.set t (ts.map fun q => sref env q.2 * s.regs q.1).sum
  | .ldcol t c o => s.set t (env.claims o c)
  | .ldcols t c m o => s.setBlock t m fun i => env.claims o (c + i)
  | .ldpub t p => s.set t (env.pub p)
  | .ldch t i => s.set t (env.ch i)
  | .ldchs t i m => s.setBlock t m fun k => env.ch (i + k)
  | .ldk t k => s.set t (k : F)
  | .mulp t a p => s.set t (s.regs a * env.pub p)
  | .sel t p a b => s.set t (if env.bit p then s.regs a else s.regs b)
  | .emit a => { s with cs := s.cs ++ [s.regs a] }
  | .emitsum a => { s with ss := s.ss ++ [s.regs a] }
  | .selprod t first len => s.setBlock t (2 ^ len) fun i => selprodAt env.alpha first len i
  | .rowsel t r => s.set t (eqRow env.alpha d.shape.n r)
  | .selsum t set hi lo =>
    s.set t ((d.rowSets.getD set default).groups.map fun g =>
      (g.hi.map fun h => s.regs (hi + h)).sum * (g.lo.map fun l => s.regs (lo + l)).sum).sum
  | .dots t k flag ts =>
    let live := ts.filter fun q => gateOpen env q.gate
    s.setBlock t (k + if flag then 1 else 0) fun i =>
      if i < k then (live.map fun q => s.regs q.src * bref d env q.br i).sum
      else (live.map fun q => s.regs q.src).sum
  | .pos2 t z s' x u blk loc rate =>
    match d.poseidon with
    | none => s
    | some P =>
      let out := pos2Out P env.xi (fun i => s.regs (z + i)) (fun i => s.regs (s' + i))
        (fun i => s.regs (x + i)) (fun i => s.regs (u + i)) (s.regs blk) (fun i => s.regs (loc + i)) rate
      s.setBlock t 7 fun g => if h : g < 7 then out ⟨g, h⟩ else 0
  | .logup t tbl z hi lo act reps =>
    let tb := d.tables.getD tbl default
    s.setBlock t reps.length fun j =>
      let r := reps.getD j default
      logupOut tb env (fun i => s.regs (z + i)) (fun i => s.regs (hi + i)) (fun i => s.regs (lo + i))
        (s.regs act) (s.regs r.lam) (s.regs r.chi) (s.regs r.h)

/-- The program as a fold. -/
def run (d : Description) (env : Env F) : State F := d.code.foldl (step d env) State.init

/-- `eq(zeta, alpha) = prod_j (1 - zeta_j - alpha_j + 2 zeta_j alpha_j)`, `zeta_j = ch[zc + j]`. -/
def eqZeta (d : Description) (env : Env F) : F :=
  ∏ j ∈ range d.shape.n,
    (1 - env.ch (d.protocol.zc + j) - env.alpha j + 2 * env.ch (d.protocol.zc + j) * env.alpha j)

/-- sparse.rs::intervals after decoding the Shape suffix. -/
def intervals (d : Description) : List (ℕ × ℕ) :=
  if d.interval || d.activeRuns then d.active else [(0, 2^(d.shape.n-d.masked.toNat))]

def containsRow (rs : List (ℕ × ℕ)) (j : ℕ) : Bool :=
  rs.any fun p => p.1 ≤ j && j < p.2

def eqAt (n : ℕ) (y : Fin n → F) (k : ℕ) : F :=
  ∏ j : Fin n, pick (k.testBit (n - 1 - j.val)) (y j)

def below {n : ℕ} (A : ℕ) (x : Fin n → F) := ∑ j ∈ range A, eqAt n x j

def stepBit (a : Bool) (z v : F) :=
  if a then 1 - z * (1 - v) else (1 - z) * v

/-- sparse.rs::gate. The implicit half reduces to the old factor by below_half. -/
def runGate {n : ℕ} (rs : List (ℕ × ℕ)) (x : Fin n → F) :=
  (rs.map fun p => below p.2 x - below p.1 x).sum

/-- eval.rs::combine gates both sums, before adding the mask. -/
def result (d : Description) (env : Env F) : F :=
  let v := eqZeta d env * combine (env.ch d.protocol.thetaIndex) (run d env).cs + (run d env).ss.sum
  if d.masked then runGate (intervals d) (fun i : Fin d.shape.n => env.alpha i.val) * v else v

end StarkGen.Bytecode
