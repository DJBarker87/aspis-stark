import StarkGen.FiatShamir.Discharge.ModeData
import StarkGen.FiatShamir.Discharge.TestField
import StarkGen.FiatShamir.Discharge.TestHash
import StarkGen.Bytecode.DeclaredPayment
import StarkGen.Bytecode.Fibonacci

/-! Executable companion to `Rust.verifyInner` and `Rust.modeReport` for
differential TESTING against the Rust verifier. Functions that do not depend on
the noncomputable `AdjoinRoot` fields `F` and `G` are imported and run directly
from the proved model (`Rust.*`, `StarkGen.Bytecode.*`, `Declared.*`). Functions
below re-state the `F`/`G` arithmetic on the computable `F5`/`G10` limbs of
`Cost.Field`; their structural equalities with the model definitions are proved
in `TestEquiv.lean`. -/

open V2.Sound (p M)
open V2.Cost V2.Sound.RO StarkGen.Bytecode
open V2.Sound.RO.Exchange.Payload (word)
open scoped V2.Sound.Concrete
namespace StarkGen.FiatShamir.Discharge.Executable
open Rust

abbrev F := F5
abbrev G := G10
def toG := G10.ofF5
def toF := F5.ofM

def readF (x : Bytes) (i : ℕ) : F :=
  F5.ofVec fun j => (word x (20*i+4*j.val) : M)
def readG (x : Bytes) (i : ℕ) : G := ⟨readF x (2*i), readF x (2*i+1)⟩
def encodeG (v : G) : Bytes :=
  [v.lo,v.hi].flatMap fun a => (List.finRange 5).flatMap fun j => le32 (a.toVec j).val
def ordinarySampleF (b : Digest) : F :=
  F5.ofVec fun i => ((b.val / p^i.val % p : ℕ) : M)
def ordinarySampleG (lo hi : Digest) : G := ⟨ordinarySampleF lo, ordinarySampleF hi⟩

def sumL {A B : Type} [Zero B] [Add B] (xs : List A) (f : A → B) := (xs.map f).sum
def prodL {A B : Type} [One B] [Mul B] (xs : List A) (f : A → B) := (xs.map f).prod

namespace VM

namespace State

def init : State F := ⟨fun i => if i = 1 then 1 else 0, [], []⟩

def set (s : State F) (d : ℕ) (v : F) : State F :=
  { s with regs := Function.update s.regs d v }

def setBlock (s : State F) (d m : ℕ) (f : ℕ → F) : State F :=
  let xs := Array.ofFn (n := m) fun i => f i.val
  { s with regs := fun i =>
      if h : d ≤ i ∧ i < d + m then xs[i - d]'(by simp [xs]; omega) else s.regs i }

end State

/-- `pack4(a, b, c, d) = a + X b + X^2 c + X^3 d` (section 1). -/
def pack4 (ξ a b c e : F) : F := a + ξ * b + ξ ^ 2 * c + ξ ^ 3 * e

/-- `b ? x : 1 - x`. -/
def pick (b : Bool) (x : F) : F := if b then x else 1 - x

/-- `eq_row(x, r)` with `x_0` the most significant bit (section 1). -/
def eqRow (x : ℕ → F) (n r : ℕ) : F := prodL (List.range n) fun j => pick (r.testBit (n - 1 - j)) (x j)

/-- `SELPROD` output `i` (section 4.5). -/
def selprodAt (x : ℕ → F) (first len i : ℕ) : F :=
  prodL (List.range len) fun j => pick (i.testBit (len - 1 - j)) (x (first + j))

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

/-! ## Poseidon2 (sections 3.6 and 4.7, `src/poseidon.rs`)
Intermediate 24-lane states are stored in `Array F` (size 24) so Lean does not
eta-expand and re-evaluate earlier rounds on every lane lookup. -/

abbrev St (F : Type) := Fin 24 → F

def sbox (y : F) : F := y ^ 5

/-- The circulant `M4` with rows `(2,3,1,1), (1,2,3,1), (1,1,2,3), (3,1,1,2)`. -/
def m4 (a b c e : F) : Fin 4 → F :=
  ![2 * a + 3 * b + c + e, a + 2 * b + 3 * c + e, a + b + 2 * c + 3 * e, 3 * a + b + c + 2 * e]

def m4AtA (t : Array F) (g : Fin 6) : Fin 4 → F :=
  m4 (t.getD (4 * g.val) 0) (t.getD (4 * g.val + 1) 0)
     (t.getD (4 * g.val + 2) 0) (t.getD (4 * g.val + 3) 0)

def extLA (t : Array F) : Array F :=
  let ms := Array.ofFn (m4AtA t)
  let colSum := Array.ofFn fun k : Fin 4 =>
    sumL (List.finRange 6) fun h => (ms[h.val]'(by simp [ms])) k
  Array.ofFn fun i : Fin 24 =>
    let k : Fin 4 := ⟨i.val % 4, by omega⟩
    let g : Fin 6 := ⟨i.val / 4, by omega⟩
    (ms[g.val]'(by simp [ms])) k + colSum[k.val]'(by simp [colSum])

def intLA (P : Poseidon2) (t : Array F) : Array F :=
  let total := sumL (List.finRange 24) fun j => t.getD j.val 0
  Array.ofFn fun i : Fin 24 =>
    if h : i.val = 0 then total - 2 * t.getD 0 0
    else total + 2 ^ (P.shifts ⟨i.val - 1, by omega⟩) * t.getD i.val 0

def fullStepA (c t : Array F) : Array F :=
  extLA (Array.ofFn fun i : Fin 24 => sbox (t.getD i.val 0 + c.getD i.val 0))

def packedA (ξ : F) (t : Array F) (g : Fin 6) : F :=
  pack4 ξ (t.getD (4 * g.val) 0) (t.getD (4 * g.val + 1) 0)
          (t.getD (4 * g.val + 2) 0) (t.getD (4 * g.val + 3) 0)

section Pos2
variable (P : Poseidon2)

def rcIA (r : Fin 4) : Array F := Array.ofFn fun i : Fin 24 => (P.rcInitial r i : F)
def rcFA (r : Fin 4) : Array F := Array.ofFn fun i : Fin 24 => (P.rcFinal r i : F)
def rcN (j : ℕ) : F := if h : j < 22 then (P.rcInternal ⟨j, h⟩ : F) else 0

def posLeadA (z x : Array F) (rate : ℕ) : Array F :=
  fullStepA (rcIA P 1) (fullStepA (rcIA P 0) (extLA (Array.ofFn fun i : Fin 24 =>
    if i.val < rate then z.getD i.val 0 + x.getD i.val 0 else z.getD i.val 0)))

def posC₁A (loc : Array F) : Array F :=
  let l1 := loc.getD 1 0; let l9 := loc.getD 9 0; let l10 := loc.getD 10 0
  Array.ofFn fun i : Fin 24 =>
    l1 * (P.rcInitial 2 i : F) + l9 * (P.rcFinal 0 i : F) + l10 * (P.rcFinal 2 i : F)

def posC₂A (loc : Array F) : Array F :=
  let l1 := loc.getD 1 0; let l9 := loc.getD 9 0; let l10 := loc.getD 10 0
  Array.ofFn fun i : Fin 24 =>
    l1 * (P.rcInitial 3 i : F) + l9 * (P.rcFinal 1 i : F) + l10 * (P.rcFinal 3 i : F)

def posFullA (z loc : Array F) : Array F :=
  fullStepA (posC₂A P loc) (fullStepA (posC₁A P loc) z)

def posQA (loc : Array F) (j : ℕ) : F :=
  loc.getD 2 0 * rcN P j + loc.getD 3 0 * rcN P (4 + j) +
  loc.getD 4 0 * rcN P (8 + j) + loc.getD 5 0 * rcN P (12 + j)

def intRoundA (t : Array F) (y : F) : Array F :=
  intLA P (t.setIfInBounds 0 (sbox y))

def posEA (loc : Array F) : F :=
  loc.getD 6 0 * rcN P 16 + loc.getD 7 0 * rcN P 18 + loc.getD 8 0 * rcN P 20

def posOA (loc : Array F) : F :=
  loc.getD 6 0 * rcN P 17 + loc.getD 7 0 * rcN P 19 + loc.getD 8 0 * rcN P 21

def posDblA (z loc : Array F) : Array F :=
  let d₁ := intRoundA P z (z.getD 0 0 + posEA P loc)
  intRoundA P d₁ (d₁.getD 0 0 + posOA P loc)

/-- The seven `POS2` outputs (section 4.7), materialized once as a 7-element array. -/
def pos2OutA (ξ : F) (z s x u : Array F) (blk : F) (loc : Array F) (rate : ℕ) : Array F :=
  let wl := loc.getD 0 0
  let wf := loc.getD 1 0 + loc.getD 9 0 + loc.getD 10 0
  let wq := loc.getD 2 0 + loc.getD 3 0 + loc.getD 4 0 + loc.getD 5 0
  let wd := loc.getD 6 0 + loc.getD 7 0 + loc.getD 8 0
  let lead := posLeadA P z x rate
  let full := posFullA P z loc
  let t₁ := intRoundA P z (z.getD 0 0 + posQA P loc 0)
  let t₂ := intRoundA P t₁ (u.getD 0 0 + posQA P loc 1)
  let t₃ := intRoundA P t₂ (u.getD 1 0 + posQA P loc 2)
  let quad := intRoundA P t₃ (u.getD 2 0 + posQA P loc 3)
  let dbl := posDblA P z loc
  Array.ofFn fun g : Fin 7 =>
    if h : g.val < 6 then
      let k : Fin 6 := ⟨g.val, h⟩
      let target := packedA ξ s k
      blk * (wl * (target - packedA ξ lead k) + wf * (target - packedA ξ full k) +
        wq * (target - packedA ξ quad k) + wd * (target - packedA ξ dbl k))
    else blk * (wq * pack4 ξ (u.getD 0 0 - t₁.getD 0 0) (u.getD 1 0 - t₂.getD 0 0)
      (u.getD 2 0 - t₃.getD 0 0) 0)

end Pos2

/-! ## LogUp (sections 3.8 and 4.8) -/

def windowValue (tb : Table) (zv : ℕ → F) (w : ℕ) (lam : F) : F :=
  sumL (List.range (tb.span w).2) fun i => lam ^ (i + 1) * zv ((tb.span w).1 + i)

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
weights `w` (section 4.8). Side values and weights are materialized once. -/
def logupFinal (tb : Table) (v w : ℕ → F) (act chi h : F) : F :=
  let vc := Array.ofFn (n := tb.nP + tb.nC) fun i => v i.val
  let wc := Array.ofFn (n := tb.nP + tb.nC) fun i => w i.val
  let δ := fun σ => chi - vc.getD σ 0
  let P := List.range tb.nP
  let C := (List.range tb.nC).map (tb.nP + ·)
  let DP := prodL P fun σ => δ σ
  let NP := sumL P fun σ => wc.getD σ 0 * prodL (P.erase σ) fun τ => δ τ
  let DC := prodL C fun σ => δ σ
  let NC := sumL C fun σ => wc.getD σ 0 * prodL (C.erase σ) fun τ => δ τ
  act * DP * DC * (DP * (h * DC + NC) - DC * NP)

/-- Output `d[j]` of `LOGUP` for one repetition. `zv`, `hiv`, `lov` read the
window, `hi` and `lo` blocks. -/
def logupOut (tb : Table) (env : Env F) (zv hiv lov : ℕ → F) (act lam chi h : F) : F :=
  logupFinal tb (sideV tb (entryVal tb zv hiv lov lam))
    (sideV tb fun e => hiv e.block * lov e.lo * condVal env e) act chi h

/-! ## One instruction and the program -/

/-- The effect of one instruction (section 4). -/
def step (d : Description) (env : Env F) (s : State F) : Instr → State F
  | .add t a b => State.set s t (s.regs a + s.regs b)
  | .sub t a b => State.set s t (s.regs a - s.regs b)
  | .mul t a b => State.set s t (s.regs a * s.regs b)
  | .sqr t a => State.set s t (s.regs a ^ 2)
  | .mulc t a k => State.set s t ((k : F) * s.regs a)
  | .addc t a k => State.set s t (s.regs a + (k : F))
  | .fma t a b c => State.set s t (s.regs a * s.regs b + s.regs c)
  | .sqsub t a => State.set s t (s.regs a ^ 2 - s.regs a)
  | .pack4 t a b c e => State.set s t (pack4 env.xi (s.regs a) (s.regs b) (s.regs c) (s.regs e))
  | .pma t acc k a b c e =>
    State.set s t (s.regs acc + s.regs k * pack4 env.xi (s.regs a) (s.regs b) (s.regs c) (s.regs e))
  | .sum t rs => State.set s t (rs.map s.regs).sum
  | .lanes t ts => State.set s t (ts.map fun q =>
      if gateOpen env q.2.2 then sref env q.2.1 * s.regs q.1 else 0).sum
  | .linc t ts => State.set s t (ts.map fun q => sref env q.2 * s.regs q.1).sum
  | .ldcol t c o => State.set s t (env.claims o c)
  | .ldcols t c m o => State.setBlock s t m fun i => env.claims o (c + i)
  | .ldpub t p => State.set s t (env.pub p)
  | .ldch t i => State.set s t (env.ch i)
  | .ldchs t i m => State.setBlock s t m fun k => env.ch (i + k)
  | .ldk t k => State.set s t (k : F)
  | .mulp t a p => State.set s t (s.regs a * env.pub p)
  | .sel t p a b => State.set s t (if env.bit p then s.regs a else s.regs b)
  | .emit a => { s with cs := s.cs ++ [s.regs a] }
  | .emitsum a => { s with ss := s.ss ++ [s.regs a] }
  | .selprod t first len => State.setBlock s t (2 ^ len) fun i => selprodAt env.alpha first len i
  | .rowsel t r => State.set s t (eqRow env.alpha d.shape.n r)
  | .selsum t set hi lo =>
    let r := Array.ofFn (n := d.nRegs) fun i => s.regs i.val
    let rg := fun i => if h : i < d.nRegs then r[i]'(by simp [r, h]) else s.regs i
    State.set s t ((d.rowSets.getD set default).groups.map fun g =>
      (g.hi.map fun h => rg (hi + h)).sum * (g.lo.map fun l => rg (lo + l)).sum).sum
  | .dots t k flag ts =>
    let r := Array.ofFn (n := d.nRegs) fun i => s.regs i.val
    let rg := fun i => if h : i < d.nRegs then r[i]'(by simp [r, h]) else s.regs i
    let live := ts.filter fun q => gateOpen env q.gate
    State.setBlock s t (k + if flag then 1 else 0) fun i =>
      if i < k then (live.map fun q => rg q.src * bref d env q.br i).sum
      else (live.map fun q => rg q.src).sum
  | .pos2 t z s' x u blk loc rate =>
    match d.poseidon with
    | none => s
    | some P =>
      let r := Array.ofFn (n := d.nRegs) fun i => s.regs i.val
      let rg := fun i => if h : i < d.nRegs then r[i]'(by simp [r, h]) else s.regs i
      let zv := Array.ofFn (n := 24) fun i => rg (z + i.val)
      let sv := Array.ofFn (n := 24) fun i => rg (s' + i.val)
      let xv := Array.ofFn (n := 24) fun i => rg (x + i.val)
      let uv := Array.ofFn (n := 3) fun i => rg (u + i.val)
      let locv := Array.ofFn (n := 16) fun i => rg (loc + i.val)
      let out := pos2OutA P env.xi zv sv xv uv (rg blk) locv rate
      State.setBlock s t 7 fun g => out.getD g 0
  | .logup t tbl z hi lo act reps =>
    let r := Array.ofFn (n := d.nRegs) fun i => s.regs i.val
    let rg := fun i => if h : i < d.nRegs then r[i]'(by simp [r, h]) else s.regs i
    let tb := d.tables.getD tbl default
    State.setBlock s t reps.length fun j =>
      let rep := reps.getD j default
      logupOut tb env (fun i => rg (z + i)) (fun i => rg (hi + i)) (fun i => rg (lo + i))
        (rg act) (rg rep.lam) (rg rep.chi) (rg rep.h)

/-- The program as a fold. -/
def run (d : Description) (env : Env F) : State F := d.code.foldl (step d env) State.init

/-- `eq(zeta, alpha) = prod_j (1 - zeta_j - alpha_j + 2 zeta_j alpha_j)`, `zeta_j = ch[zc + j]`. -/
def eqZeta (d : Description) (env : Env F) : F :=
  prodL (List.range d.shape.n) fun j =>
    (1 - env.ch (d.protocol.zc + j) - env.alpha j + 2 * env.ch (d.protocol.zc + j) * env.alpha j)

def eqAt (n : ℕ) (y : Fin n → F) (k : ℕ) : F :=
  prodL (List.finRange n) fun j => pick (k.testBit (n - 1 - j.val)) (y j)

def below {n : ℕ} (A : ℕ) (x : Fin n → F) := sumL (List.range A) fun j => eqAt n x j

/-- sparse.rs::gate. The implicit half reduces to the old factor by below_half. -/
def runGate {n : ℕ} (rs : List (ℕ × ℕ)) (x : Fin n → F) :=
  (rs.map fun p => below p.2 x - below p.1 x).sum

/-- eval.rs::combine gates both sums, before adding the mask. -/
def result (d : Description) (env : Env F) : F :=
  let v := eqZeta d env * combine (env.ch d.protocol.thetaIndex) (run d env).cs + (run d env).ss.sum
  if d.masked then runGate (intervals d) (fun i : Fin d.shape.n => env.alpha i.val) * v else v

end VM
abbrev E := F
def succPt (n : ℕ) (x : Fin n → E) : Fin n → E := fun j =>
  let c := prodL (List.finRange n) fun k => if j < k then x k else 1
  x j + c - 2 * x j * c

/-- The opening map `π_o` of format section 2. -/
def openPt (n : ℕ) : Opening → (Fin n → E) → Fin n → E
  | .identity, x => x
  | .successor, x => succPt n x
  | .xor m, x => fun j => if m.testBit (n - 1 - j.val) then 1 - x j else x j

def termEnv (pub : ℕ → E) (bit : ℕ → Bool) (ξ : E) (n : ℕ) (ch : ℕ → E) (α : Fin n → E)
    (cl : ℕ → ℕ → E) : Env E :=
  { xi := ξ, pub := pub, bit := bit, claims := cl,
    alpha := fun j => if h : j < n then α ⟨j, h⟩ else 0, ch := ch }

def decodeFSlice (x : Bytes) (count : ℕ) : Option (List F) := do
  guard (x.length = 20*count)
  guard (scanWordsCanonical x)
  return (List.range count).map (readF x)

def publicValue (d : Description) (x : Bytes) (i : ℕ) : F :=
  let off := ((d.pubs.take i).map fun t => if t == .ext then 20 else 4).sum
  match d.pubs[i]? with
  | none => 0
  | some .ext => readF (x.drop off) 0
  | _ => toF (word x off : M)

def evaluate (d : Description) (pub : List Bytes) (claims alpha ch : List F) : Option F := do
  checkPublics d pub.flatten
  guard (claims.length = d.shape.nOpen * d.shape.nCols ∧
    alpha.length = d.shape.n ∧ ch.length = d.protocol.nCh)
  return VM.result d (termEnv (publicValue d pub.flatten) (publicBit pub.flatten)
    (⟨0,1,0,0,0⟩ : F5) d.shape.n (fun i => ch.getD i 0)
    (fun i => alpha.getD i.val 0) (fun i j => claims.getD (i*d.shape.nCols+j) 0))

def scalarF (hash : Hash) (s : Digest) (r : ℕ) (payload : Bytes) : Option (F × Digest) := do
  let a ← hash (absorbInput s r payload)
  let b ← hash (octets a ++ [1])
  let next ← hash (octets a ++ [2])
  return (ordinarySampleF b, next)

def scalarG (hash : Hash) (s : Digest) (r : ℕ) (payload : Bytes) : Option (G × Digest) := do
  let a ← hash (absorbInput s r payload)
  let lo ← hash (octets a ++ [1, 0])
  let hi ← hash (octets a ++ [1, 1])
  let next ← hash (octets a ++ [2])
  return (ordinarySampleG lo hi, next)

def sampleAffineG (hash : Hash) (s : Digest) (r : ℕ) (payload : Bytes) (cols : ℕ) :
    Option (List G × Digest) := do
  let a ← hash (absorbInput s r payload)
  let tail ← (List.range (cols-1)).mapM fun j => do
    let lo ← hash (octets a ++ [1, (j+1).toUInt8, 0])
    let hi ← hash (octets a ++ [1, (j+1).toUInt8, 1])
    return ordinarySampleG lo hi
  let next ← hash (octets a ++ [2])
  return (1 :: tail, next)

def circlePoint (t : F) : Option (F × F) := do
  guard (t ≠ F5.ofM t.c0 ∧ 1 + t^2 ≠ 0)
  return ((1-t^2)/(1+t^2), 2*t/(1+t^2))

def drawOOD (hash : Hash) (a : Digest) (j : ℕ) :
    ℕ → ℕ → Option ((F × F) × UInt8) :=
  Rust.retry (fun c => hash (octets a ++ [1,j.toUInt8,c.toUInt8]))
    (circlePoint ∘ ordinarySampleF)

def sampleOOD (d : Description) (s : Digest) (row : ℕ) (record : Bytes) (hash : Hash) :
    Option (Digest × List (F × F)) := do
  let a ← hash (semanticInput s row record)
  let hits ← (List.range d.protocol.oodPoints).mapM fun j =>
    drawOOD hash a j d.protocol.oodMaxAttempts 0
  let z := hits.map Prod.fst
  guard z.Nodup
  let next ← hash (octets a ++ (2 :: hits.map Prod.snd))
  return (next, z)

def roundEval (x : Bytes) (deg : ℕ) (running alpha : F) : Option F := do
  guard (2 ≤ deg)
  let cs ← decodeFSlice x deg
  let c₀ := cs.getD 0 0
  let c₁ := running - (2*c₀ + cs.tail.sum)
  return (c₀ :: c₁ :: cs.tail).foldr (fun c a => c + alpha*a) 0

def readRow (l : Layout) (d : Description) (r : ℕ) (sem : Bytes) (pos : ℕ)
    (hash : Hash) (state : Digest) (running : F) : Option (ℕ × Digest × F × F) := do
  let (_,size) ← semShape d r
  let stop := pos+5+size
  guard (stop ≤ sem.length)
  let record := slice sem pos (5+size)
  let payload ← parseRecord d r record
  let a ← hash (semanticInput state r record)
  let b ← hash (octets a ++ [1])
  let sample := ordinarySampleF b
  let next ← hash (octets a ++ [2])
  let total ← if r < l.firstRound then do
      if r+1 = l.firstRound then
        guard (scanWordsCanonical payload)
        pure (readF payload 0)
      else pure running
    else roundEval payload d.protocol.sumcheckDegree running sample
  return (stop,next,sample,total)

structure SemanticOut where
  alpha : List F
  values : List F
  challenges : List F
  state : Digest

def readSemanticFrom (l : Layout) (d : Description) (start : Bytes → Hash → Option Digest) (pub : List Bytes)
    (sem : Bytes) (hash : Hash) : Option SemanticOut := do
  guard (sem.length = l.semanticBytes)
  let initial ← start (sem.take 32) hash
  let mut state := initial
  let mut pos := 32
  let mut running : F := 0
  let mut draws : List F := []
  for row in List.range l.claimsRow do
    let (stop, next, sample, total) ← readRow l d row sem pos hash state running
    state := next
    pos := stop
    running := total
    draws := draws ++ [sample]
  let challenges := draws.take l.firstRound
  let alpha := draws.drop l.firstRound
  let payload ← parseRecord d l.claimsRow (sem.drop pos)
  let values ← decodeFSlice payload ((d.shape.nOpen+1)*l.cols)
  let n := d.shape.nOpen*l.cols
  let c ← evaluate d pub (values.take n) alpha challenges
  guard (running = values.getD (n+d.protocol.maskCol) 0 + challenges.getD (l.firstRound-1) 0 * c)
  return ⟨alpha, values, challenges, state⟩

def readSemantic (l : Layout) (d : Description) (airId : Digest) (pub : List Bytes)
    (sem : Bytes) (hash : Hash) : Option SemanticOut :=
  readSemanticFrom l d (seed d airId pub) pub sem hash

def batchClaim (d : Description) (g : List G) (values : List F) (ood : Bytes)
    (boundary : G) (kappa : F) : G :=
  let h := fun j =>
    let ends := (List.range d.protocol.oodPoints).map fun k => readF ood (k*g.length+j)
    let opens := (List.range (d.shape.nOpen+1)).map fun k => values.getD (k*g.length+j) 0
    (opens ++ ends).foldr (fun c a => c + kappa*a) 0
  let rest := (List.range (g.length-1)).map fun i => g.getD (i+1) 0 * toG (h (i+1))
  boundary + toG kappa * (toG (h 0) + rest.sum)

open V2.ZK.Honest.Trial.Domain (rev)
def power (n : ℕ) : M × M :=
  binary V2.ZK.Honest.Trial.Domain.mul (1,0) V2.ZK.Honest.Trial.Domain.g n

def fibrePoint (L u : ℕ) : M × M :=
  power (2^(30-L) + 2^(32-L)*rev (L-2) u)

def doubleX {K : Type} [Add K] [Sub K] [Mul K] [One K] [OfNat K 2] [Pow K ℕ] (x : K) := 2*x^2 - 1

def checkedGeometry (d : Description) (qs : List ℕ) (hints : Bytes) : Option Geometry := do
  let n := d.protocol.queries
  let L := d.shape.n + d.protocol.logBlowup
  guard (hints.length = n*20 ∧ qs.length = n)
  let rows ← (List.range n).mapM fun i => do
    let u := qs.getD i 0
    guard (u < 2^(L-2))
    let (cx,cy) := fibrePoint L u
    let lx := doubleX (fibrePoint L (u/4*4)).1
    let ly := doubleX (fibrePoint L (u/4*4+3)).1
    let z := doubleX lx
    let inv ← [cx,cy,lx,ly,z].zipIdx.mapM fun (v,k) => do
      let w := word hints (20*i + 4*k)
      guard (w < p ∧ (w:M)*v = 1)
      return (w:M)
    return (inv,z)
  return ⟨rows.map Prod.fst, rows.map Prod.snd⟩

def powersF (x : F) (n : ℕ) := (List.range n).map fun k => x^k

structure Projected where
  circle : List F
  line : List (F × F)

def projected (w : List F) (geo : Geometry) : Projected :=
  let ix := fun i k => toF ((geo.inverses.getD i []).getD k 0)
  let r := fun i => w.getD i 0 / 4
  let is := List.range w.length
  ⟨(List.range 4).flatMap fun k => is.map fun i =>
    r i * [1, ix i 1, ix i 0, ix i 0 * ix i 1].getD k 0,
   is.map fun i => (r i,r i * ix i 4)⟩

def colValue (d : Description) (l : Layout) (q : Bytes) (j k : ℕ) : F :=
  let b := d.shape.nBase
  let h := d.shape.nC2
  if j < b then toF (word q (k*l.c1Point+4*j) : M)
  else if j < b+h then readF (q.drop (l.c1Leaf+k*l.c2Point)) (j-b)
  else readF (q.drop (k*l.c1Point+4*b)) (j-(b+h))

def channels4 {K : Type} [Add K] [Sub K] [Mul K] [One K] [OfNat K 2] [Pow K ℕ] (a b c d x y : K) : Fin 4 → K :=
  ![a+b+(c+d), (a-b)*x+(d-c)*y, a+b-(c+d), (a-b)*x-(d-c)*y]

def jointBaseGA (d : Description) (l : Layout) (openings : Bytes) (g : List G)
    (circle : List F) : Array G :=
  let n := d.protocol.queries
  let opens := Array.ofFn (n := n) fun i => slice openings (i.val*l.opening) l.opening
  Array.ofFn fun k : Fin 4 =>
    let val := fun j => sumL (List.range n) fun i =>
      let q := if h : i < n then opens[i]'(by simp [opens, h]) else slice openings (i*l.opening) l.opening
      let v := colValue d l q j
      channels4 (v 0) (v 1) (v 2) (v 3) 1 1 k * circle.getD (k.val*n+i) 0
    toG (val 0) + sumL (List.range (l.cols-1)) fun j => g.getD (j+1) 0 * toG (val (j+1))

def jointBaseG (d : Description) (l : Layout) (openings : Bytes) (g : List G)
    (circle : List F) : Fin 4 → G :=
  fun k => (jointBaseGA d l openings g circle).getD k.val 0

def cubicG (x : G) (v : Fin 4 → G) := ((v 3*x + v 2)*x + v 1)*x + v 0

def lineSumsAndCubicG (l : Layout) (openings : Bytes) (qs : List ℕ) (geo : Geometry)
    (w : List F) (line : List (F × F)) (fold : G × G) (merged : Fin 4 → G) : G × G × G :=
  let vs := Array.ofFn (n := qs.length) fun i =>
    openings.drop (i.val*l.opening+l.c1Leaf+l.c2Leaf+64)
  let v := fun i =>
    readG (if h : i < qs.length then vs[i]'(by simp [vs, h])
      else openings.drop (i*l.opening+l.c1Leaf+l.c2Leaf+64))
  let scale := fun i k => toG (toF ((geo.inverses.getD i []).getD k 0))
  let out := fun k : Fin 4 => sumL (List.range qs.length) fun i =>
    let r := line.getD i (0,0)
    channels4 (v i 0) (v i 1) (v i 2) (v i 3) (scale i 2) (scale i 3) k *
      toG (if k.val < 2 then r.1 else r.2)
  (cubicG fold.1 merged,
    sumL (List.range qs.length) fun i => v i (qs.getD i 0 % 4) * toG (w.getD i 0),
    cubicG fold.2 out)

def finishRelationRoundG (x : Bytes) (alpha claim : G) : G :=
  (List.range 7).foldr (fun j acc =>
    (if j < 4 then readG x j else if j = 4 then claim/4-readG x 0 else readG x (j-1))
      + alpha * acc) 0

def finalRoundsG (hash : Hash) (s : Digest) (cert : Bytes) (start : G) (n : ℕ) :
    Option (G × Digest × List F) := do
  let mut current := start
  let mut state := s
  let mut rs := []
  for i in List.range n do
    let x := slice cert (80*i) 80
    guard (x.length = 80)
    guard (scanWordsCanonical x)
    let c₀ := readG x 0
    let c₂ := readG x 1
    let (r,next) ← scalarF hash state (50+i) x
    let c₁ := current - c₀ - c₀ - c₂
    current := (c₂*toG r + c₁)*toG r + c₀
    state := next
    rs := rs ++ [r]
  return (current,state,rs)

abbrev Digit := Fin 4 → F

def equalityTables (r : List F) : List F × List Digit :=
  let digits := (List.range (r.length/2)).map fun i =>
    let a := r.getD (2*i) 0
    let b := r.getD (2*i+1) 0
    ![1-a-b+a*b,a-a*b,b-a*b,a*b]
  let eq := r.foldl (fun t z => t.map (fun a => a-a*z) ++ t.map (· * z)) [1]
  (eq,digits)

def finalMessageAtG (x : Bytes) (eq : List F) : G :=
  sumL (List.range eq.length) fun i => readG x i * toG (eq.getD i 0)

def queryWeightMlePairs (geo : Geometry) (r : List F) (digits : List Digit) (w : List F) : F :=
  sumL (List.range w.length) fun i => w.getD i 0 *
    prodL (List.range digits.length) fun j =>
      let node := (doubleX^[2*j+1]) (geo.lineZ.getD i 0)
      let a := toF (node-1)
      let b := toF (doubleX node-1)
      1 + r.getD (2*j) 0*a + r.getD (2*j+1) 0*b + digits.getD j 0 3*a*b

structure PointWeights where
  levels : ℕ
  wide : List (List Digit)

def pointWeights (d : Description) (z : List (F × F)) : PointWeights :=
  let levels := d.shape.n / 2
  ⟨levels, z.map fun pt => (List.range levels).map fun i =>
    let x := if i = 0 then pt.2 else (doubleX^[2*i-1]) pt.1
    let y := if i = 0 then pt.1 else doubleX x
    ![1,x,y,x*y]⟩

def scaleG (q : List F) (tau : ℕ) (a : G) : G :=
  let x := toG (q.getD (q.length-1-2*tau) 0)
  let y := toG (q.getD (q.length-2-2*tau) 0)
  let lo := (a^3-1)*x+1
  let hi := (a-a^2)*x+a^2
  (hi-lo)*y + lo

def openingPoint (o : Opening) (alpha : List F) : List F :=
  List.ofFn (openPt alpha.length o fun i => alpha.getD i.val 0)

def openingTerm (d : Description) (alpha : List F) (fold : G × G) (r : List F)
    (kappa : F) (j : ℕ) : G :=
  let q := openingPoint (d.openingAt j) alpha
  let tau := fun k => d.shape.tau.getD k 0
  let prod := prodL (List.range r.length) fun i =>
    let x := q.getD (d.shape.n-1-2*tau (2+i/2)-i%2) 0
    let t := r.getD i 0
    1-t+x*(2*t-1)
  scaleG q (tau 0) fold.1 * scaleG q (tau 1) fold.2 * toG (prod*kappa^(1+j))

/-- Matrix contribution of an OOD point. -/
def wideTerm (wf : List Digit) (digits : List Digit) (u v : Fin 4) : F :=
  wf.getD 0 0 u * wf.getD 1 0 v *
    prodL (List.range digits.length) fun i => sumL (List.finRange 4) fun k => digits.getD i 0 k * wf.getD (i+2) 0 k

def atTableG (pw : PointWeights) (d : Description) (alpha : List F) (fold : G × G)
    (kappa : F) (r _eq : List F) (digits : List Digit) : G :=
  let m := fun u v => sumL (List.range d.protocol.oodPoints) fun j =>
    kappa^(1+(d.shape.nOpen+1)+j) * wideTerm (pw.wide.getD j []) digits u v
  let wide := sumL (List.finRange 4) fun v => fold.2^perm v *
    sumL (List.finRange 4) fun u => fold.1^perm u * toG (m u v)
  let opens := sumL (List.range d.shape.nOpen) fun j => openingTerm d alpha fold r kappa j
  (wide + opens) / 16

def maskMatrix (d : Description) (suffix : Option Declared.Layout) (alpha eq : List F)
    (kappa : F) (u v : Fin 4) : F :=
  let boundary := match suffix with
    | none => 0
    | some a => sumL (List.range eq.length) fun b =>
        if Declared.boundaryBit a (16*b+4*v.val+u.val) then eq.getD b 0 else 0
  let kpow := kappa^(1+d.shape.nOpen)
  boundary + sumL (List.range d.shape.n) fun i =>
    sumL (List.range (d.protocol.sumcheckDegree+1)) fun l =>
      let j := maskPosition d suffix i l
      if j%4 = u.val ∧ (j/4)%4 = v.val then
        kpow * (alpha.getD i 0)^l * eq.getD (j/16) 0
      else 0

structure Receipt where
  first : Digest
  second : Digest
  folded : Digest
  affine : List G
  alpha : G
  beta : G
  final : Bytes

abbrev TableWeight := PointWeights → Description → List F → G × G → F →
  List F → List F → List Digit → G

def withMask (suffix : Option Declared.Layout) : TableWeight :=
  fun pw d alpha fold kappa r eq digits =>
    let matrix := maskMatrix d suffix alpha eq kappa
    let part := sumL (List.finRange 4) fun v => fold.2^perm v *
      sumL (List.finRange 4) fun u => fold.1^perm u * toG (matrix u v)
    atTableG pw d alpha fold kappa r eq digits + part / 16

def tableFor (d : Description) (suffix : Option Declared.Layout) : TableWeight :=
  if d.masked || suffix.isSome then withMask suffix else atTableG

def checkedRows (d : Description) (start : Bytes → Hash → Option Digest)
    (table : TableWeight) (l : Layout) (pub : List Bytes)
    (proof : Bytes) (hash : Hash) : Option (List ℕ × Receipt) := do
  let sem := slice proof 16 l.semanticBytes
  let out ← readSemanticFrom l d start pub sem hash
  let record := sem.drop (l.semanticBytes - (5+l.claimsPayload))
  let (state,z) ← sampleOOD d out.state l.claimsRow record hash
  let roots := (digest sem 0, digest sem (32+5*d.protocol.preC2+5))
  let ood := slice proof l.ood (l.inactive-l.ood)
  let boundary := slice proof l.inactive 40
  let round₀ := slice proof l.round0 240
  let round₁ := slice proof l.round1 240
  let msg := slice proof l.finalMsg (l.openings-l.finalMsg)
  let initial ← hash (newInput (d.domains.opening.map Nat.toUInt8) d.domains.variant.toUInt8 state)
  let (g,s₁) ← sampleAffineG hash initial 30 ood l.cols
  let (kappa,s₂) ← scalarF hash s₁ 31 boundary
  let (a,s₃) ← scalarG hash s₂ 32 round₀
  let (b,s₄) ← scalarG hash s₃ 33 (slice proof l.foldedRoot 272)
  let (qs,s₅) ← queries hash s₄ d 34 msg
  let (rho,openingState) ← scalarF hash s₅ 35 []
  let claim := batchClaim d g out.values ood (readG boundary 0) kappa
  let geo ← checkedGeometry d qs (proof.drop l.geometry)
  let w := powersF rho d.protocol.queries
  let openings := slice proof l.openings (l.slot 0-l.openings)
  let proj := projected w geo
  let mergedA := jointBaseGA d l openings g proj.circle
  let (lhs₁,rhs₁,rhs₂) := lineSumsAndCubicG l openings qs geo w proj.line (a,b) (fun k => mergedA.getD k.val 0)
  guard (lhs₁ = rhs₁)
  let claim₀ := finishRelationRoundG round₀ a claim
  let claim₁ := finishRelationRoundG round₁ b claim₀
  let (lam,s₆) ← scalarF hash openingState 49 (encodeG claim₁ ++ encodeG rhs₂)
  let cert := slice proof l.certificate (l.geometry-l.certificate)
  let (current,_,r) ← finalRoundsG hash s₆ cert (claim₁+rhs₂*toG lam) (d.shape.n-4)
  let (eq,digits) := equalityTables r
  let f := finalMessageAtG msg eq
  let weights := pointWeights d z
  let wt := table weights d out.alpha (a,b) kappa r eq digits
  let query := queryWeightMlePairs geo r digits w
  guard (f * (wt + toG (query*lam)) = current)
  return (qs,⟨roots.1, roots.2, digest proof l.foldedRoot, g, a, b, msg⟩)

def verifyWith (d : Description) (start : Bytes → Hash → Option Digest)
    (table : TableWeight) (magic : Bytes) (pub : List Bytes)
    (proof : Bytes) (hash : Hash) : Option Receipt := do
  let l ← layout d
  parseAndScan d magic l proof
  let (qs,r) ← checkedRows d start table l pub proof hash
  mergedMerkle d l proof qs (r.first,r.second) r.folded hash
  return r

def verifyReport (d : Description) (airId : Digest) (magic : Bytes) (pub : List Bytes) :=
  verifyWith d (seed d airId pub) atTableG magic pub

def verifyInner (d : Description) (airId : Digest) (magic : Bytes) (pub : List Bytes)
    (proof : Bytes) (hash : Hash) : Option Unit :=
  (verifyReport d airId magic pub proof hash).map fun _ => ()

def modeReport (d : Description) (fmt : SeedFormat) (suffix : Option Declared.Layout)
    (magic : Bytes) (pub : List Bytes) (proof : Bytes) (hash : Hash) :=
  verifyWith d (startFor d fmt pub) (tableFor d suffix) magic pub proof hash

def modeInner (d : Description) (fmt : SeedFormat) (suffix : Option Declared.Layout)
    (magic : Bytes) (pub : List Bytes) (proof : Bytes) (hash : Hash) : Option Unit :=
  (modeReport d fmt suffix magic pub proof hash).map fun _ => ()

end StarkGen.FiatShamir.Discharge.Executable
