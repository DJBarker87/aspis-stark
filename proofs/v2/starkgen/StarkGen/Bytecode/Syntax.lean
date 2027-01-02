import Mathlib.Data.List.Basic

/-!
# Abstract syntax of a decoded AIR description

The structured form of a description of `crates/solmath-stark-air/AIR-FORMAT.md`
(versions 1 and 2). Section numbers refer to that file. The byte framing of
sections 3.1 and 8 (magic, lengths, canonical encoding) and the fields read
only by the verifier core (proof magic) have no
counterpart here: a `Description` is what `builder::decode` returns, with
integers as natural numbers. Field ranges are checked by `Checks.lean`, not
by the types.
-/

namespace StarkGen.Bytecode

/-- Opening kinds (section 2, table; section 3.2 `openings`). -/
inductive Opening
  | identity
  | successor
  | xor (mask : ℕ)
  deriving DecidableEq, Repr

/-- Section 3.2. `openings` lists the `n_open` openings in order. -/
structure Shape where
  n : ℕ
  nBase : ℕ
  nC2 : ℕ
  nC1 : ℕ
  openings : List Opening
  tau : List ℕ
  deriving Repr

def Shape.nCols (s : Shape) : ℕ := s.nBase + s.nC2 + s.nC1
def Shape.nOpen (s : Shape) : ℕ := s.openings.length

/-- Section 3.3, the fields that `validate`, `register` or the interpreter
read. `zk` is the byte `zk = 1`. -/
structure Protocol where
  logBlowup : ℕ
  queries : ℕ
  queryBlocks : ℕ
  queryDraws : ℕ
  oodPoints : ℕ
  oodMaxAttempts : ℕ
  sumcheckDegree : ℕ
  preC2 : ℕ
  postC2 : ℕ
  zk : Bool
  maskCol : ℕ
  zc : ℕ
  thetaIndex : ℕ
  foldLogArity : List ℕ
  lanes : ℕ
  helpers : ℕ
  links : ℕ
  linkDegree : ℕ
  deriving Repr

def Protocol.nCh (p : Protocol) : ℕ := p.preC2 + p.postC2 + (if p.zk then 1 else 0)

/-- Public-input types (section 3.4). -/
inductive PubType
  | base
  | bit
  | ext
  deriving DecidableEq, Repr

/-- The width-24 Poseidon2 parameters (section 3.6). -/
structure Poseidon2 where
  rcInitial : Fin 4 → Fin 24 → ℕ
  rcFinal : Fin 4 → Fin 24 → ℕ
  rcInternal : Fin 22 → ℕ
  shifts : Fin 23 → ℕ

/-- A row-set group (section 3.7): rows `hi * 2^nl + lo`. -/
structure Group where
  lo : List ℕ
  hi : List ℕ
  deriving Repr, Inhabited

structure RowSet where
  nl : ℕ
  groups : List Group
  deriving Repr, Inhabited

/-- Windows (section 3.8): direct `(start, len)` or the concatenation of two
earlier windows. -/
inductive Window
  | direct (start len : ℕ)
  | concat (a b : ℕ)
  deriving DecidableEq, Repr

/-- A table entry (section 3.8). `cond`: 0 always, 1 when the public bit
`condPub` is 1, 2 when it is 0. -/
structure Entry where
  side : ℕ
  block : ℕ
  lo : ℕ
  tagDelta : ℕ
  window : ℕ
  cond : ℕ
  condPub : ℕ
  deriving DecidableEq, Repr, Inhabited

structure Table where
  nP : ℕ
  nC : ℕ
  nl : ℕ
  nLanes : ℕ
  tagBase : ℕ
  windows : List Window
  entries : List Entry
  deriving Repr, Inhabited

/-- Scalar reference (section 4): the constant `k < P` or the base or bit
public input `p`. -/
inductive SRef
  | const (k : ℕ)
  | pub (p : ℕ)
  deriving DecidableEq, Repr

/-- Scalar block reference (section 4): constant-pool entries from `i`, or
public inputs from `p`. -/
inductive BRef
  | pool (i : ℕ)
  | pub (p : ℕ)
  deriving DecidableEq, Repr

/-- `DOTS` term gate (section 4.6): open, open when bit `p` is 1, open when
bit `p` is 0. -/
inductive Gate
  | always
  | ifOne (p : ℕ)
  | ifZero (p : ℕ)
  deriving DecidableEq, Repr

structure DotTerm where
  src : ℕ
  br : BRef
  gate : Gate
  deriving DecidableEq, Repr

/-- One `LOGUP` repetition: the registers of `λ_j`, `χ_j`, `h_j`. -/
structure Rep where
  lam : ℕ
  chi : ℕ
  h : ℕ
  deriving DecidableEq, Repr, Inhabited

/-- The instruction set (sections 4.1 to 4.8). Register operands are register
numbers; `d` is the destination or the first register of the output block. -/
inductive Instr
  -- 4.1 arithmetic
  | add (d a b : ℕ)
  | sub (d a b : ℕ)
  | mul (d a b : ℕ)
  | sqr (d a : ℕ)
  | mulc (d a k : ℕ)
  | addc (d a k : ℕ)
  | fma (d a b c : ℕ)
  | sqsub (d a : ℕ)
  | pack4 (d a b c e : ℕ)
  | pma (d acc s a b c e : ℕ)
  | sum (d : ℕ) (rs : List ℕ)
  | linc (d : ℕ) (ts : List (ℕ × SRef))
  | lanes (d : ℕ) (ts : List (ℕ × SRef × Gate))
  -- 4.2 loads
  | ldcol (d col o : ℕ)
  | ldcols (d col m o : ℕ)
  | ldpub (d p : ℕ)
  | ldch (d i : ℕ)
  | ldchs (d i m : ℕ)
  | ldk (d k : ℕ)
  -- 4.3 public-input operations
  | mulp (d a p : ℕ)
  | sel (d p a b : ℕ)
  -- 4.4 output
  | emit (a : ℕ)
  | emitsum (a : ℕ)
  -- 4.5 selectors
  | selprod (d first len : ℕ)
  | rowsel (d r : ℕ)
  | selsum (d set hi lo : ℕ)
  -- 4.6 to 4.8 macro-instructions
  | dots (d k : ℕ) (flag : Bool) (ts : List DotTerm)
  | pos2 (d z s x u blk loc rate : ℕ)
  | logup (d tbl z hi lo act : ℕ) (reps : List Rep)
  deriving Repr

structure RunKey where
  side : ℕ
  lo : ℕ
  window : ℕ
  cond : ℕ
  condPub : ℕ
  deriving DecidableEq, Repr

structure CopyRun where
  key : RunKey
  items : List (ℕ × ℕ)
  deriving DecidableEq, Repr

structure Domains where
  seed : List ℕ
  opening : List ℕ
  variant : ℕ
  deriving Repr

def Domains.ascii (seed opening : String) (variant : ℕ) : Domains :=
  ⟨seed.toUTF8.data.toList.map UInt8.toNat, opening.toUTF8.data.toList.map UInt8.toNat, variant⟩

/-- A decoded description (section 3). -/
structure Description where
  shape : Shape
  protocol : Protocol
  pubs : List PubType
  consts : List ℕ
  poseidon : Option Poseidon2
  rowSets : List RowSet
  tables : List Table
  nRegs : ℕ
  code : List Instr
  version : ℕ := 1
  masked : Bool := false
  /-- Shape suffix in sparse.rs::intervals. The two flags are independent
  of the compressed table flag runs. -/
  interval : Bool := false
  activeRuns : Bool := false
  active : List (ℕ × ℕ) := []
  lanesOk : Bool := false
  runs : Bool := false
  schedule : List (List CopyRun) := []
  domains : Domains
  slotNodes : ℕ × ℕ × ℕ

def Description.seedLen (d : Description) := d.domains.seed.length

end StarkGen.Bytecode
