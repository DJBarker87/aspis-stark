import StarkGen.Bytecode.Declared
import StarkGen.Bytecode.PrefixOrder

/-! Decoded Shape suffix, FLAG_DECLARED (32). The base description retains
LANES and RUNS and uses version 1 when both are absent. The constructors
represent complete records after parsing the little-endian integers. -/
noncomputable section
namespace StarkGen.Bytecode.Declared
open V2.Sound
open V2.Sound.Record (excluded)
open scoped Classical V2.Sound.Concrete
open StarkGen.Domain

structure Run where
  start : ℕ
  stride : ℕ
  count : ℕ

inductive Positions
  | pairs (runs : List Run)
  | table (indices : List ℕ)

structure Layout where
  words : List ℕ
  groups : List ℕ
  positions : Positions

def increasing (limit : ℕ) : ℕ → List ℕ → Bool
  | _, [] => true
  | next, x :: xs => next ≤ x && x < limit && increasing limit (x+1) xs

def runsOk (blocks : ℕ) : ℕ → List Run → Bool
  | _, [] => true
  | next, r :: rs =>
    let stop := r.start + (r.count-1) * r.stride + 2
    r.start < 65536 && r.stride < 65536 && r.count < 256 &&
    next ≤ r.start && 2 ≤ r.stride && 0 < r.count && stop ≤ blocks &&
    runsOk blocks stop rs

/-- Air::check_declaration, including the size of each integer on the wire. -/
def check (d : Description) (a : Layout) : Bool :=
  let n := d.shape.n
  let width := d.protocol.sumcheckDegree + 1
  let blocks := 2^(n-4)
  let g := a.words.length
  n ≤ 16 && d.protocol.zk && d.shape.nC1 == 1 && d.protocol.maskCol + 1 == d.shape.nCols &&
  1 ≤ g && g ≤ 16 && increasing 65536 0 a.words &&
  a.groups.length == blocks && a.groups.all (· < g) &&
  (List.range g).all (a.groups.contains ·) &&
  match a.positions with
  | .pairs rs => width ≤ 32 && width % 2 == 0 && runsOk blocks 0 rs &&
      (rs.map Run.count).sum == n
  | .table js => js.length == n * width && increasing (blocks*16) 0 js

/-- Additional LDCOL and LDCOLS limits in validate_impl. -/
def avoids (mask : ℕ) : Instr → Bool
  | .ldcol _ c _ => decide (c + 1 ≤ mask)
  | .ldcols _ c m _ => decide (c + m ≤ mask)
  | _ => true

structure Accepted (d : Description) (a : Layout) : Prop where
  reg : Registered d
  scope : Scope d
  exclusive : d.masked = false
  suffix : check d a = true
  loads : d.code.all (avoids d.protocol.maskCol) = true

def blocksOf (rs : List Run) : List ℕ :=
  rs.flatMap fun r => (List.range r.count).map fun t => r.start + r.stride*t

def index (p : Positions) (width i l : ℕ) : ℕ :=
  match p with
  | .pairs rs =>
    let w := width/2
    16 * ((blocksOf rs).getD i 0 + l/w) + l%w
  | .table js => js.getD (i*width+l) 0

def boundaryBit (a : Layout) (j : ℕ) :=
  (a.words.getD (a.groups.getD (j/16) 0) 0).testBit (j%16)

variable {d : Description}
local notation "cfg" => cfgOf d

def perm (reg : Registered d) : Fin (2^(cfg).n) ≃ IOP.Row cfg :=
  Equiv.ofBijective _ (StarkGen.Zk.Prefix.coefficient_permutation reg)

def placement (reg : Registered d) (a : Layout) : Placement cfg where
  position i l := rowOf (logicalIndex d (index a.positions ((cfg).dR+1) i.val l.val))
  boundary r := boundaryBit a ((perm reg).symm r).val

theorem boundary_at (reg : Registered d) (a : Layout) (j : Fin (2^(cfg).n)) :
    (placement reg a).boundary (perm reg j) = boundaryBit a j.val := by
  simp only [placement, Equiv.symm_apply_apply]

section
variable {a : Layout} (h : Accepted d a)
local notation "I" => Last (depthOf d h.reg)
local notation "D₀" => geometry cfg (depthOf d h.reg)
local instance samples (x : Description) (hx : Registered x) :
    Nonempty (Sample (configOf x).withM31 (Last (depthOf x hx))) := sample_exists x hx

theorem accepted_bound (pub : ℕ → F) (bit : ℕ → Bool) (ξ : F)
    (scan : IOP.Scan I) (P : IOP.Prover cfg D₀ excluded) :
    prob (event fun r : IOP.Coins cfg D₀ excluded =>
      IOP.Unexplained cfg D₀ (airOf d pub bit ξ D₀ (declaredZk (placement h.reg a))) excluded
        (IOP.run cfg D₀ excluded P r) r scan (Equiv.refl _)
        (relOf d pub bit ξ D₀ (declaredZk (placement h.reg a)))) ≤ 1 / 2^128 :=
  registered_declared d h.reg h.scope (placement h.reg a) pub bit ξ scan P
end

#print axioms boundary_at
#print axioms accepted_bound
end StarkGen.Bytecode.Declared
