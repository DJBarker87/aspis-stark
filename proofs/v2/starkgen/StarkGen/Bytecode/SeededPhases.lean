import StarkGen.Bytecode.SeededVariable

/-! The public half of each pair. The first OOD, affine and query draws
share a pair with their absorption. -/
noncomputable section
namespace StarkGen.Zk.Prefix.Seeded
open Bytecode V2.ZK V2.ZK.Hybrid
open V2.Sound (M F)
open V2.Sound.RO (Digest radix)
open scoped Classical V2.Sound.Concrete
set_option synthInstance.maxSize 1024

namespace SourceModel
open V2.Sound.RO (reduce)

namespace Variable
open Layouts
variable {d : Description}
local notation "cfg" => cfgOf d

def leaves (d : Description) := 2^depth d 0
def rowEnd (d : Description) := 2*(d.protocol.nCh+d.shape.n-4)
def advanceAt (d : Description) := rowEnd d + d.protocol.oodPoints*d.protocol.oodMaxAttempts
def affineAt (d : Description) := advanceAt d + 2
def kappaAt (d : Description) := affineAt d + 2*((cfgOf d).cols-1) + 1
def mid (d : Description) := kappaAt d + 5
def rhoAt (d : Description) := 4+d.protocol.queryBlocks
def last (d : Description) := rhoAt d + 4 + 2*((cfgOf d).n-4)
def n (d : Description) := size (mid d) (last d) (leaves d)
def m (d : Description) := width (mid d) (last d) (cells d) (leaves d)
abbrev R (d : Description) := Words (mid d+last d)
abbrev X (d : Description) := Stream (R d)
def layout (d : Description) : Words (m d) ≃ Blocks d (R d) × Words (n d) :=
  split (mid d) (last d) d (leaves d)

def blocks (x : X d) : BlocksAt :=
  let p := extendAt x.2.2.2.2
  let z := fun i => p (mid d+i)
  { row := fun i => p (2*(i-4))
    ood := fun i j => p (rowEnd d + i*d.protocol.oodMaxAttempts + j)
    affine := fun i => (p (affineAt d + 2*(i-1)),p (affineAt d + 2*(i-1)+1))
    kappa := p (kappaAt d)
    fold0 := (p (kappaAt d+2),p (kappaAt d+3))
    fold1 := (z 0,z 1)
    query := fun j => z (3+j)
    rho := z (rhoAt d)
    lambda := z (rhoAt d+2)
    cert := fun i => z (rhoAt d+4+2*i) }

def challenges (x : X d) : Coins cfg F :=
  let p := blocks x
  ⟨pre decodeF x,scalar (p.row 4),fun i => scalar (p.row (5+i.val)),scalar (p.row (d.shape.n+5))⟩

def indices (x : X d) : Fin (cfg).q → ℕ :=
  fun i => (scanQueries d (blocks x)).accepted.getD i.val 0

def sampleAt (x : X d) (qs : List ℕ) :=
  let p := blocks x
  drawAt d p ((ood d p).getD []) qs

def sample (x : X d) := sampleAt x (scanQueries d (blocks x)).accepted

def ready (x : X d) := (ood d (blocks x)).isSome ∧
  (scanQueries d (blocks x)).accepted.length = d.protocol.queries

def read (reg : Registered d) (x : X d) : Option (Frame d) :=
  if ready x then some ⟨sample x,challenges x,publicData reg (sample x) (blocks x) (indices x),
    indices x⟩ else none

def room (x : X d) := ∀ b, (slot (indices x) b).length ≤ cap d b
def geometry (x : X d) := ∀ i j, hints d (indices x i) j ≠ 0

def continueAt (reg : Registered d) (x : X d) :=
  ready x ∧ rankGuard reg (sample x) (freeRow d) ∧ room x ∧ geometry x

theorem sizes (reg : Registered d) : 4 ≤ (cfg).n ∧ 2^(cfg).n ≤ 2^32 ∧ (cfg).cols ≤ 256 ∧
    leaves d ≤ 2^32 ∧ 0 < (cfg).q := by
  have v := reg.1
  simp only [validOk,Bool.and_eq_true] at v
  have a : shapeOk d.shape = true := by tauto
  have b : protocolOk d.shape d.protocol = true := by tauto
  simp only [shapeOk,protocolOk,Bool.and_eq_true,decide_eq_true_eq] at a b
  change 4 ≤ d.shape.n ∧ 2^d.shape.n ≤ 2^32 ∧ d.shape.nCols ≤ 256 ∧
    2^(d.shape.n + d.protocol.logBlowup - 2) ≤ 2^32 ∧ 0 < d.protocol.queries
  refine ⟨by omega,Nat.pow_le_pow_right (by decide) (by omega),by omega,
    Nat.pow_le_pow_right (by decide) (by omega),by omega⟩

def index (reg : Registered d) (hm : d.masked = true) := ordered reg hm (sizes reg).1 (sizes reg).2.1

def writesAt (reg : Registered d) (hm : d.masked = true) : Schedule (m d) :=
  writes reg hm (sizes reg).2.2.1 (sizes reg).1 (sizes reg).2.1 (sizes reg).2.2.2.1
    (6*leaves d+13+2*mid d+2*last d)

#print axioms sizes
#print axioms read
#print axioms writesAt
end Variable
end SourceModel
end StarkGen.Zk.Prefix.Seeded
