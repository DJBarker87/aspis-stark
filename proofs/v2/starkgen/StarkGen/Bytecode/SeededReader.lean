import StarkGen.Bytecode.SeededRecords
import StarkGen.Bytecode.SeededControl

/-! Public draws of the opening transcript. The source consumes both
digests of a query block before testing the draw limit. -/
noncomputable section
namespace StarkGen.Zk.Prefix.Seeded
open Bytecode V2.ZK V2.ZK.Hybrid
open V2.Sound (M F)
open V2.Sound.RO (Digest radix)
open scoped Classical V2.Sound.Concrete
set_option synthInstance.maxSize 1024

namespace SourceModel
open V2.Sound.RO (reduce)

variable {d : Description}

structure BlocksAt where
  row : ℕ → Digest
  ood : ℕ → ℕ → Digest
  affine : ℕ → Digest × Digest
  kappa : Digest
  fold0 : Digest × Digest
  fold1 : Digest × Digest
  query : ℕ → Digest
  rho : Digest
  lambda : Digest
  cert : ℕ → Digest

/-- Public half of each physical pair, after the four pre-C2 draws. -/
def ten (x : Stream Rest) : BlocksAt :=
  let p := fun j => if h : j < 508 then x.2.2.2.2 ⟨j,h⟩ else 0
  { row := fun i => p (2*(i-4))
    ood := fun i j => p (46 + 16*i + j)
    affine := fun i => (p (112+2*(i-1)),p (113+2*(i-1)))
    kappa := p 370
    fold0 := (p 372,p 373)
    fold1 := (p 375,p 376)
    query := fun j => p (378+j)
    rho := p 387
    lambda := p 389
    cert := fun i => p (391+2*i) }

def scalar (w : Digest) := reduce decodeF w
def quad (w : Digest × Digest) : Quad F := (scalar w.1,scalar w.2)

def point (w : Digest) : Option (F × F) :=
  let t := scalar w
  let den := t*t+1
  if (∀ j : Fin 5, j ≠ 0 → coordinates t j = 0) ∨ den = 0 then none
  else some ((1-t*t)/den,(2*t)/den)

def firstPoint (p : BlocksAt) (i : ℕ) (tries : ℕ) :=
  (List.range tries).findSome? fun j => (point (p.ood i j)).map (j,·)

def draws (d : Description) (p : BlocksAt) :=
  collect ((List.range d.protocol.oodPoints).map
    (fun i => firstPoint p i d.protocol.oodMaxAttempts))

def ood (d : Description) (p : BlocksAt) :=
  (draws d p).bind fun v => if (v.map Prod.snd).Nodup then some v else none

def counters (d : Description) (p : BlocksAt) : Bytes :=
  ((ood d p).getD []).map Prod.fst

theorem counter_count (p : BlocksAt) {v} (ok : ood d p = some v) :
    (counters d p).length = d.protocol.oodPoints := by
  have count {A : Type} (xs : List (Option A)) (ys : List A)
      (h : collect xs = some ys) : ys.length = xs.length := by
    induction xs generalizing ys with
    | nil => simp [collect] at h; simp [← h]
    | cons a xs ih =>
      cases a with
      | none => contradiction
      | some z =>
        rw [collect] at h
        obtain ⟨t,ht,rfl⟩ := Option.map_eq_some_iff.mp h
        simp [ih _ ht]
  simp only [counters,ok,Option.getD_some,List.length_map]
  obtain ⟨ys,h,he⟩ := Option.bind_eq_some_iff.mp ok
  split at he
  · cases he
    simpa using count _ _ h
  · contradiction

structure QueryState where
  accepted : List ℕ
  draws : ℕ

def candidate (d : Description) (w : Digest) (i : ℕ) :=
  (w.val / 2^(32*i) % 2^32) % 2^(depth d 0)

def done (p : Protocol) (s : QueryState) :=
  s.accepted.length == p.queries || s.draws == p.queryDraws

def takeOne (d : Description) (s : QueryState) (u : ℕ) :=
  if done d.protocol s then s else
    QueryState.mk (if u ∈ s.accepted then s.accepted else s.accepted ++ [u]) (s.draws+1)

def scanQueries (d : Description) (p : BlocksAt) :=
  let candidates := (List.range d.protocol.queryBlocks).flatMap fun j =>
    (List.range 8).map fun i => candidate d (p.query j) i
  candidates.foldl (takeOne d) ⟨[],0⟩

def queryCount (d : Description) (s : QueryState) :=
  min d.protocol.queryBlocks (s.draws / 8 + 1)

theorem extra (s : QueryState) {j : ℕ} (hit : s.draws = 8*j)
    (space : j < d.protocol.queryBlocks) : queryCount d s = j+1 := by
  unfold queryCount
  omega

theorem no_duplicates (p : BlocksAt) : (scanQueries d p).accepted.Nodup := by
  have go (us : List ℕ) (s : QueryState) (h : s.accepted.Nodup) :
      (us.foldl (takeOne d) s).accepted.Nodup := by
    induction us generalizing s with
    | nil => exact h
    | cons a us ih =>
      rw [List.foldl_cons]
      apply ih
      unfold takeOne
      split
      · exact h
      · dsimp only
        split
        · exact h
        next ne =>
          simp [List.nodup_append,h]
          rintro _ hm rfl
          contradiction
  exact go _ _ (by simp)

def cmul (x y : M × M) : M × M :=
  (x.1*y.1-x.2*y.2,x.1*y.2+x.2*y.1)

def fibre (d : Description) (u : ℕ) : M × M :=
  let l := d.shape.n + d.protocol.logBlowup
  let rev := ∑ i ∈ Finset.range (l-2), (u / 2^i % 2) * 2^(l-3-i)
  let exp := 2^(30-l) + 2^(32-l) * rev
  (cmul (2,1268011823))^[exp % 2^31] (1,0)

def double (x : M) := 2*x*x-1
def node (d : Description) (u : ℕ) := double (fibre d u).1
def line (d : Description) (u : ℕ) := double (node d (u/4*4))

def hints (d : Description) (u : ℕ) : Fin 5 → M :=
  let z := fibre d u
  ![z.1⁻¹,z.2⁻¹,(node d (u/4*4))⁻¹,(node d (u/4*4+3))⁻¹,(line d u)⁻¹]

def weight (p : BlocksAt) (i : ℕ) : Quad F := if i = 0 then (1,0) else quad (p.affine i)

def inBasis (u v w : Quad F) : Quad F :=
  let det := u.1*v.2-u.2*v.1
  ((v.2*w.1-v.1*w.2)/det,(u.1*w.2-u.2*w.1)/det)

theorem back (u v w : Quad F) (ok : u.1*v.2 ≠ u.2*v.1) :
    (inBasis u v w).1 • u + (inBasis u v w).2 • v = w := by
  apply Prod.ext <;> simp only [inBasis,Prod.fst_add,Prod.snd_add,Prod.smul_fst,
    Prod.smul_snd,smul_eq_mul] <;> rw [div_mul_eq_mul_div,div_mul_eq_mul_div,← add_div]
    <;> apply (div_eq_iff (sub_ne_zero.mpr ok)).2 <;> ring

def drawAt (d : Description) (p : BlocksAt) (pts : List (ℕ × F × F)) (qs : List ℕ) :
    Draw (cfgOf d) M F :=
  let u := weight p ((cfgOf d).cols-3)
  let v := weight p ((cfgOf d).cols-2)
  let component := fun i => inBasis u v (weight p i)
  let w := fun (part : Quad F → F) =>
    ((fun i : Bases (cfgOf d) => part (component i.val)),
      (fun i : Helpers (cfgOf d) => part (component (((cfgOf d)).base+i.val))),
      part (component (((cfgOf d)).cols-1)))
  { alpha := fun i => scalar (p.row (d.protocol.nCh+i.val))
    eta := scalar (p.row (d.protocol.nCh-1))
    ood := fun i => (pts.getD i.val (0,0,0)).2
    node := fun i => node d (qs.getD i.val 0)
    uv := (weight p (((cfgOf d)).cols-3),weight p (((cfgOf d)).cols-2))
    weights := (w Prod.fst,w Prod.snd) }

def coins (d : Description) (x : Stream Rest) (p : BlocksAt) : Coins (cfgOf d) F :=
  ⟨pre decodeF x,scalar (p.row 4),fun i => scalar (p.row (5+i.val)),scalar (p.row (d.shape.n+5))⟩

theorem rows_at (reg : Registered d) :
    d.protocol.preC2 = 4 ∧ d.protocol.nCh = d.shape.n+7 := by
  have h := reg.2.1
  simp only [scopeOk,Bool.and_eq_true,beq_iff_eq] at h
  have z : d.protocol.zk = true := by tauto
  have a : d.protocol.preC2 = 4 := by tauto
  have b : d.protocol.postC2+1 = d.shape.n+3 := by tauto
  exact ⟨a,by unfold Protocol.nCh; rw [a,ite_eq_left z]; omega⟩

#print axioms counter_count
#print axioms no_duplicates
#print axioms extra
#print axioms rows_at
#print axioms back
#print axioms drawAt
end SourceModel
end StarkGen.Zk.Prefix.Seeded
