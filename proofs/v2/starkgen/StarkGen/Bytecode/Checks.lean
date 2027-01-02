import StarkGen.Bytecode.Eval
import StarkGen.Config

/-!
# Registration of a description: `Registered` and `Scope`

`Registered d` is the conjunction of the checks that `register`
(`crates/solmath-stark-air/src/register.rs`) performs on a decoded description:
the validity rules of `AIR-FORMAT.md` section 5 that concern decoded fields
(rules 2, 4 to 11, 13; `validate` in `src/validate.rs`), the static rules S1
to S7 (`scope`) and rule 14 (`config_ok128`), here `(configOf d).withM31.ok128`.
Each Boolean check names the Rust function it follows. Three rules of
`validate` have no counterpart because a `Description` is already decoded:
rule 1 (framing, lengths, canonical encoding), rule 3 (known opcodes, operand
bytes inside the section) and the fields that only the verifier core reads
(proof magic, variant and domain contents). Rule 12 (the
static CU ceiling) constrains resources, not the meaning of the program, and
is not part of `Registered`; a theorem that assumes `Registered` therefore
also covers every description that rule 12 rejects.

`Scope d` is the conjunction of the rules S8 to S11 of section 5.1 at
`c89de4cf028`. The Rust code checks S11 in `validate`, and S8 to S10 in
`scope_lanes` after `scope`. We retain the separate predicates for theorems
that use only some of these checks.

These definitions are a model written to follow the Rust functions; a proof
that the Rust code computes them is a separate job.
-/

namespace StarkGen.Bytecode

open StarkGen

/-- `P = 2^31 - 1`. -/
def P : ℕ := 2 ^ 31 - 1

/-! ## Small helpers -/

def strictInc : List ℕ → Bool
  | a :: b :: t => a < b && strictInc (b :: t)
  | _ => true

/-- Lexicographic order of two lists, a proper prefix first (`check_rowset`). -/
def lexLt : List ℕ → List ℕ → Bool
  | [], [] => false
  | [], _ :: _ => true
  | _ :: _, [] => false
  | a :: s, b :: t => if a = b then lexLt s t else a < b

def blockList (x m : ℕ) : List ℕ := (List.range m).map (x + ·)

def disjointL (a b : List ℕ) : Bool := a.all fun x => !(b.contains x)

/-! ## Shape, protocol, public inputs, constants, Poseidon2 (rule 2; `validate`) -/

def Description.nCh (d : Description) : ℕ := d.protocol.nCh
def Description.nPub (d : Description) : ℕ := d.pubs.length
def Description.pubType (d : Description) (p : ℕ) : Option PubType := d.pubs[p]?
def Description.isBitPub (d : Description) (p : ℕ) : Bool := d.pubType p == some .bit
def Description.isSmallPub (d : Description) (p : ℕ) : Bool :=
  d.pubType p == some .base || d.pubType p == some .bit

def openingOk (n : ℕ) : Opening → Bool
  | .identity => true
  | .successor => true
  | .xor m => 1 ≤ m && m < 2 ^ n

/-- Section 3.2 (`validate`, shape checks). -/
def shapeOk (s : Shape) : Bool :=
  s.n % 2 == 0 && 8 ≤ s.n && s.n ≤ 20 && 1 ≤ s.nBase && 1 ≤ s.nC2 && s.nCols ≤ 255 &&
  1 ≤ s.nOpen && s.nOpen ≤ 4 && s.openings.all (openingOk s.n) &&
  s.openings.head? == some .identity && s.openings.Nodup &&
  s.tau.length == s.n / 2 && s.tau.Nodup && s.tau.all (· < s.n / 2)

/-- Section 3.3 (`validate`, protocol checks). -/
def protocolOk (s : Shape) (p : Protocol) : Bool :=
  1 ≤ p.logBlowup && s.n + p.logBlowup ≤ 28 && 1 ≤ p.queries && p.queries ≤ 64 &&
  1 ≤ p.queryBlocks && p.queries ≤ p.queryDraws && p.queryDraws ≤ 8 * p.queryBlocks &&
  1 ≤ p.oodPoints && p.oodPoints ≤ 4 && 1 ≤ p.oodMaxAttempts && 2 ≤ p.sumcheckDegree &&
  1 ≤ p.postC2 && p.nCh + s.n + 1 ≤ 64 &&
  (if p.zk then p.maskCol < s.nCols else p.maskCol == 0) &&
  p.zc + s.n ≤ p.nCh && p.thetaIndex < p.nCh && p.foldLogArity == [2, 2]

/-- Section 3.4: at most 4096 inputs, extension inputs last. -/
def pubsOk (ts : List PubType) : Bool :=
  ts.length ≤ 4096 &&
  (List.range ts.length).all fun i => (List.range ts.length).all fun j =>
    !(i < j && ts[i]? == some .ext && ts[j]? != some .ext)

def constsOk (cs : List ℕ) : Bool := cs.length ≤ 4096 && cs.all (· < P)

def poseidonOk : Option Poseidon2 → Bool
  | none => true
  | some q => (List.finRange 4).all (fun r => (List.finRange 24).all fun i =>
        q.rcInitial r i < P && q.rcFinal r i < P) &&
      (List.finRange 22).all (fun i => q.rcInternal i < P) &&
      (List.finRange 23).all (fun i => q.shifts i ≤ 32)

/-! ## Row sets and tables (rule 2; `check_rowset`, `check_table`) -/

def splitOk (n nl : ℕ) : Bool := nl ≤ n && nl ≤ 10 && n - nl ≤ 10

def Group.rows (nl : ℕ) (g : Group) : List ℕ := g.hi.flatMap fun h => g.lo.map fun l => h * 2 ^ nl + l

def RowSet.rows (r : RowSet) : List ℕ := r.groups.flatMap (Group.rows r.nl)

/-- `check_rowset`. -/
def rowSetOk (n : ℕ) (r : RowSet) : Bool :=
  splitOk n r.nl && 1 ≤ r.groups.length && r.groups.length ≤ 64 &&
  r.groups.all (fun g => 1 ≤ g.lo.length && strictInc g.lo && g.lo.all (· < 2 ^ r.nl) &&
    1 ≤ g.hi.length && strictInc g.hi && g.hi.all (· < 2 ^ (n - r.nl))) &&
  (List.range (r.groups.length - 1)).all (fun g =>
    lexLt (r.groups.getD g default).lo (r.groups.getD (g + 1) default).lo) &&
  r.rows.Nodup

/-- `check_table`, windows: direct `b ≥ 1`, `a + b ≤ n_lanes`; concatenation of
earlier windows with `start_b = start_a + len_a`; every length at most 64. -/
def windowsOk (tb : Table) : Bool :=
  (List.range tb.windows.length).all fun w =>
    (match tb.windows[w]? with
      | some (.direct a b) => 1 ≤ b && a + b ≤ tb.nLanes
      | some (.concat a b) => a < w && b < w && (tb.span b).1 == (tb.span a).1 + (tb.span a).2
      | none => false) &&
    (tb.span w).2 ≤ 64

def entryKey (e : Entry) : ℕ × ℕ × ℕ := (e.side, e.lo, e.block)

def keyLt (a b : ℕ × ℕ × ℕ) : Bool :=
  a.1 < b.1 || (a.1 == b.1 && (a.2.1 < b.2.1 || (a.2.1 == b.2.1 && a.2.2 < b.2.2)))

/-- `check_table`, entries. -/
def entryOk (d : Description) (tb : Table) (e : Entry) : Bool :=
  e.side < tb.nP + tb.nC && e.block < 2 ^ (d.shape.n - tb.nl) && e.lo < 2 ^ tb.nl &&
  e.tagDelta < 2 ^ 24 && tb.tagBase + e.tagDelta < P && e.window < tb.windows.length &&
  (if e.cond = 0 then e.condPub == 0 else e.cond ≤ 2 && d.isBitPub e.condPub)

def tableOk (d : Description) (tb : Table) : Bool :=
  1 ≤ tb.nP && tb.nP ≤ 4 && 1 ≤ tb.nC && tb.nC ≤ 4 && splitOk d.shape.n tb.nl &&
  1 ≤ tb.nLanes && tb.nLanes ≤ 64 && tb.tagBase < P &&
  1 ≤ tb.windows.length && tb.windows.length ≤ 64 && windowsOk tb &&
  1 ≤ tb.entries.length && tb.entries.length ≤ 4096 && tb.entries.all (entryOk d tb) &&
  (List.range (tb.entries.length - 1)).all (fun i =>
    keyLt (entryKey (tb.entries.getD i default)) (entryKey (tb.entries.getD (i + 1) default))) &&
  tb.entries.all fun e => (tb.entries.filter fun f => f.side = e.side ∧ f.lo = e.lo).length ≤ 256

/-! ## Program: registers and operands (rules 4 to 8, 10; `validate`, `Checker`) -/

def Description.openingAt (d : Description) (o : ℕ) : Opening := d.shape.openings.getD o .identity
def Description.setNl (d : Description) (s : ℕ) : ℕ := (d.rowSets.getD s default).nl
def Description.table (d : Description) (t : ℕ) : Table := d.tables.getD t default

/-- Registers an instruction reads (blocks expanded). -/
def reads (d : Description) : Instr → List ℕ
  | .add _ a b | .sub _ a b | .mul _ a b => [a, b]
  | .sqr _ a | .sqsub _ a | .mulc _ a _ | .addc _ a _ | .mulp _ a _ => [a]
  | .fma _ a b c => [a, b, c]
  | .pack4 _ a b c e => [a, b, c, e]
  | .pma _ acc s a b c e => [acc, s, a, b, c, e]
  | .sum _ rs => rs
  | .linc _ ts => ts.map Prod.fst
  | .lanes _ ts => ts.map Prod.fst
  | .ldcol .. | .ldcols .. | .ldpub .. | .ldch .. | .ldchs .. | .ldk .. => []
  | .sel _ _ a b => [a, b]
  | .emit a | .emitsum a => [a]
  | .selprod .. | .rowsel .. => []
  | .selsum _ s hi lo =>
    blockList hi (2 ^ (d.shape.n - d.setNl s)) ++ blockList lo (2 ^ d.setNl s)
  | .dots _ _ _ ts => ts.map DotTerm.src
  | .pos2 _ z s x u blk loc _ =>
    blockList z 24 ++ blockList s 24 ++ blockList x 24 ++ blockList u 3 ++ [blk] ++ blockList loc 16
  | .logup _ t z hi lo act reps =>
    let tb := d.table t
    blockList z tb.nLanes ++ blockList hi (2 ^ (d.shape.n - tb.nl)) ++ blockList lo (2 ^ tb.nl) ++
      [act] ++ reps.flatMap fun r => [r.lam, r.chi, r.h]

/-- Registers an instruction writes. -/
def writes : Instr → List ℕ
  | .ldcols t _ m _ | .ldchs t _ m => blockList t m
  | .selprod t _ len => blockList t (2 ^ len)
  | .dots t k flag _ => blockList t (k + if flag then 1 else 0)
  | .pos2 t .. => blockList t 7
  | .logup t _ _ _ _ _ reps => blockList t reps.length
  | .emit _ | .emitsum _ => []
  | .add t .. | .sub t .. | .mul t .. | .sqr t .. | .mulc t .. | .addc t .. | .fma t ..
  | .sqsub t .. | .pack4 t .. | .pma t .. | .sum t .. | .linc t .. | .lanes t .. | .ldcol t .. | .ldpub t ..
  | .ldch t .. | .ldk t .. | .mulp t .. | .sel t .. | .rowsel t .. | .selsum t .. => [t]

/-- Rule 7 applies to these. -/
def multiOut : Instr → Bool
  | .ldcols .. | .ldchs .. | .selprod .. | .dots .. | .pos2 .. | .logup .. => true
  | _ => false

def srefOk (d : Description) : SRef → Bool
  | .const k => k < P
  | .pub p => d.isSmallPub p

/-- `check_bref`. -/
def brefOk (d : Description) (k : ℕ) : BRef → Bool
  | .pool i => i + k ≤ d.consts.length
  | .pub p => p + k ≤ d.nPub && (List.range k).all fun i => d.isSmallPub (p + i)

def gateOk (d : Description) : Gate → Bool
  | .always => true
  | .ifOne p | .ifZero p => d.isBitPub p

/-- Operand and index rules of one instruction (rules 2, 3 for operand
fields, rule 8, rule 9). -/
def smax (d : Description) : SRef → ℕ
  | .const k => k
  | .pub p => if d.isBitPub p then 1 else P - 1

def operandOk (d : Description) : Instr → Bool
  | .mulc _ _ k | .addc _ _ k | .ldk _ k => k < P
  | .sum _ rs => 1 ≤ rs.length
  | .lanes _ ts => 1 ≤ ts.length && ts.length ≤ 255 &&
      ts.all (fun q => srefOk d q.2.1 && gateOk d q.2.2) &&
      (ts.map (fun q => (P - 1) * smax d q.2.1)).sum ≤ 2^64 - 1
  | .linc _ ts => 1 ≤ ts.length && ts.all fun q => srefOk d q.2
  | .ldcol _ c o => c < d.shape.nCols && o < d.shape.nOpen
  | .ldcols _ c m o => 1 ≤ m && c + m ≤ d.shape.nCols && o < d.shape.nOpen
  | .ldpub _ p => p < d.nPub
  | .ldch _ i => i < d.nCh
  | .ldchs _ i m => 1 ≤ m && i + m ≤ d.nCh
  | .mulp _ _ p => d.isSmallPub p
  | .sel _ p _ _ => d.isBitPub p
  | .selprod _ first len => 1 ≤ len && len ≤ 10 && first + len ≤ d.shape.n
  | .rowsel _ r => r < 2 ^ d.shape.n
  | .selsum _ s _ _ => s < d.rowSets.length
  | .dots _ k _ ts => 1 ≤ ts.length && 1 ≤ k && k ≤ 16 &&
      ts.all fun q => brefOk d k q.br && gateOk d q.gate
  | .pos2 _ _ _ _ _ _ _ rate => d.poseidon.isSome && rate ≤ 24
  | .logup _ t _ _ _ _ reps => t < d.tables.length && 1 ≤ reps.length && reps.length ≤ 4
  | _ => true

/-! ## The static degree bound (rule 11; section 6, `validate`, `pos2_degree`) -/

/-- Degree vectors, one entry per coordinate `alpha_j`, saturating at 255 as
the `u8` arithmetic of `validate` (`dmax`, `dadd`, `dscale`). -/
abbrev Deg := ℕ → ℕ

def dmax (a b : Deg) : Deg := fun j => max (a j) (b j)
def dadd (a b : Deg) : Deg := fun j => min 255 (a j + b j)
def dscale (a : Deg) (k : ℕ) : Deg := fun j => min 255 (a j * k)
def dzero : Deg := fun _ => 0
def dmaxL (l : List Deg) : Deg := l.foldl dmax dzero

/-- `opening_degree`: degree `j + 1` in `alpha_j` for the successor opening,
1 otherwise, for `j < n`. -/
def openingDeg (n : ℕ) : Opening → Deg
  | .successor => fun j => if j < n then j + 1 else 0
  | _ => fun j => if j < n then 1 else 0

/-- `pos2_degree`. -/
def pos2Deg (zall z0 xr sall : Deg) (u : ℕ → Deg) (blk : Deg) (loc : ℕ → Deg) : ℕ → Deg :=
  let lmax := fun (idx : List ℕ) => dmaxL (idx.map loc)
  let a := dscale (dmax zall xr) 5
  let lead := dscale a 5
  let cf := lmax [1, 9, 10]
  let m := dscale (dmax zall cf) 5
  let full := dscale (dmax m cf) 5
  let cq := lmax [2, 3, 4, 5]
  let t0 := dscale (dmax z0 cq) 5
  let after1 := dmax t0 zall
  let r1 := dmax (u 0) after1
  let t1 := dscale (dmax (u 0) cq) 5
  let after2 := dmax t1 after1
  let r2 := dmax (u 1) after2
  let t2 := dscale (dmax (u 1) cq) 5
  let after3 := dmax t2 after2
  let r3 := dmax (u 2) after3
  let t3 := dscale (dmax (u 2) cq) 5
  let quad := dmax t3 after3
  let cd := lmax [6, 7, 8]
  let e0 := dscale (dmax z0 cd) 5
  let afterd := dmax e0 zall
  let dbl := dmax (dscale (dmax afterd cd) 5) afterd
  let km := dmax (dmax (dmax (dadd (loc 0) (dmax sall lead)) (dadd cf (dmax sall full)))
    (dadd cq (dmax sall quad))) (dadd cd (dmax sall dbl))
  fun g => if g < 6 then dadd blk km else dadd blk (dadd cq (dmax r1 (dmax r2 r3)))

/-- The `LOGUP` output degree of `validate`. -/
def logupDeg (tb : Table) (zd rho actd hmax chd : Deg) : Deg :=
  let lamPow := dscale chd 64
  let v := dadd rho (dmax (dadd lamPow zd) dzero)
  let delta := dmax v chd
  let dp := dscale delta tb.nP
  let dc := dscale delta tb.nC
  let npd := dadd rho (dscale delta (tb.nP - 1))
  let ncd := dadd rho (dscale delta (tb.nC - 1))
  let inner := dmax (dadd dp (dmax (dadd hmax dc) ncd)) (dadd dc npd)
  dadd actd (dadd (dadd dp dc) inner)

/-- State of the registration walk over the program: defined registers,
degrees, the constraint and sum degrees, the counts of rules 10 and 13, and
whether every rule so far held. -/
structure Walk where
  defd : ℕ → Bool
  deg : ℕ → Deg
  cdeg : Deg
  sdeg : Deg
  nEmit : ℕ
  nSum : ℕ
  helpers : ℕ
  ok : Bool

def Walk.init : Walk := ⟨fun r => r = 0 || r = 1, fun _ => dzero, dzero, dzero, 0, 0, 0, true⟩

def blockDeg (w : Walk) (x m : ℕ) : Deg := dmaxL ((blockList x m).map w.deg)

/-- The degree written by one instruction (to every output register). -/
def outDeg (d : Description) (w : Walk) : Instr → ℕ → Deg
  | .add _ a b, _ | .sub _ a b, _ => dmax (w.deg a) (w.deg b)
  | .mul _ a b, _ => dadd (w.deg a) (w.deg b)
  | .sqr _ a, _ | .sqsub _ a, _ => dscale (w.deg a) 2
  | .mulc _ a _, _ | .addc _ a _, _ | .mulp _ a _, _ => w.deg a
  | .fma _ a b c, _ => dmax (dadd (w.deg a) (w.deg b)) (w.deg c)
  | .pack4 _ a b c e, _ => dmaxL [w.deg a, w.deg b, w.deg c, w.deg e]
  | .pma _ acc s a b c e, _ => dmax (w.deg acc) (dadd (w.deg s) (dmaxL [w.deg a, w.deg b, w.deg c, w.deg e]))
  | .sum _ rs, _ => dmaxL (rs.map w.deg)
  | .lanes _ ts, _ => dmaxL (ts.map fun q => w.deg q.1)
  | .linc _ ts, _ => dmaxL (ts.map fun q => w.deg q.1)
  | .ldcol _ _ o, _ | .ldcols _ _ _ o, _ => openingDeg d.shape.n (d.openingAt o)
  | .ldpub .., _ | .ldch .., _ | .ldchs .., _ | .ldk .., _ => dzero
  | .sel _ _ a b, _ => dmax (w.deg a) (w.deg b)
  | .selprod _ first len, _ => fun j => if first ≤ j ∧ j < first + len then 1 else 0
  | .rowsel .., _ => fun j => if j < d.shape.n then 1 else 0
  | .selsum _ s hi lo, _ =>
    dadd (blockDeg w hi (2 ^ (d.shape.n - d.setNl s))) (blockDeg w lo (2 ^ d.setNl s))
  | .dots _ _ _ ts, _ => dmaxL (ts.map fun q => w.deg q.src)
  | .pos2 _ z s x u blk loc rate, g =>
    pos2Deg (blockDeg w z 24) (w.deg z) (if rate = 0 then dzero else blockDeg w x rate)
      (blockDeg w s 24) (fun i => w.deg (u + i)) (w.deg blk) (fun i => w.deg (loc + i)) g
  | .logup _ t z hi lo act reps, _ =>
    let tb := d.table t
    logupDeg tb (blockDeg w z tb.nLanes)
      (dadd (blockDeg w hi (2 ^ (d.shape.n - tb.nl))) (blockDeg w lo (2 ^ tb.nl))) (w.deg act)
      (dmaxL (reps.map fun r => w.deg r.h)) (dmaxL (reps.flatMap fun r => [w.deg r.lam, w.deg r.chi]))
  | .emit _, _ | .emitsum _, _ => dzero

/-- The rules of `validate` that one instruction must meet in the walk state
`w` (rules 4 to 9). -/
def walkGood (d : Description) (w : Walk) (ins : Instr) : Bool :=
  let rs := reads d ins
  let ws := writes ins
  rs.all (· < d.nRegs) && ws.all (· < d.nRegs) && ws.all (fun r => r ≠ 0 && r ≠ 1) &&
    rs.all w.defd && (!multiOut ins || disjointL ws rs) && operandOk d ins

/-- One step of the registration walk (`validate`'s program loop). -/
def walkStep (d : Description) (w : Walk) (ins : Instr) : Walk :=
  let ws := writes ins
  let deg' : ℕ → Deg := fun r =>
    match ws.findIdx? (· == r) with
    | some g => outDeg d w ins g
    | none => w.deg r
  let base := { w with defd := fun r => w.defd r || ws.contains r, deg := deg' }
  let next : Walk := match ins with
    | .emit a => { base with cdeg := dmax w.cdeg (w.deg a), nEmit := w.nEmit + 1 }
    | .emitsum a => { base with sdeg := dmax w.sdeg (w.deg a), nSum := w.nSum + 1 }
    | .logup _ _ _ _ _ _ reps => { base with helpers := w.helpers + 2 * reps.length }
    | _ => base
  { next with ok := w.ok && walkGood d w ins }

def walk (d : Description) : Walk := d.code.foldl (walkStep d) Walk.init

/-- sparse.rs::alignment and validate.rs::validate_impl. Divisibility by
2^k means all low k bits of the endpoint OR vanish. -/
def aligned (rs : List (ℕ × ℕ)) (k : ℕ) : Bool :=
  rs.all fun p => decide (2^k ∣ p.1) && decide (2^k ∣ p.2)

def gateDegree (d : Description) (j : ℕ) :=
  if d.masked then (if aligned (intervals d) (d.shape.n-j) then 0 else 1) else 0

/-- validate.rs::validate_impl uses the maximum over coordinates. -/
def degreeBound (d : Description) : ℕ :=
  ((List.range d.shape.n).map fun j => max ((walk d).cdeg j + 1) ((walk d).sdeg j) + gateDegree d j).foldl max 0

/-- Rule 13: the counts of the Protocol section. -/
def linksCount (d : Description) : ℕ :=
  (d.tables.map fun tb => (tb.entries.filter fun e => e.side < tb.nP).length).sum
def linkDegreeCount (d : Description) : ℕ := (d.tables.map Table.nLanes).foldl max 0

def Entry.runKey (e : Entry) : RunKey := ⟨e.side, e.lo, e.window, e.cond, e.condPub⟩

def runOrder (e : Entry) := [e.side, e.lo, e.window, e.cond, e.condPub, e.block]

def pushEntry (e : Entry) (rs : List CopyRun) : List CopyRun :=
  match rs with
  | [] => [⟨e.runKey, [(e.block, e.tagDelta)]⟩]
  | r :: tail =>
    if e.runKey = r.key then {r with items := (e.block, e.tagDelta) :: r.items} :: tail
    else ⟨e.runKey, [(e.block, e.tagDelta)]⟩ :: r :: tail

def compileRuns (tb : Table) : List CopyRun :=
  (tb.entries.mergeSort (fun a b => decide (runOrder a ≤ runOrder b))).foldr pushEntry []

/-- format.rs::valid_v2_flags and sparse.rs::layout_length_ok.
The decoder represents the four-byte suffix by a pair with lower endpoint zero. -/
def layoutOk (d : Description) : Bool :=
  if d.interval then d.masked && !d.activeRuns &&
    d.active.length == 1 && (d.active.head?.map Prod.fst == some 0)
  else if d.activeRuns then d.masked && 1 ≤ d.active.length && d.active.length ≤ 8 &&
    !(d.active.length == 1 && containsRow d.active 0)
  else d.active.isEmpty

/-- sparse.rs::reserve_next. -/
def reserveNext (d : Description) : Bool :=
  (!d.activeRuns && decide (intervals d = [(0,2^(d.shape.n-1))])) ||
    d.shape.openings.contains .successor

/-- sparse.rs::channel counts occurrences of digit u strictly below b. -/
def channel (b w u : ℕ) := b / (4*w)*w + min (b % (4*w) - u*w) w

def orderedRows (n : ℕ) (rs : List (ℕ × ℕ)) : Bool :=
  rs.all (fun p => p.1 < p.2 && p.2 < 2^n) &&
    decide (rs.Pairwise (fun p q => p.2 < q.1))

/-- sparse.rs::padding_fits, including each of the four residue channels. -/
def paddingFits (d : Description) (required : ℕ) : Bool :=
  let N := 2^d.shape.n
  let w := 2^(2 * d.shape.tau.getD 0 0)
  let e := (reserveNext d).toNat
  let rs := intervals d
  N - (rs.map fun p => p.2 + e - p.1).sum ≥ required &&
    (List.range 4).all fun u =>
      N/4 - (rs.map fun p => channel (p.2+e) w u - channel p.1 w u).sum ≥ d.protocol.queries

/-- validate.rs::validate_impl rejects XOR masks at or above the largest
common power of two dividing all endpoints (sparse.rs::alignment). -/
def alignedOpening (d : Description) : Opening → Bool
  | .xor m => (List.range (d.shape.n+1)).any fun k =>
      aligned (intervals d) k && m < 2^k
  | _ => true

/-- validate.rs::validate_impl checks reserved columns, mask capacity,
loads, and every expanded table entry via sparse.rs::is_active. -/
def prefixOk (d : Description) : Bool :=
  let s := d.shape
  let p := d.protocol
  let points := s.nOpen + 1 + p.oodPoints
  p.zk && s.nC1 == 1 && p.maskCol == s.nCols - 1 && 2 ≤ s.nC2 &&
  orderedRows s.n (intervals d) &&
  paddingFits d (5 * points + 4 * p.queries) &&
  2^s.n ≥ s.n * (p.sumcheckDegree+1) + points - 1 + 4 * p.queries &&
  s.openings.all (alignedOpening d) &&
  d.code.all (fun
    | .ldcol _ col _ => col + 1 ≤ s.nCols - 3
    | .ldcols _ col m _ => col + m ≤ s.nCols - 3
    | _ => true) &&
  d.tables.all (fun tb => tb.entries.all (fun e =>
    containsRow (intervals d) (e.block * 2^tb.nl + e.lo)))

def formatOk (d : Description) : Bool :=
  layoutOk d && d.version == (if d.masked || d.lanesOk || d.runs then 2 else 1) &&
  d.lanesOk == d.code.any (fun | .lanes .. => true | _ => false) &&
  1 ≤ d.seedLen && d.seedLen ≤ 160 &&
  1 ≤ d.slotNodes.1 && d.slotNodes.1 == d.slotNodes.2.1 && 1 ≤ d.slotNodes.2.2 &&
  (if d.runs then !d.tables.isEmpty && decide (d.schedule = d.tables.map compileRuns)
    else d.schedule.isEmpty) &&
  (!d.masked || prefixOk d)

/-- `validate` without rule 1, rule 3 and rule 12 (see the module comment). -/
def validOk (d : Description) : Bool :=
  formatOk d && shapeOk d.shape && protocolOk d.shape d.protocol && pubsOk d.pubs && constsOk d.consts &&
  poseidonOk d.poseidon && d.rowSets.length ≤ 16 && d.rowSets.all (rowSetOk d.shape.n) &&
  d.tables.length ≤ 4 && d.tables.all (tableOk d) &&
  2 ≤ d.nRegs && d.nRegs ≤ 1024 && 1 ≤ d.code.length && d.code.length ≤ 8192 &&
  (walk d).ok &&
  1 ≤ (walk d).nEmit && (walk d).nEmit ≤ 1024 && (walk d).nSum ≤ 64 &&
  degreeBound d ≤ d.protocol.sumcheckDegree &&
  d.protocol.lanes == (walk d).nEmit && d.protocol.helpers == (walk d).helpers &&
  d.protocol.links == linksCount d && d.protocol.linkDegree == linkDegreeCount d

/-! ## S1 to S7 (`scope` in `src/register.rs`) -/

/-- Register provenance of `scope`: the last instruction that wrote it. -/
inductive Prov
  | other
  | col (c : ℕ)
  | ch (i : ℕ)
  | logup (j : ℕ)
  deriving DecidableEq

structure ScopeWalk where
  prov : ℕ → Prov
  nLogup : ℕ
  emitted : ℕ → Bool
  ok : Bool

def ScopeWalk.init : ScopeWalk := ⟨fun _ => .other, 0, fun _ => false, true⟩

def isIdentity (d : Description) (o : ℕ) : Bool := d.openingAt o == .identity

def setProv (ws : List ℕ) (f : ℕ → Prov) (p : ℕ → Prov) : ℕ → Prov := fun r =>
  match ws.findIdx? (· == r) with
  | some i => f i
  | none => p r

/-- One step of the provenance walk of `scope`. -/
def scopeStep (d : Description) (s : ScopeWalk) : Instr → ScopeWalk
  | .ldcol t c o => { s with prov := setProv [t] (fun _ => if isIdentity d o then .col c else .other) s.prov }
  | .ldcols t c m o =>
    { s with prov := setProv (blockList t m) (fun i => if isIdentity d o then .col (c + i) else .other) s.prov }
  | .ldch t i => { s with prov := setProv [t] (fun _ => .ch i) s.prov }
  | .ldchs t i m => { s with prov := setProv (blockList t m) (fun k => .ch (i + k)) s.prov }
  | .logup t tb z _ _ _ reps =>
    let tab := d.table tb
    let windowsOk := (blockList z tab.nLanes).all fun r =>
      match s.prov r with
      | .col c => c < d.shape.nBase
      | _ => false
    let repsOk := (List.range reps.length).all fun j =>
      let r := reps.getD j default
      s.prov r.lam == .ch (2 * j) && s.prov r.chi == .ch (2 * j + 1) &&
      (match s.prov r.h with
        | .col c => d.shape.nBase ≤ c && c < d.shape.nBase + d.shape.nC2
        | _ => false)
    { prov := setProv (blockList t reps.length) (fun j => .logup j) s.prov,
      nLogup := s.nLogup + 1, emitted := s.emitted,
      ok := s.ok && s.nLogup == 0 && reps.length == 2 && windowsOk && repsOk }
  | .emit a =>
    match s.prov a with
    | .logup j => { s with emitted := fun k => s.emitted k || k == j }
    | _ => s
  | .emitsum _ => s
  | ins => { s with prov := setProv (writes ins) (fun _ => .other) s.prov }

def scopeWalk (d : Description) : ScopeWalk := d.code.foldl (scopeStep d) ScopeWalk.init

/-- S4 pairing and S5 conditions: sorted by `(tag, producer)`, consecutive
consumer-producer pairs with equal tags, distinct tags across pairs, equal
`cond` and `cond_pub` within a pair. Stated without sorting: every tag
occurs on exactly one producer and exactly one consumer entry, and the two
have the same condition. -/
def pairsOk (tb : Table) : Bool :=
  tb.entries.all fun e =>
    let same := tb.entries.filter fun f => f.tagDelta = e.tagDelta
    (same.filter fun f => f.side < tb.nP).length == 1 &&
    (same.filter fun f => ¬ f.side < tb.nP).length == 1 &&
    same.all fun f => f.cond == e.cond && f.condPub == e.condPub

/-- `scope`: S1 to S7. -/
def scopeOk (d : Description) : Bool :=
  let s := scopeWalk d
  -- S1
  d.protocol.zk && d.shape.nC1 == 1 && d.protocol.maskCol == d.shape.nBase + d.shape.nC2 &&
  -- S2
  d.protocol.helpers ≤ 64 &&
  -- S3
  d.protocol.preC2 == 4 && d.protocol.thetaIndex == 4 && d.protocol.zc == 5 &&
  d.protocol.postC2 + 1 == d.shape.n + 3 &&
  -- S4, S5
  d.tables.length ≤ 1 && s.ok &&
  (d.tables.length == 0 || (s.nLogup == 1 && s.emitted 0 && s.emitted 1)) &&
  d.tables.all pairsOk &&
  -- S7
  d.protocol.links < P

/-! ## The model configuration and `Registered` -/

/-- Least `T` with `X ≤ 100 T^2` (`least_threshold` in `src/ok128.rs`). -/
def leastThreshold (X : ℕ) : ℕ :=
  let c := (X + 99) / 100
  if Nat.sqrt c * Nat.sqrt c = c then Nat.sqrt c else Nat.sqrt c + 1

def ceilDiv (a b : ℕ) : ℕ := (a + b - 1) / b

/-- The configuration of `AIR-FORMAT.md` rule 14 and `AIR-LEAN-INTERFACE.md`
section 4 (`model_params` and `ok128::derive`). The atoms are set by
`Config.withM31`. -/
def configOf (d : Description) : Config :=
  let n := d.shape.n
  let dO := 2 ^ n
  let N₀ := 2 ^ (n + d.protocol.logBlowup)
  let N₁ := N₀ / 4
  let N₂ := N₁ / 4
  let d₁ := dO / 4 - 1
  let d₂ := dO / 16 - 1
  let T₀ := leastThreshold (121 * dO * N₀)
  let T₂ := ceilDiv T₀ 16
  { n := n, dR := d.protocol.sumcheckDegree,
    L := N₀ * (T₀ - dO) / (T₀ ^ 2 - N₀ * dO),
    cols := d.shape.nCols, base := d.shape.nBase,
    lanes := d.protocol.lanes, helpers := d.protocol.helpers,
    links := d.protocol.links, dLink := d.protocol.linkDegree,
    openings := d.shape.nOpen + (if d.protocol.zk then 1 else 0),
    k := d.protocol.oodPoints, dO := dO, N₀ := N₀, N₁ := N₁, N₂ := N₂, d₁ := d₁, d₂ := d₂,
    T₀ := T₀, T₁ := 4 * T₂, T₂ := T₂,
    K₀ := ceilDiv (1331 * N₀ ^ 2) (3 * dO),
    K₁ := ceilDiv (1331 * 3 * N₁ ^ 2) (3 * d₁),
    K₂ := ceilDiv (1331 * 3 * N₂ ^ 2) (3 * d₂),
    dF := 6, q := d.protocol.queries, f := n - 4, a := 0, b := 0, c := 0 }

/-! ## S8 to S11 (`scope_lanes` and `validate`) -/

/-- Provenance tags of the S8 walk. `clean` registers depend only on base
columns, public inputs, constants and the sumcheck point; `selprod f l x`
is output `x` of `SELPROD · f l`; `selsum s` is a `SELSUM` over row set `s`
whose selector blocks were `SELPROD` blocks of the set's split; `col c o` a
load of column `c` at opening `o`; `ch i` a load of challenge row `i`;
`logup j` output `j` of a `LOGUP` whose operands passed S10; `dirty`
anything else. -/
inductive Tag
  | clean
  | selprod (first len idx : ℕ)
  | selsum (set : ℕ)
  | col (c o : ℕ)
  | ch (i : ℕ)
  | logup (j : ℕ)
  | dirty
  deriving DecidableEq

def Tag.isClean (d : Description) : Tag → Bool
  | .clean | .selprod .. | .selsum .. => true
  | .col c _ => c < d.shape.nBase
  | _ => false

/-- The operands of the `LOGUP` instruction as the S8 walk saw them: selector
blocks, activity, helper registers, table, window block and the column that
each window register loaded. -/
structure LogupRec where
  hi : ℕ
  lo : ℕ
  act : ℕ
  h₁ : ℕ
  h₂ : ℕ
  tbl : ℕ
  z : ℕ
  col : ℕ → ℕ
  separate : Bool

structure ScopeWalk' where
  tag : ℕ → Tag
  logup : Option LogupRec
  /-- Emitted lanes in order, as tags. -/
  lanes : List Tag
  ok : Bool

def ScopeWalk'.init : ScopeWalk' := ⟨fun r => if r = 0 ∨ r = 1 then .clean else .dirty, none, [], true⟩

def tagsClean (d : Description) (t : ℕ → Tag) (rs : List ℕ) : Bool := rs.all fun r => (t r).isClean d

/-- Retag the block `t, ..., t + m - 1` by position. -/
def setTagB (t m : ℕ) (f : ℕ → Tag) (p : ℕ → Tag) : ℕ → Tag := fun r =>
  if t ≤ r ∧ r < t + m then f (r - t) else p r

/-- Retag the registers of `ws` with one tag. -/
def setTagC (ws : List ℕ) (v : Tag) (p : ℕ → Tag) : ℕ → Tag := fun r => if r ∈ ws then v else p r

/-- Every register of the selector blocks `hi`, `lo` holds the `SELPROD`
output of the split `(n - nl, nl)` with its own index. -/
def blocksOk (d : Description) (t : ℕ → Tag) (nl hi lo : ℕ) : Bool :=
  (List.range (2 ^ (d.shape.n - nl))).all (fun i => t (hi + i) == .selprod 0 (d.shape.n - nl) i) &&
  (List.range (2 ^ nl)).all (fun i => t (lo + i) == .selprod (d.shape.n - nl) nl i)

/-- Rust `scope_lanes` checks both split lengths before `is_selprod_block`. -/
def selectorBlocks (d : Description) (t : ℕ → Tag) (nl hi lo : ℕ) : Bool :=
  1 ≤ d.shape.n - nl && 1 ≤ nl && blocksOk d t nl hi lo

/-- S10 in `scope_lanes`. The selector blocks used to form the activity
may occupy different registers from those read by the lookup. -/
def selectorsOk (d : Description) (t : ℕ → Tag) (tb z hi lo act : ℕ) : Bool :=
  let tab := d.table tb
  let nl := tab.nl
  let actOk := act == 1 || match t act with
    | .selsum set => d.setNl set == nl && tab.entries.all fun e =>
        (d.rowSets.getD set default).rows.contains (e.block * 2 ^ nl + e.lo)
    | _ => false
  selectorBlocks d t nl hi lo && actOk && tagsClean d t (blockList z tab.nLanes)

/-- The tag used by the non-interference proof also records window and
challenge provenance from S3 and S4. These are checked in Rust by `scope`. -/
def logupGood (d : Description) (t : ℕ → Tag) (tb z hi lo act : ℕ) (reps : List Rep) : Bool :=
  let tab := d.table tb
  let nl := tab.nl
  let entryRows := tab.entries.map fun e => e.block * 2 ^ nl + e.lo
  let actOk := match t act with
    | .clean => act == 1
    | .selsum set => d.setNl set == nl && entryRows.all fun r => (d.rowSets.getD set default).rows.contains r
    | _ => false
  let zOk := (blockList z tab.nLanes).all fun r => match t r with
    | .col c o => c < d.shape.nBase && d.openingAt o == .identity
    | _ => false
  let repsOk := reps.length == 2 && (List.range 2).all fun j =>
    let r := reps.getD j default
    t r.lam == .ch (2 * j) && t r.chi == .ch (2 * j + 1) &&
      (match t r.h with | .col _ _ => true | _ => false)
  blocksOk d t nl hi lo && actOk && zOk && repsOk

def colOf (t : ℕ → Tag) (r : ℕ) : ℕ := match t r with | .col c _ => c | _ => 0

/-- S9 compares the two source indices before overwriting the destinations.
register.rs::scope already checks identity and the C2 range individually. -/
def helperPair (d : Description) (t : ℕ → Tag) (reps : List Rep) : Bool :=
  match t (reps.getD 0 default).h, t (reps.getD 1 default).h with
  | .col x o, .col y p =>
    isIdentity d o && isIdentity d p &&
    d.shape.nBase ≤ x && x < d.shape.nBase + d.shape.nC2 &&
    d.shape.nBase ≤ y && y < d.shape.nBase + d.shape.nC2 && x != y
  | _, _ => false

/-- One step of the S8/S10 walk. Arithmetic on clean registers is clean; any
other combination is dirty. -/
def scope'Step (d : Description) (s : ScopeWalk') : Instr → ScopeWalk'
  | .ldcol t c o => { s with tag := setTagC [t] (.col c o) s.tag }
  | .ldcols t c m o => { s with tag := setTagB t m (fun i => .col (c + i) o) s.tag }
  | .ldch t i => { s with tag := setTagC [t] (.ch i) s.tag }
  | .ldchs t i m => { s with tag := setTagB t m (fun k => .ch (i + k)) s.tag }
  | .selprod t first len => { s with tag := setTagB t (2 ^ len) (fun i => .selprod first len i) s.tag }
  | .selsum t set hi lo =>
    let v : Tag := if tagsClean d s.tag (reads d (.selsum t set hi lo)) then
      (if selectorBlocks d s.tag (d.setNl set) hi lo then .selsum set else .clean) else .dirty
    { s with tag := setTagC [t] v s.tag }
  | .logup t tb z hi lo act reps =>
    let good := logupGood d s.tag tb z hi lo act reps
    { tag := setTagB t reps.length (fun j => if good then .logup j else .dirty) s.tag,
      logup := some ⟨hi, lo, act, (reps.getD 0 default).h, (reps.getD 1 default).h, tb, z,
        (fun i => colOf s.tag (z + i)), helperPair d s.tag reps⟩,
      lanes := s.lanes,
      ok := s.ok && selectorsOk d s.tag tb z hi lo act }
  | .emit a => { s with lanes := s.lanes ++ [s.tag a] }
  | .emitsum _ => s
  | ins =>
    let clean := tagsClean d s.tag (reads d ins)
    { s with tag := setTagC (writes ins) (if clean then .clean else .dirty) s.tag }

def scope'Walk (d : Description) : ScopeWalk' := d.code.foldl (scope'Step d) ScopeWalk'.init

/-- S8: every lane but the last two is clean; with a table the last two are
the two `LOGUP` outputs, in order. -/
def s8 (d : Description) : Bool :=
  let s := scope'Walk d
  let k := s.lanes.length
  if d.tables.length = 0 then s.lanes.all (Tag.isClean d)
  else 2 ≤ k && (s.lanes.take (k - 2)).all (Tag.isClean d) &&
    s.lanes.drop (k - 2) == [.logup 0, .logup 1]

/-- S9: without a table, no `EMITSUM`; with a table, the program ends with
`LDCH m (n+5); SQR m2 m; SUB na 1 act; FMA c m2 na m; FMA hc m2 h₂ h₁;
MUL s c hc; EMITSUM s` for the `LOGUP` operands `act`, `h₁`, `h₂`, no other
instruction is an `EMITSUM`, the seven registers do not overwrite a value
the tail still reads, and no instruction after the `LOGUP` writes `act`,
`h₁` or `h₂`. -/
def tailOk (d : Description) : Bool :=
  let code := d.code
  let k := code.length
  let noSum := fun (l : List Instr) => l.all fun i => match i with | .emitsum _ => false | _ => true
  if d.tables.length = 0 then noSum code
  else
    match (scope'Walk d).logup, code.drop (k - 7) with
    | some ⟨_, _, act, h₁, h₂, _, _, _, _⟩,
      [.ldch m i, .sqr m2 m', .sub na one act', .fma c m2' na' m'', .fma hc m2'' h₂' h₁',
        .mul s c' hc', .emitsum s'] =>
      let pre := code.take (k - 7)
      -- the registers act, h₁, h₂ are not written after the LOGUP
      let afterLogup := (pre.reverse.takeWhile fun i => match i with | .logup .. => false | _ => true)
      noSum pre && i == d.shape.n + 5 && m' == m && one == 1 && act' == act && m2' == m2 && na' == na &&
      m'' == m && m2'' == m2 && h₂' == h₂ && h₁' == h₁ && c' == c && hc' == hc && s' == s &&
      [act, h₁, h₂].all (fun r => r ≠ m && r ≠ m2 && r ≠ na && r ≠ c && r ≠ hc) &&
      m2 ≠ m && na ≠ m && na ≠ m2 && c ≠ m2 && hc ≠ c &&
      afterLogup.all (fun i => disjointL (writes i) [act, h₁, h₂])
    | _, _ => false

def s9 (d : Description) : Bool :=
  tailOk d && ((scope'Walk d).logup.all LogupRec.separate)

/-- S10, the selector, activity and clean-window tests of `scope_lanes`.
The single-table, identity-opening and challenge checks belong to `scopeOk`. -/
def s10 (d : Description) : Bool := (scope'Walk d).ok

/-- S11: no emitted degree saturates (every coordinate below 255). -/
def s11 (d : Description) : Bool :=
  (List.range d.shape.n).all fun j => (walk d).cdeg j < 255 && (walk d).sdeg j < 255

/-- Lengths of verifier absorptions after S1 and S3. The claims row
includes one mask opening. Semantic and opening frames differ in parity. -/
def frameLengths (d : Description) : List ℕ :=
  let c := d.shape.nCols
  [39,71,59,39 + 20*d.protocol.sumcheckDegree,39 + 20*(d.shape.nOpen+1)*c,
   38 + 20*d.protocol.oodPoints*c,78,278,310,38 + 40*2^(d.shape.n-4),38,118]

def publicBytes (d : Description) : ℕ :=
  (d.pubs.map fun t => if t == .ext then 20 else 4).sum

def boundSeedSize (d : Description) := d.seedLen + 69 + publicBytes d
def unboundSeedSize (d : Description) := d.seedLen + 37 + publicBytes d
def openingSize (d : Description) := d.domains.opening.length + 33

def reserved (d : Description) : List (ℕ × List ℕ) :=
  [(66,[82,2]),(34 + 16*d.shape.nBase + 80*d.shape.nC1,[16,113]),
   (34 + 80*d.shape.nC2,[16,241]),(194,[16,114])]

def separateInit (d : Description) (n : ℕ) (tag : List ℕ) : Bool :=
  37 < n && !(frameLengths d).contains n &&
  (reserved d).all fun r => n != r.1 || tag.take 2 != r.2

/-- S12 concerns the two transcript initialisations for both the AIR-bound and
unbound seed formats. The second byte of a one-byte seed domain is the binding
flag (1 when AIR-bound, 0 when unbound). -/
def s12 (d : Description) : Bool :=
  let a := d.domains
  a.opening.length ≤ 255 && a.variant < 256 &&
  a.seed.all (· < 256) && a.opening.all (· < 256) &&
  (boundSeedSize d != openingSize d || (a.seed ++ [1]).take 2 != a.opening.take 2) &&
  (unboundSeedSize d != openingSize d || (a.seed ++ [0]).take 2 != a.opening.take 2) &&
  separateInit d (boundSeedSize d) (a.seed ++ [1]) &&
  separateInit d (unboundSeedSize d) (a.seed ++ [0]) &&
  separateInit d (openingSize d) a.opening

def Scope (d : Description) : Prop := s8 d = true ∧ s9 d = true ∧ s10 d = true ∧ s11 d = true ∧ s12 d = true

end StarkGen.Bytecode
