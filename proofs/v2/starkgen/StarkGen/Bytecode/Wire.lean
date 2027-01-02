import StarkGen.Bytecode.Schedule

/-! Little-endian AIR records. Reads quantifies over the unconsumed suffix,
so independently checked fragments can be combined without replaying them.
The byte carrier is a list of natural numbers in [0,256). -/
namespace StarkGen.Bytecode.Wire

abbrev Bytes := List ℕ
abbrev Reader (α : Type) := StateT Bytes Option α

def byte : Reader ℕ
  | [] => none
  | b :: bs => if b < 256 then some (b,bs) else none

def word : Reader ℕ := do return (← byte) + 256 * (← byte)
def long : Reader ℕ := do return (← word) + 65536 * (← word)

def many {α} (p : Reader α) : ℕ → Reader (List α)
  | 0 => pure []
  | n+1 => do return (← p) :: (← many p n)

def Reads {α} (p : Reader α) (bs : Bytes) (v : α) : Prop :=
  ∀ tail, p.run (bs ++ tail) = some (v,tail)

structure Sequence {α} (p : Reader α) (bs : Bytes) (xs : List α) : Prop where
  read : Reads (many p xs.length) bs xs

theorem join {α} {p : Reader α} {a b x y} (h : Sequence p a x) (k : Sequence p b y) :
    Sequence p (a ++ b) (x ++ y) := by
  have split (n m : ℕ) (bs : Bytes) :
      (many p (n+m)).run bs = ((many p n).run bs).bind (fun t =>
        ((many p m).run t.2).map (fun u => (t.1 ++ u.1,u.2))) := by
    induction n generalizing bs with
    | zero =>
      simp only [Nat.zero_add,many,StateT.run_pure]
      change _ = ((many p m).run bs).map (fun t => (t.1,t.2))
      cases (many p m).run bs <;> rfl
    | succ n ih =>
      rw [Nat.succ_add,many,many,StateT.run_bind,StateT.run_bind]
      cases p.run bs with
      | none => rfl
      | some t =>
        simp only [Option.bind_some, Option.bind_eq_bind,StateT.run_bind,StateT.run_pure,ih]
        cases (many p n).run t.2 with
        | none => rfl
        | some v => simp only [Option.bind_some, Option.bind_eq_bind,Option.pure_def]; cases (many p m).run v.2 <;> rfl
  constructor
  intro tail
  rw [List.length_append,List.append_assoc,split,h.read (b ++ tail)]
  change ((many p y.length).run (b ++ tail)).map _ = _
  rw [k.read tail]
  rfl

def scalar (k : ℕ) : SRef := if k < 2147483648 then .const k else .pub (k-2147483648)
def block (k : ℕ) : BRef := if k < 2147483648 then .pool k else .pub (k-2147483648)

def gate : Reader Gate := do
  let k ← byte
  let i ← word
  match k with
  | 0 => guard (i == 0); return .always
  | 1 => return .ifOne i
  | 2 => return .ifZero i
  | _ => fun _ => none

def flag : Reader Bool := do
  let b ← byte
  guard (b ≤ 1)
  return b == 1

def instr : Reader Instr := do
  let op ← byte
  let t ← word
  match op with
  | 1 => return .add t (← word) (← word)
  | 2 => return .sub t (← word) (← word)
  | 3 => return .mul t (← word) (← word)
  | 4 => return .sqr t (← word)
  | 5 => return .mulc t (← word) (← long)
  | 6 => return .addc t (← word) (← long)
  | 7 => return .fma t (← word) (← word) (← word)
  | 8 => return .sqsub t (← word)
  | 9 => return .pack4 t (← word) (← word) (← word) (← word)
  | 10 => return .pma t (← word) (← word) (← word) (← word) (← word) (← word)
  | 11 => return .sum t (← many word (← byte))
  | 12 => return .linc t (← many (do return (← word, scalar (← long))) (← byte))
  | 16 => return .ldcol t (← word) (← byte)
  | 17 => return .ldcols t (← word) (← word) (← byte)
  | 18 => return .ldpub t (← word)
  | 19 => return .ldch t (← word)
  | 20 => return .ldchs t (← word) (← word)
  | 21 => return .ldk t (← long)
  | 24 => return .mulp t (← word) (← word)
  | 25 => return .sel t (← word) (← word) (← word)
  | 28 => return .emit t
  | 29 => return .emitsum t
  | 32 => return .selprod t (← byte) (← byte)
  | 33 => return .rowsel t (← long)
  | 34 => return .selsum t (← byte) (← word) (← word)
  | 35 =>
    let n ← byte
    let k ← byte
    let f ← flag
    return .dots t k f (← many (do return ⟨← word,block (← long),← gate⟩) n)
  | 36 => return .pos2 t (← word) (← word) (← word) (← word) (← word) (← word) (← byte)
  | 37 =>
    let tbl ← byte
    let n ← byte
    return .logup t tbl (← word) (← word) (← word) (← word)
      (← many (do return ⟨← word,← word,← word⟩) n)
  | 38 => return .lanes t (← many (do return (← word, scalar (← long), ← gate)) (← byte))
  | _ => fun _ => none

def entry : Reader Entry := do
  return ⟨← byte,← word,← byte,← long,← byte,← byte,← word⟩

def runRecord : Reader CopyRun := do
  let k : RunKey := ⟨← byte,← byte,← byte,← byte,← word⟩
  return ⟨k,← many (do return (← word,← long)) (← word)⟩

def window : Reader Window := do
  if ← flag then return .concat (← byte) (← byte)
  else return .direct (← byte) (← byte)

def group : Reader Group := do
  return ⟨← many byte (← byte),← many word (← word)⟩

def rowset : Reader RowSet := do
  return ⟨← byte, ← many group (← byte)⟩

def opening : Reader Opening := do
  let k ← byte
  let v ← long
  match k with
  | 0 => guard (v == 0); return .identity
  | 1 => guard (v == 0); return .successor
  | 2 => return .xor v
  | _ => fun _ => none

def shape : Reader Shape := do
  let n ← byte
  return ⟨n,← word,← word,← word,← many opening (← byte),← many byte (n/2)⟩

/-- sparse.rs::layout_length_ok and intervals. The section length supplies
the run count. Calls consume the entire declared section. -/
def shapeSection (size : ℕ) (interval runs : Bool) : Reader (Shape × List (ℕ × ℕ)) := do
  let s ← shape
  let fixed := 8 + 5*s.nOpen + s.n/2
  let extra := size - fixed
  guard (fixed ≤ size)
  if interval then
    guard (!runs && extra == 4)
    return (s,[(0,← long)])
  else if runs then
    guard (extra > 0 && extra % 8 == 0 && extra ≤ 64)
    return (s,← many (do return (← long,← long)) (extra/8))
  else
    guard (extra == 0)
    return (s,[])

def pub : Reader PubType := do
  match ← byte with
  | 0 => return .base
  | 1 => return .bit
  | 2 => return .ext
  | _ => fun _ => none

def poseidon : Reader (Option Poseidon2) := do
  if !(← flag) then return none
  let a ← many (many long 24) 4
  let b ← many (many long 24) 4
  let c ← many long 22
  let s ← many byte 23
  return some ⟨fun i j => (a[i.val]!).getD j.val 0,
    fun i j => (b[i.val]!).getD j.val 0,fun i => c.getD i.val 0,fun i => s.getD i.val 0⟩

def protocol : Reader (Protocol × Domains × (ℕ × ℕ × ℕ)) := do
  let b ← byte
  let q ← byte
  let blocks ← byte
  let draws ← word
  let k ← byte
  let attempts ← byte
  let degree ← byte
  let pre ← byte
  let post ← byte
  let zk ← flag
  let mask ← word
  let z ← word
  let theta ← word
  let slots := (← word,← word,← word)
  let arity ← many byte 2
  let _ ← many byte 8
  let variant ← byte
  let p : Protocol := ⟨b,q,blocks,draws,k,attempts,degree,pre,post,zk,mask,z,theta,arity,
    ← word, ← word, ← word, ← byte⟩
  let seed ← many byte (← word)
  let opening ← many byte (← word)
  return (p,⟨seed,opening,variant⟩,slots)

def tableHead : Reader (Table × ℕ) := do
  let t : Table := ⟨← byte, ← byte, ← byte, ← byte, ← long, ← many window (← byte), []⟩
  return (t,← word)

def flagWord (d : Description) := d.masked.toNat + 2*d.lanesOk.toNat + 4*d.runs.toNat +
  8*d.interval.toNat + 16*d.activeRuns.toNat

def directory : Reader (ℕ × ℕ × ℕ × List ℕ) := do
  guard ((← many byte 8) == [65,83,80,73,83,65,73,82])
  return (← word,← word,← long,← many long 8)

/-- Relational decoder for a single table. For RUNS the decoded table
is the canonical ordered preimage of the run stream. Registration checks
strict entry order, so a permutation cannot change this preimage. -/
def TableBody (d : Description) (t : Table) (bs : Bytes) : Prop :=
  if d.runs then
    d.schedule = [compileRuns t] ∧
    ∃ count body, bs = count ++ body ∧ Reads word count (compileRuns t).length ∧
      Sequence runRecord body (compileRuns t)
  else d.schedule = [] ∧ Sequence entry bs t.entries

structure Parts where
  header : Bytes
  sections : List Bytes
  tableStart : Bytes
  tableData : Bytes
  codeStart : Bytes
  program : Bytes

def Parts.bytes (v : Parts) := v.header ++ v.sections.flatten ++
  (v.tableStart ++ v.tableData) ++ (v.codeStart ++ v.program)

/-- The one-table fragment of the AIR language. Each section must consume
its entire declared length. The protocol reader retains both domains and the variant. -/
def Decodes (bs : Bytes) (d : Description) : Prop :=
  ∃ (v : Parts) (a b c f g h : Bytes) (t : Table),
    bs = v.bytes ∧ v.sections = [a,b,c,f,g,h] ∧ d.tables = [t] ∧
    Reads directory v.header (d.version, flagWord d, bs.length,
      (v.sections ++ [v.tableStart ++ v.tableData,v.codeStart ++ v.program]).map List.length) ∧
    Reads (shapeSection a.length d.interval d.activeRuns) a (d.shape,d.active) ∧ Reads protocol b (d.protocol,d.domains,d.slotNodes) ∧
    Reads (do many pub (← word)) c d.pubs ∧ Reads (do many long (← word)) f d.consts ∧
    Reads poseidon g d.poseidon ∧ Reads (do many rowset (← byte)) h d.rowSets ∧
    Reads (do guard ((← byte) == 1); tableHead) v.tableStart
      ({t with entries := []},t.entries.length) ∧ TableBody d t v.tableData ∧
    Reads (do return (← word,← word)) v.codeStart (d.nRegs,d.code.length) ∧
    Sequence instr v.program d.code

#print axioms join
end StarkGen.Bytecode.Wire
