import StarkGen.Bytecode.Wire
import StarkGen.Bytecode.Fibonacci

/-! Executable differential corpus. The numeric inputs are invariant across
the mutations. Check that invariant before reusing the proved numeric verdict. -/
namespace StarkGen.Bytecode.Differential
open Wire

def sized {α} (n : ℕ) (read : Reader α) : Reader α := do
  let k := (← get).length
  let x ← read
  guard (k == n + (← get).length)
  return x

def rawTable : Reader Table := do
  let (t,n) ← tableHead
  return { t with entries := ← many entry n }

/-- No compressed copy schedule. ACTIVE_RUNS is independent of that flag. -/
def parse : Reader Description := do
  let size := (← get).length
  let (version,flags,total,lens) ← directory
  guard (total == size && flags < 32 && !flags.testBit 2)
  let [a,b,c,f,g,h,t,p] := lens | fun _ => none
  let (s,rs) ← sized a (shapeSection a (flags.testBit 3) (flags.testBit 4))
  let (pr,seed,slots) ← sized b protocol
  let pubs ← sized c (do many pub (← word))
  let ks ← sized f (do many long (← word))
  let pos ← sized g poseidon
  let sets ← sized h (do many rowset (← byte))
  let tabs ← sized t (do many rawTable (← byte))
  let (nr,ins) ← sized p (do return (← word,← many instr (← word)))
  guard (← get).isEmpty
  return ⟨s,pr,pubs,ks,pos,sets,tabs,nr,ins,version,flags.testBit 0,flags.testBit 3,flags.testBit 4,rs,flags.testBit 1,
    false,[],seed,slots⟩

def params (d : Description) :=
  (d.shape.n,d.shape.nBase,d.shape.nCols,d.shape.nOpen,d.protocol.zk,
    d.protocol.logBlowup,d.protocol.queries,d.protocol.sumcheckDegree,d.protocol.oodPoints,
    d.protocol.lanes,d.protocol.helpers,d.protocol.links,d.protocol.linkDegree)

def checks (d : Description) :=
  validOk d && scopeOk d && s8 d && s9 d && s10 d && s11 d && s12 d

theorem checks_iff (d : Description) (hp : params d = params (Fibonacci.vector 10 13 21)) :
    checks d = true ↔ Registered d ∧ Scope d := by
  have eq : configOf d = configOf (Fibonacci.vector 10 13 21) := by
    simp only [params,Prod.mk.injEq] at hp
    obtain ⟨a,b,c,e,f,g,h,i,j,k,l,m,n⟩ := hp
    simp only [configOf,a,b,c,e,f,g,h,i,j,k,l,m,n]
  simp only [checks,Bool.and_eq_true,Registered,Scope,eq,
    Fibonacci.registered_10_13.1.2.2,and_true,and_assoc]

def verdict (bs : Bytes) : Option Bool := do
  let some (d,_) := parse.run bs | return false
  guard (params d == params (Fibonacci.vector 10 13 21))
  return checks d

-- ee499bb2e60, solmath-stark/tests/vectors/fib_n10_b13_q21/air.bin
def seed : Bytes := [65, 83, 80, 73, 83, 65, 73, 82, 1, 0, 0, 0, 71, 1, 0, 0, 23, 0, 0, 0, 90, 0, 0, 0, 5, 0, 0, 0, 2, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 156, 0, 0, 0, 10, 2, 0, 1, 0, 1, 0, 2, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 2, 3, 4, 13, 21, 8, 64, 0, 2, 16, 12, 4, 12, 1, 3, 0, 5, 0, 4, 0, 185, 1, 185, 1, 185, 1, 2, 2, 65, 83, 80, 73, 83, 65, 73, 82, 1, 5, 0, 0, 0, 0, 0, 0, 21, 0, 65, 83, 80, 73, 83, 45, 83, 84, 65, 82, 75, 58, 84, 69, 83, 84, 58, 83, 69, 69, 68, 24, 0, 65, 83, 80, 73, 83, 45, 83, 84, 65, 82, 75, 58, 84, 69, 83, 84, 58, 79, 80, 69, 78, 73, 78, 71, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 23, 0, 26, 0, 16, 2, 0, 0, 0, 0, 16, 3, 0, 1, 0, 0, 16, 4, 0, 0, 0, 1, 16, 5, 0, 1, 0, 1, 33, 6, 0, 0, 0, 0, 0, 33, 7, 0, 255, 3, 0, 0, 2, 8, 0, 1, 0, 7, 0, 2, 9, 0, 4, 0, 3, 0, 3, 10, 0, 8, 0, 9, 0, 1, 11, 0, 2, 0, 3, 0, 2, 12, 0, 5, 0, 11, 0, 3, 13, 0, 8, 0, 12, 0, 18, 14, 0, 0, 0, 18, 15, 0, 1, 0, 18, 16, 0, 2, 0, 2, 17, 0, 2, 0, 14, 0, 3, 18, 0, 6, 0, 17, 0, 2, 19, 0, 3, 0, 15, 0, 3, 20, 0, 6, 0, 19, 0, 2, 21, 0, 3, 0, 16, 0, 3, 22, 0, 7, 0, 21, 0, 28, 10, 0, 28, 13, 0, 28, 18, 0, 28, 20, 0, 28, 22, 0]

def specimen (i : ℕ) : Bytes :=
  let j := i % 1024
  let bs := ((seed.set 202 (j%256)).set 203 (j/256)).set 209 ((j*41+3)%256)
  let bs := bs.set 210 ((j*41+3)/256%4)
  match i/1024 with
  | 0 => bs
  | 1 =>
    -- Replace ADD r11 r2 r3 with two unconditional LANES terms.
    let hdr := ((((bs.set 8 2).set 10 2).set 12 86).set 44 171)
    hdr.take 234 ++ [38,11,0,2,2,0,1,0,0,0,0,0,0,3,0,1,0,0,0,0,0,0] ++ hdr.drop 241
  | 2 => (bs.set 234 2).set 237 (j%8)
  | _ =>
    let faults := [(0,0),(8,2),(10,2),(12,0),(44,0),(70,0),(74,0),(79,3),
      (83,2),(86,2),(88,0),(163,3),(171,21),(175,255),(176,1),(178,255),
      (180,2),(203,4),(216,22),(237,23),(258,3),(312,29),(313,22+1),(234,3)]
    let q := faults.getD (j%faults.length) (0,0)
    if i < 4096 then bs.set q.1 q.2
    else if i < 5120 then bs.set 178 3
    else bs.set 176 0

def hex (bs : Bytes) : String := Id.run do
  let digits := "0123456789abcdef".toList.toArray
  let mut s := ""
  for x in bs do s := (s.push digits[x/16]!).push digits[x%16]!
  return s

def write : IO Unit := IO.FS.withFile "agreement.tsv" .write fun out => do
  for i in [:6144] do
    let bs := specimen i
    let some ok := verdict bs | throw (IO.userError s!"parameter drift at {i}")
    out.putStrLn s!"{i}\t{ok}\t{hex bs}"

/-- Numeric checks for the new configurations use the actual projection. -/
def full (d : Description) := checks d && (configOf d).withM31.ok128

theorem full_iff (d : Description) : full d = true ↔ Registered d ∧ Scope d := by
  simp only [full,checks,Registered,Scope,Bool.and_eq_true]
  tauto

/-- scope_lanes at 9f251841626, before the additional S9 comparison. -/
def pinned (d : Description) :=
  validOk d && scopeOk d && s8 d && tailOk d && s10 d && s11 d && (configOf d).withM31.ok128

def le32 (v : ℕ) : Bytes := [v%256,v/256%256,v/65536%256,v/16777216%256]

def layout (flags degree : ℕ) (extra : Bytes) (op : ℕ := 1) : Bytes :=
  let bs := (((((seed.set 8 2).set 10 flags).set 51 2).set 78 degree).set 82 4)
  let bs := ((bs.set 12 (71+extra.length)).set 16 (23+extra.length)).set 61 op
  let bs := if op == 2 then bs.set 62 3 else bs
  bs.take 71 ++ extra ++ bs.drop 71

def layouts : List Bytes := Id.run do
  let mut cases := []
  for degree in [11,12,13,14] do
    for op in [1,2] do
      cases := layout 1 degree [] op :: cases
      for a in [0,1,2,3,4,7,8,15,16,63,64,127,128,255,256,257,384,511,512,513,
          640,768,896,912,913,914,915,916,917,960,1023,1024,1025,4294967295] do
        cases := layout 9 degree (le32 a) op :: cases
      for ends in [[0,64],[1,65],[4,68],[0,16,20,128],[0,16,16,32],[0,17,16,32],
          [5,5],[140,90],[32,36,0,4],[0,8,12,1024],[0,8,12,1023],
          (List.range 8).flatMap (fun i => [8*i,8*i+4]),
          (List.range 9).flatMap (fun i => [8*i,8*i+4])] do
        cases := layout 17 degree (ends.flatMap le32) op :: cases
  for flags in [0,2,4,8,10,11,13,16,18,19,21,24,25,31,32,33,255] do
    for extra in [[],le32 512,le32 16 ++ le32 64] do
      cases := layout flags 13 extra :: cases
  for pair in [(9,[]),(9,le32 12 ++ le32 40),(17,[]),(17,le32 512),(1,le32 512)] do
    cases := layout pair.1 13 pair.2 :: cases
  return cases.reverse

/-- Payment v1 has LDCOL operands at 5834 and 5840. The second h
register occurs in LOGUP at 9114 and in the tail FMA at 9246. -/
def helpers (p : Bytes) : List Bytes :=
  [p,(p.set 5834 28).set 5840 27,p.set 5834 26,p.set 5840 29,
   p.set 5836 1,p.set 5842 1,p.set 9114 77,p.set 9246 77,
   p.set 5834 28,p.set 5840 27,(p.set 9114 77).set 9246 77]

def writeActive : IO Unit := IO.FS.withFile "active.tsv" .write fun out => do
  let v ← IO.FS.readBinFile "payment.v1"
  let cases := layouts ++ helpers (v.data.toList.map UInt8.toNat)
  for bs in cases, i in [:cases.length] do
    let (ok,raw) := match parse.run bs with
      | some (d,_) => (full d,pinned d)
      | none => (false,false)
    out.putStrLn s!"{i}\t{ok}\t{raw}\t{hex bs}"

#eval write
#eval writeActive
#print axioms full_iff
#print axioms checks_iff
end StarkGen.Bytecode.Differential
