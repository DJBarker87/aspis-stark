import StarkGen.Bytecode.Wire
import StarkGen.Bytecode.WalkCertificate
import StarkGen.Bytecode.PaymentData

/-! Read the five pinned AIRs with the Lean wire readers. Emit inputs to
the certificate generator. Only Cert.certify uses the proposed hints. -/
open StarkGen.Bytecode
namespace StarkGen.FiatShamir.Discharge.Fixtures
open Wire

private def readTables : Wire.Reader (List Table) := do
  many (do
    let (t,n) ← tableHead
    return { t with entries := ← many entry n }) (← byte)

private def sectionOf {α : Type} (size : ℕ) (p : Wire.Reader α) : Wire.Reader α := do
  let start := (← get).length
  let x ← p
  guard (start == (← get).length + size)
  return x

private def readFixture : Wire.Reader Description := do
  let len := (← get).length
  let (version, flags, total, lens) ← directory
  guard (total == len)
  let size := fun i => lens.getD i 0
  guard (flags == 0 || flags == 9 || flags == 11)
  let interval := flags != 0
  let (shape, active) ← sectionOf (size 0) (shapeSection (size 0) interval false)
  let (protocol, domains, slots) ← sectionOf (size 1) Wire.protocol
  let pubs ← sectionOf (size 2) (do many pub (← word))
  let consts ← sectionOf (size 3) (do many long (← word))
  let some pp ← sectionOf (size 4) Wire.poseidon | fun _ => none
  guard ((List.finRange 4).all fun i => (List.finRange 24).all fun j =>
    pp.rcInitial i j == Payment.params.rcInitial i j &&
    pp.rcFinal i j == Payment.params.rcFinal i j)
  guard ((List.finRange 22).all fun i => pp.rcInternal i == Payment.params.rcInternal i)
  guard ((List.finRange 23).all fun i => pp.shifts i == Payment.params.shifts i)
  let rowSets ← sectionOf (size 5) (do many rowset (← byte))
  let tables ← sectionOf (size 6) readTables
  guard ((← get).length == size 7)
  let nRegs ← word
  let code ← many instr (← word)
  return { shape, protocol, pubs, consts, poseidon := some Payment.params, rowSets, tables,
           nRegs, code, version, masked := interval, interval, active, lanesOk := flags == 11,
           domains, slotNodes := slots }

private def line {α : Type} [Repr α] (name : String) (x : α) : IO Unit :=
  IO.println ("air " ++ name ++ " " ++ (repr x).pretty 1000000)

private def hints (name : String) : IO Unit := do
  let bytes ← IO.FS.readBinFile ("StarkGen/FiatShamir/Discharge/fixtures/" ++ name)
  let some (d, []) := readFixture.run (bytes.data.toList.map UInt8.toNat)
    | throw (IO.userError ("decode " ++ name))
  IO.println ("air fixture " ++ name)
  line "shape" d.shape
  line "protocol" d.protocol
  line "pubs" d.pubs
  line "consts" d.consts
  line "rowSets" d.rowSets
  line "tables" d.tables
  line "nRegs" d.nRegs
  line "version" d.version
  line "masked" d.masked
  line "interval" d.interval
  line "active" d.active
  line "lanesOk" d.lanesOk
  line "domains" d.domains
  line "slotNodes" d.slotNodes
  let mut st := Cert.start
  for i in d.code do
    line "op" i
    let ws := writes i
    let s := Cert.next d st i
    let rows := ws.map fun r => (List.range 10).map (s.w.deg r)
    let clean := !ws.isEmpty && ws.all fun r => s.t.tag r == .clean
    let h : Cert.Hint := ⟨ws.headD 0,rows,clean⟩
    unless Cert.matchesHint s h do throw (IO.userError ("step " ++ name))
    IO.println s!"air hint {h.first} {clean} {rows}"
    st := Cert.save s h
  IO.println s!"air counts {d.code.length} {st.w.nEmit} {st.w.nSum} {st.w.helpers}"

#eval ["preimage","chain","allowlist","claim","range_check"].forM hints
end StarkGen.FiatShamir.Discharge.Fixtures
