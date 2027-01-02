import StarkGen.Bytecode.FrozenCode1
import StarkGen.Bytecode.FrozenCode2
import StarkGen.Bytecode.FrozenEntries
import StarkGen.Bytecode.FrozenRuns

namespace StarkGen.Bytecode.Payment
open Wire Frozen

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

def sections := [sec1,sec2,sec3,sec4,sec5,sec6]
def parts1 : Parts := ⟨directory1,sections,tbStart,table1,start1,program1⟩
def parts2 : Parts := ⟨directory2,sections,tbStart,table2,start2,program2⟩
def bytes1 := parts1.bytes
def bytes2 := parts2.bytes

theorem commonShape : Reads (shapeSection sec1.length false false) sec1 (shape,[]) := fun _ => rfl
theorem commonProtocol : Reads protocol sec2 (proto,paymentDomains,(347,347,307)) := fun _ => rfl
theorem commonPublic : Reads (do many pub (← word)) sec3 payment_description.pubs :=
  fun _ => rfl
theorem commonPool : Reads (do many long (← word)) sec4 pool := fun _ => rfl
theorem commonPoseidon : Reads Wire.poseidon sec5 (some params) := fun _ => rfl
theorem commonSets : Reads (do many rowset (← byte)) sec6 sets := fun _ => rfl
theorem commonTable : Reads (do guard ((← byte) == 1); tableHead) tbStart
    ({table with entries := []},table.entries.length) := fun _ => rfl

theorem length1 : bytes1.length = 9260 := by
  simp only [bytes1,parts1,Parts.bytes,sections,List.flatten_cons,List.flatten_nil,
    table1,program1,List.length_append]
  rfl

theorem length2 : bytes2.length = 8967 := by
  simp only [bytes2,parts2,Parts.bytes,sections,List.flatten_cons,List.flatten_nil,
    table2,stream,program2,List.length_append]
  rfl

theorem decode_v1 : Decodes bytes1 payment_description := by
  refine ⟨parts1,sec1,sec2,sec3,sec4,sec5,sec6,table,rfl,rfl,rfl,?_,
    commonShape,commonProtocol,commonPublic,commonPool,commonPoseidon,commonSets,
    commonTable,?_,fun _ => rfl,readProgram1⟩
  · rw [length1]
    simp only [parts1,sections,List.cons_append,List.nil_append,List.map_cons,List.map_nil,
      table1,program1,List.length_append]
    exact fun _ => rfl
  · exact ⟨rfl,readEntries⟩

theorem decode_v2 : Decodes bytes2 paymentV2 := by
  refine ⟨parts2,sec1,sec2,sec3,sec4,sec5,sec6,table,rfl,rfl,rfl,?_,
    commonShape,commonProtocol,commonPublic,commonPool,commonPoseidon,commonSets,
    commonTable,?_,fun _ => rfl,readProgram2⟩
  · rw [length2]
    simp only [parts2,sections,List.cons_append,List.nil_append,List.map_cons,List.map_nil,
      table2,stream,program2,List.length_append]
    exact fun _ => rfl
  · unfold TableBody
    rw [if_pos (show paymentV2.runs = true by rfl)]
    refine ⟨rfl,runCount,stream,rfl,?_,?_⟩
    · rw [compiled]; exact fun _ => rfl
    · rw [compiled]; exact readRuns

#print axioms decode_v1
#print axioms decode_v2
#print axioms length1
#print axioms length2
end StarkGen.Bytecode.Payment
