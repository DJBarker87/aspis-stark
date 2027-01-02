import StarkGen.Bytecode.PaymentData
import StarkGen.Bytecode.Schedule

namespace StarkGen.Bytecode.Payment

/-- The seven scalar products fit the LANES accumulator. The only eliminated
selection has one reader, the third summand of register 203. -/
def promote : Instr → Instr
  | .linc t xs => .lanes t (xs.map fun q => (q.1,q.2,.always))
  | .sum 203 _ => .lanes 203 [(81,.const 1,.always),(110,.const 1,.always),(107,.const 1,.ifOne 0)]
  | i => i

def upgrade (xs : List Instr) : List Instr :=
  (xs.filter (fun | .sel 173 .. => false | _ => true)).map promote

def packedV2 := upgrade packed
def paymentV2 : Description :=
  { payment_description with
    code := loads ++ poseidon ++ packedV2 ++ lookup ++ emit ++ tail,
    version := 2, lanesOk := true, runs := true, schedule := [compileRuns table] }

end StarkGen.Bytecode.Payment
