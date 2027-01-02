import StarkGen.Bytecode.PaymentV2

namespace StarkGen.Bytecode.Payment
theorem upgrade_append (a b : List Instr) : upgrade (a ++ b) = upgrade a ++ upgrade b := by
  simp only [upgrade,List.filter_append,List.map_append]
end StarkGen.Bytecode.Payment
