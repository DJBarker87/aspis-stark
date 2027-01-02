import StarkGen.Bytecode.DeclaredLayout
import StarkGen.Bytecode.PaymentRegistered

namespace StarkGen.Bytecode.Payment
open Declared

/-- declared_payment(false). For each coefficient j, permute its five
base-four digits by [3,4,2,0,1] and complement ACTIVE_ROW_MASKS_24 at
the resulting row. Sort the distinct 16-bit words and number from zero. -/
def compact : Layout where
  words := [16383,16449,32767,32768,33024,49151,49152,49153,49217,49280,57344,65535]
  groups := [3,8,9,1,2,0,0,5,2,0,0,0,11,11,11,11,
             11,11,11,2,2,0,0,5,2,0,0,0,11,11,11,2,
             11,11,11,11,2,0,0,0,2,0,0,5,6,10,6,6,
             4,9,6,7,2,0,0,5,2,0,0,5,11,11,11,11]
  positions := .pairs [⟨4,2,8⟩,⟨60,2,2⟩]

theorem compact_blocks :
    blocksOf [⟨4,2,8⟩,⟨60,2,2⟩] = [4,6,8,10,12,14,16,18,60,62] := rfl

set_option maxRecDepth 4096 in
theorem compact_registered : Accepted paymentV2 compact :=
  ⟨registered_v2, scope_v2, rfl, by decide, by decide⟩

#print axioms compact_blocks
#print axioms compact_registered
end StarkGen.Bytecode.Payment
