import StarkGen.Bytecode.PaymentRegistered
import StarkGen.Bytecode.PaymentDecode

namespace StarkGen.Bytecode.Payment
set_option maxRecDepth 8192

/-- The tags immediately before LOGUP in the certified instruction walks.
The column numbers are zero based. Opening zero is the identity in both
frozen descriptions. -/
def helperSources (d : Description) (s : Cert.State) : Prop :=
  d.openingAt 0 = .identity ∧ s.t.tag 77 = .col 27 0 ∧ s.t.tag 78 = .col 28 0

theorem frozen_s9_v1 :
    Wire.Decodes bytes1 payment_description ∧
    helperSources payment_description W1.s254 ∧ s9 payment_description = true :=
  ⟨decode_v1, ⟨rfl, rfl, rfl⟩, scope_v1.2.1⟩

theorem frozen_s9_v2 :
    Wire.Decodes bytes2 paymentV2 ∧
    helperSources paymentV2 W2.s253 ∧ s9 paymentV2 = true :=
  ⟨decode_v2, ⟨rfl, rfl, rfl⟩, scope_v2.2.1⟩

#print axioms frozen_s9_v1
#print axioms frozen_s9_v2
end StarkGen.Bytecode.Payment
