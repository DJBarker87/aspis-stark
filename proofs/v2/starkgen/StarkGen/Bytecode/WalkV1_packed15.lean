import StarkGen.Bytecode.WalkV1_packed14
import StarkGen.Bytecode.WalkCertificate

-- Checked by payment_walk.py against the hints and PaymentData.
namespace StarkGen.Bytecode.Payment.W1
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

def op251 : Instr := .pack4 437 0 0 426 436
def hint251 : Cert.Hint := ⟨437, [[2, 2, 2, 2, 2, 2, 2, 2, 2, 2]], true⟩
def s251 := Cert.save (Cert.next payment_description s250 op251) hint251
theorem check251 : Cert.Covers payment_description s250 [op251] s251 :=
  Cert.certify payment_description s250 op251 hint251 (Eq.refl true)

def op252 : Instr := .add 438 422 437
def hint252 : Cert.Hint := ⟨438, [[2, 2, 2, 2, 2, 2, 2, 2, 2, 2]], true⟩
def s252 := Cert.save (Cert.next payment_description s251 op252) hint252
theorem check252 : Cert.Covers payment_description s251 [op252] s252 :=
  Cert.certify payment_description s251 op252 hint252 (Eq.refl true)

theorem block17 : Cert.Covers payment_description s250 packed15 s252 :=
  (Cert.join check251 check252)
end StarkGen.Bytecode.Payment.W1
