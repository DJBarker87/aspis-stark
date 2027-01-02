import StarkGen.Bytecode.WalkV2_packed14
import StarkGen.Bytecode.WalkCertificate

-- Checked by payment_walk.py against the hints and PaymentData.
namespace StarkGen.Bytecode.Payment.W2
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

def op250 : Instr := promote (.pack4 437 0 0 426 436)
def hint250 : Cert.Hint := ⟨437, [[2, 2, 2, 2, 2, 2, 2, 2, 2, 2]], true⟩
def s250 := Cert.save (Cert.next paymentV2 s249 op250) hint250
theorem check250 : Cert.Covers paymentV2 s249 [op250] s250 :=
  Cert.certify paymentV2 s249 op250 hint250 (Eq.refl true)

def op251 : Instr := promote (.add 438 422 437)
def hint251 : Cert.Hint := ⟨438, [[2, 2, 2, 2, 2, 2, 2, 2, 2, 2]], true⟩
def s251 := Cert.save (Cert.next paymentV2 s250 op251) hint251
theorem check251 : Cert.Covers paymentV2 s250 [op251] s251 :=
  Cert.certify paymentV2 s250 op251 hint251 (Eq.refl true)

theorem block17 : Cert.Covers paymentV2 s249 (upgrade packed15) s251 :=
  (Cert.join check250 check251)
end StarkGen.Bytecode.Payment.W2
