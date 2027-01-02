import StarkGen.Bytecode.WalkV1_loads
import StarkGen.Bytecode.WalkCertificate

-- Checked by payment_walk.py against the hints and PaymentData.
namespace StarkGen.Bytecode.Payment.W1
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

def op9 : Instr := .sum 159 [79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135]
def hint9 : Cert.Hint := ⟨159, [[1, 1, 1, 1, 1, 1, 0, 0, 0, 0]], true⟩
def s9 := Cert.save (Cert.next payment_description s8 op9) hint9
theorem check9 : Cert.Covers payment_description s8 [op9] s9 :=
  Cert.certify payment_description s8 op9 hint9 (Eq.refl true)

-- pos2 block
def op10 : Instr := .pos2 160 2 29 53 26 159 143 14
def hint10 : Cert.Hint := ⟨160, [[26, 26, 26, 26, 26, 26, 26, 26, 26, 26], [26, 26, 26, 26, 26, 26, 26, 26, 26, 26], [26, 26, 26, 26, 26, 26, 26, 26, 26, 26], [26, 26, 26, 26, 26, 26, 26, 26, 26, 26], [26, 26, 26, 26, 26, 26, 26, 26, 26, 26], [26, 26, 26, 26, 26, 26, 26, 26, 26, 26], [6, 6, 6, 6, 6, 6, 6, 6, 6, 6]], true⟩
def s10 := Cert.save (Cert.next payment_description s9 op10) hint10
theorem check10 : Cert.Covers payment_description s9 [op10] s10 :=
  Cert.certify payment_description s9 op10 hint10 (Eq.refl true)

theorem block1 : Cert.Covers payment_description s8 poseidon s10 :=
  (Cert.join check9 check10)
end StarkGen.Bytecode.Payment.W1
