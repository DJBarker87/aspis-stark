import StarkGen.Bytecode.WalkV1_packed2
import StarkGen.Bytecode.WalkCertificate

-- Checked by payment_walk.py against the hints and PaymentData.
namespace StarkGen.Bytecode.Payment.W1
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

def op59 : Instr := .mul 215 155 210
def hint59 : Cert.Hint := ⟨215, [[1, 1, 1, 1, 1, 1, 1, 1, 1, 1]], true⟩
def s59 := Cert.save (Cert.next payment_description s58 op59) hint59
theorem check59 : Cert.Covers payment_description s58 [op59] s59 :=
  Cert.certify payment_description s58 op59 hint59 (Eq.refl true)

def op60 : Instr := .linc 216 [(108, .const 1095958535),
  (172, .const 1095958536)]
def hint60 : Cert.Hint := ⟨216, [[1, 1, 1, 1, 1, 1, 0, 0, 0, 0]], true⟩
def s60 := Cert.save (Cert.next payment_description s59 op60) hint60
theorem check60 : Cert.Covers payment_description s59 [op60] s60 :=
  Cert.certify payment_description s59 op60 hint60 (Eq.refl true)

def op61 : Instr := .mul 217 155 216
def hint61 : Cert.Hint := ⟨217, [[1, 1, 1, 1, 1, 1, 1, 1, 1, 1]], true⟩
def s61 := Cert.save (Cert.next payment_description s60 op61) hint61
theorem check61 : Cert.Covers payment_description s60 [op61] s61 :=
  Cert.certify payment_description s60 op61 hint61 (Eq.refl true)

def op62 : Instr := .pma 218 0 211 2 3 4 5
def hint62 : Cert.Hint := ⟨218, [[2, 2, 2, 2, 2, 2, 2, 2, 2, 2]], true⟩
def s62 := Cert.save (Cert.next payment_description s61 op62) hint62
theorem check62 : Cert.Covers payment_description s61 [op62] s62 :=
  Cert.certify payment_description s61 op62 hint62 (Eq.refl true)

def op63 : Instr := .sub 219 218 217
def hint63 : Cert.Hint := ⟨219, [[2, 2, 2, 2, 2, 2, 2, 2, 2, 2]], true⟩
def s63 := Cert.save (Cert.next payment_description s62 op63) hint63
theorem check63 : Cert.Covers payment_description s62 [op63] s63 :=
  Cert.certify payment_description s62 op63 hint63 (Eq.refl true)

def op64 : Instr := .pma 220 0 211 6 7 0 0
def hint64 : Cert.Hint := ⟨220, [[2, 2, 2, 2, 2, 2, 2, 2, 2, 2]], true⟩
def s64 := Cert.save (Cert.next payment_description s63 op64) hint64
theorem check64 : Cert.Covers payment_description s63 [op64] s64 :=
  Cert.certify payment_description s63 op64 hint64 (Eq.refl true)

def op65 : Instr := .pma 221 220 212 0 0 8 9
def hint65 : Cert.Hint := ⟨221, [[2, 2, 2, 2, 2, 2, 2, 2, 2, 2]], true⟩
def s65 := Cert.save (Cert.next payment_description s64 op65) hint65
theorem check65 : Cert.Covers payment_description s64 [op65] s65 :=
  Cert.certify payment_description s64 op65 hint65 (Eq.refl true)

def op66 : Instr := .pma 222 0 213 10 11 0 0
def hint66 : Cert.Hint := ⟨222, [[2, 2, 2, 2, 2, 2, 2, 2, 2, 2]], true⟩
def s66 := Cert.save (Cert.next payment_description s65 op66) hint66
theorem check66 : Cert.Covers payment_description s65 [op66] s66 :=
  Cert.certify payment_description s65 op66 hint66 (Eq.refl true)

def op67 : Instr := .pma 223 222 214 0 0 12 13
def hint67 : Cert.Hint := ⟨223, [[2, 2, 2, 2, 2, 2, 2, 2, 2, 2]], true⟩
def s67 := Cert.save (Cert.next payment_description s66 op67) hint67
theorem check67 : Cert.Covers payment_description s66 [op67] s67 :=
  Cert.certify payment_description s66 op67 hint67 (Eq.refl true)

def op68 : Instr := .pma 224 0 214 14 15 0 0
def hint68 : Cert.Hint := ⟨224, [[2, 2, 2, 2, 2, 2, 2, 2, 2, 2]], true⟩
def s68 := Cert.save (Cert.next payment_description s67 op68) hint68
theorem check68 : Cert.Covers payment_description s67 [op68] s68 :=
  Cert.certify payment_description s67 op68 hint68 (Eq.refl true)

def op69 : Instr := .pma 225 224 215 0 0 16 17
def hint69 : Cert.Hint := ⟨225, [[2, 2, 2, 2, 2, 2, 2, 2, 2, 2]], true⟩
def s69 := Cert.save (Cert.next payment_description s68 op69) hint69
theorem check69 : Cert.Covers payment_description s68 [op69] s69 :=
  Cert.certify payment_description s68 op69 hint69 (Eq.refl true)

def op70 : Instr := .pma 226 0 215 18 19 20 21
def hint70 : Cert.Hint := ⟨226, [[2, 2, 2, 2, 2, 2, 2, 2, 2, 2]], true⟩
def s70 := Cert.save (Cert.next payment_description s69 op70) hint70
theorem check70 : Cert.Covers payment_description s69 [op70] s70 :=
  Cert.certify payment_description s69 op70 hint70 (Eq.refl true)

def op71 : Instr := .pma 227 0 215 22 23 24 25
def hint71 : Cert.Hint := ⟨227, [[2, 2, 2, 2, 2, 2, 2, 2, 2, 2]], true⟩
def s71 := Cert.save (Cert.next payment_description s70 op71) hint71
theorem check71 : Cert.Covers payment_description s70 [op71] s71 :=
  Cert.certify payment_description s70 op71 hint71 (Eq.refl true)

def op72 : Instr := .sum 228 [136, 137, 138, 139, 140, 141]
def hint72 : Cert.Hint := ⟨228, [[1, 1, 1, 1, 1, 1, 0, 0, 0, 0]], true⟩
def s72 := Cert.save (Cert.next payment_description s71 op72) hint72
theorem check72 : Cert.Covers payment_description s71 [op72] s72 :=
  Cert.certify payment_description s71 op72 hint72 (Eq.refl true)

def op73 : Instr := .sum 229 [144, 148, 152, 156]
def hint73 : Cert.Hint := ⟨229, [[0, 0, 0, 0, 0, 0, 1, 1, 1, 1]], true⟩
def s73 := Cert.save (Cert.next payment_description s72 op73) hint73
theorem check73 : Cert.Covers payment_description s72 [op73] s73 :=
  Cert.certify payment_description s72 op73 hint73 (Eq.refl true)

def op74 : Instr := .mul 230 228 229
def hint74 : Cert.Hint := ⟨230, [[1, 1, 1, 1, 1, 1, 1, 1, 1, 1]], true⟩
def s74 := Cert.save (Cert.next payment_description s73 op74) hint74
theorem check74 : Cert.Covers payment_description s73 [op74] s74 :=
  Cert.certify payment_description s73 op74 hint74 (Eq.refl true)

theorem block5 : Cert.Covers payment_description s58 packed3 s74 :=
  (Cert.join (Cert.join (Cert.join (Cert.join check59 check60) (Cert.join check61 check62)) (Cert.join (Cert.join check63 check64) (Cert.join check65 check66))) (Cert.join (Cert.join (Cert.join check67 check68) (Cert.join check69 check70)) (Cert.join (Cert.join check71 check72) (Cert.join check73 check74))))
end StarkGen.Bytecode.Payment.W1
