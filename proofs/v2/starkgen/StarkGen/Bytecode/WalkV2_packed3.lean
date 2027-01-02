import StarkGen.Bytecode.WalkV2_packed2
import StarkGen.Bytecode.WalkCertificate

-- Checked by payment_walk.py against the hints and PaymentData.
namespace StarkGen.Bytecode.Payment.W2
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

def op58 : Instr := promote (.mul 215 155 210)
def hint58 : Cert.Hint := ⟨215, [[1, 1, 1, 1, 1, 1, 1, 1, 1, 1]], true⟩
def s58 := Cert.save (Cert.next paymentV2 s57 op58) hint58
theorem check58 : Cert.Covers paymentV2 s57 [op58] s58 :=
  Cert.certify paymentV2 s57 op58 hint58 (Eq.refl true)

def op59 : Instr := promote (.linc 216 [(108, .const 1095958535),
  (172, .const 1095958536)])
def hint59 : Cert.Hint := ⟨216, [[1, 1, 1, 1, 1, 1, 0, 0, 0, 0]], true⟩
def s59 := Cert.save (Cert.next paymentV2 s58 op59) hint59
theorem check59 : Cert.Covers paymentV2 s58 [op59] s59 :=
  Cert.certify paymentV2 s58 op59 hint59 (Eq.refl true)

def op60 : Instr := promote (.mul 217 155 216)
def hint60 : Cert.Hint := ⟨217, [[1, 1, 1, 1, 1, 1, 1, 1, 1, 1]], true⟩
def s60 := Cert.save (Cert.next paymentV2 s59 op60) hint60
theorem check60 : Cert.Covers paymentV2 s59 [op60] s60 :=
  Cert.certify paymentV2 s59 op60 hint60 (Eq.refl true)

def op61 : Instr := promote (.pma 218 0 211 2 3 4 5)
def hint61 : Cert.Hint := ⟨218, [[2, 2, 2, 2, 2, 2, 2, 2, 2, 2]], true⟩
def s61 := Cert.save (Cert.next paymentV2 s60 op61) hint61
theorem check61 : Cert.Covers paymentV2 s60 [op61] s61 :=
  Cert.certify paymentV2 s60 op61 hint61 (Eq.refl true)

def op62 : Instr := promote (.sub 219 218 217)
def hint62 : Cert.Hint := ⟨219, [[2, 2, 2, 2, 2, 2, 2, 2, 2, 2]], true⟩
def s62 := Cert.save (Cert.next paymentV2 s61 op62) hint62
theorem check62 : Cert.Covers paymentV2 s61 [op62] s62 :=
  Cert.certify paymentV2 s61 op62 hint62 (Eq.refl true)

def op63 : Instr := promote (.pma 220 0 211 6 7 0 0)
def hint63 : Cert.Hint := ⟨220, [[2, 2, 2, 2, 2, 2, 2, 2, 2, 2]], true⟩
def s63 := Cert.save (Cert.next paymentV2 s62 op63) hint63
theorem check63 : Cert.Covers paymentV2 s62 [op63] s63 :=
  Cert.certify paymentV2 s62 op63 hint63 (Eq.refl true)

def op64 : Instr := promote (.pma 221 220 212 0 0 8 9)
def hint64 : Cert.Hint := ⟨221, [[2, 2, 2, 2, 2, 2, 2, 2, 2, 2]], true⟩
def s64 := Cert.save (Cert.next paymentV2 s63 op64) hint64
theorem check64 : Cert.Covers paymentV2 s63 [op64] s64 :=
  Cert.certify paymentV2 s63 op64 hint64 (Eq.refl true)

def op65 : Instr := promote (.pma 222 0 213 10 11 0 0)
def hint65 : Cert.Hint := ⟨222, [[2, 2, 2, 2, 2, 2, 2, 2, 2, 2]], true⟩
def s65 := Cert.save (Cert.next paymentV2 s64 op65) hint65
theorem check65 : Cert.Covers paymentV2 s64 [op65] s65 :=
  Cert.certify paymentV2 s64 op65 hint65 (Eq.refl true)

def op66 : Instr := promote (.pma 223 222 214 0 0 12 13)
def hint66 : Cert.Hint := ⟨223, [[2, 2, 2, 2, 2, 2, 2, 2, 2, 2]], true⟩
def s66 := Cert.save (Cert.next paymentV2 s65 op66) hint66
theorem check66 : Cert.Covers paymentV2 s65 [op66] s66 :=
  Cert.certify paymentV2 s65 op66 hint66 (Eq.refl true)

def op67 : Instr := promote (.pma 224 0 214 14 15 0 0)
def hint67 : Cert.Hint := ⟨224, [[2, 2, 2, 2, 2, 2, 2, 2, 2, 2]], true⟩
def s67 := Cert.save (Cert.next paymentV2 s66 op67) hint67
theorem check67 : Cert.Covers paymentV2 s66 [op67] s67 :=
  Cert.certify paymentV2 s66 op67 hint67 (Eq.refl true)

def op68 : Instr := promote (.pma 225 224 215 0 0 16 17)
def hint68 : Cert.Hint := ⟨225, [[2, 2, 2, 2, 2, 2, 2, 2, 2, 2]], true⟩
def s68 := Cert.save (Cert.next paymentV2 s67 op68) hint68
theorem check68 : Cert.Covers paymentV2 s67 [op68] s68 :=
  Cert.certify paymentV2 s67 op68 hint68 (Eq.refl true)

def op69 : Instr := promote (.pma 226 0 215 18 19 20 21)
def hint69 : Cert.Hint := ⟨226, [[2, 2, 2, 2, 2, 2, 2, 2, 2, 2]], true⟩
def s69 := Cert.save (Cert.next paymentV2 s68 op69) hint69
theorem check69 : Cert.Covers paymentV2 s68 [op69] s69 :=
  Cert.certify paymentV2 s68 op69 hint69 (Eq.refl true)

def op70 : Instr := promote (.pma 227 0 215 22 23 24 25)
def hint70 : Cert.Hint := ⟨227, [[2, 2, 2, 2, 2, 2, 2, 2, 2, 2]], true⟩
def s70 := Cert.save (Cert.next paymentV2 s69 op70) hint70
theorem check70 : Cert.Covers paymentV2 s69 [op70] s70 :=
  Cert.certify paymentV2 s69 op70 hint70 (Eq.refl true)

def op71 : Instr := promote (.sum 228 [136, 137, 138, 139, 140, 141])
def hint71 : Cert.Hint := ⟨228, [[1, 1, 1, 1, 1, 1, 0, 0, 0, 0]], true⟩
def s71 := Cert.save (Cert.next paymentV2 s70 op71) hint71
theorem check71 : Cert.Covers paymentV2 s70 [op71] s71 :=
  Cert.certify paymentV2 s70 op71 hint71 (Eq.refl true)

def op72 : Instr := promote (.sum 229 [144, 148, 152, 156])
def hint72 : Cert.Hint := ⟨229, [[0, 0, 0, 0, 0, 0, 1, 1, 1, 1]], true⟩
def s72 := Cert.save (Cert.next paymentV2 s71 op72) hint72
theorem check72 : Cert.Covers paymentV2 s71 [op72] s72 :=
  Cert.certify paymentV2 s71 op72 hint72 (Eq.refl true)

def op73 : Instr := promote (.mul 230 228 229)
def hint73 : Cert.Hint := ⟨230, [[1, 1, 1, 1, 1, 1, 1, 1, 1, 1]], true⟩
def s73 := Cert.save (Cert.next paymentV2 s72 op73) hint73
theorem check73 : Cert.Covers paymentV2 s72 [op73] s73 :=
  Cert.certify paymentV2 s72 op73 hint73 (Eq.refl true)

theorem block5 : Cert.Covers paymentV2 s57 (upgrade packed3) s73 :=
  (Cert.join (Cert.join (Cert.join (Cert.join check58 check59) (Cert.join check60 check61)) (Cert.join (Cert.join check62 check63) (Cert.join check64 check65))) (Cert.join (Cert.join (Cert.join check66 check67) (Cert.join check68 check69)) (Cert.join (Cert.join check70 check71) (Cert.join check72 check73))))
end StarkGen.Bytecode.Payment.W2
