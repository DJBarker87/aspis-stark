import StarkGen.Bytecode.WalkV2_packed4
import StarkGen.Bytecode.WalkCertificate

-- Checked by payment_walk.py against the hints and PaymentData.
namespace StarkGen.Bytecode.Payment.W2
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

def op90 : Instr := promote (.sub 247 40 4)
def hint90 : Cert.Hint := ⟨247, [[1, 2, 3, 4, 5, 6, 7, 8, 9, 10]], true⟩
def s90 := Cert.save (Cert.next paymentV2 s89 op90) hint90
theorem check90 : Cert.Covers paymentV2 s89 [op90] s90 :=
  Cert.certify paymentV2 s89 op90 hint90 (Eq.refl true)

def op91 : Instr := promote (.sub 248 41 5)
def hint91 : Cert.Hint := ⟨248, [[1, 2, 3, 4, 5, 6, 7, 8, 9, 10]], true⟩
def s91 := Cert.save (Cert.next paymentV2 s90 op91) hint91
theorem check91 : Cert.Covers paymentV2 s90 [op91] s91 :=
  Cert.certify paymentV2 s90 op91 hint91 (Eq.refl true)

def op92 : Instr := promote (.sub 249 42 6)
def hint92 : Cert.Hint := ⟨249, [[1, 2, 3, 4, 5, 6, 7, 8, 9, 10]], true⟩
def s92 := Cert.save (Cert.next paymentV2 s91 op92) hint92
theorem check92 : Cert.Covers paymentV2 s91 [op92] s92 :=
  Cert.certify paymentV2 s91 op92 hint92 (Eq.refl true)

def op93 : Instr := promote (.sub 250 43 7)
def hint93 : Cert.Hint := ⟨250, [[1, 2, 3, 4, 5, 6, 7, 8, 9, 10]], true⟩
def s93 := Cert.save (Cert.next paymentV2 s92 op93) hint93
theorem check93 : Cert.Covers paymentV2 s92 [op93] s93 :=
  Cert.certify paymentV2 s92 op93 hint93 (Eq.refl true)

def op94 : Instr := promote (.sub 251 44 8)
def hint94 : Cert.Hint := ⟨251, [[1, 2, 3, 4, 5, 6, 7, 8, 9, 10]], true⟩
def s94 := Cert.save (Cert.next paymentV2 s93 op94) hint94
theorem check94 : Cert.Covers paymentV2 s93 [op94] s94 :=
  Cert.certify paymentV2 s93 op94 hint94 (Eq.refl true)

def op95 : Instr := promote (.sub 252 45 9)
def hint95 : Cert.Hint := ⟨252, [[1, 2, 3, 4, 5, 6, 7, 8, 9, 10]], true⟩
def s95 := Cert.save (Cert.next paymentV2 s94 op95) hint95
theorem check95 : Cert.Covers paymentV2 s94 [op95] s95 :=
  Cert.certify paymentV2 s94 op95 hint95 (Eq.refl true)

def op96 : Instr := promote (.sub 253 46 10)
def hint96 : Cert.Hint := ⟨253, [[1, 2, 3, 4, 5, 6, 7, 8, 9, 10]], true⟩
def s96 := Cert.save (Cert.next paymentV2 s95 op96) hint96
theorem check96 : Cert.Covers paymentV2 s95 [op96] s96 :=
  Cert.certify paymentV2 s95 op96 hint96 (Eq.refl true)

def op97 : Instr := promote (.sub 254 47 11)
def hint97 : Cert.Hint := ⟨254, [[1, 2, 3, 4, 5, 6, 7, 8, 9, 10]], true⟩
def s97 := Cert.save (Cert.next paymentV2 s96 op97) hint97
theorem check97 : Cert.Covers paymentV2 s96 [op97] s97 :=
  Cert.certify paymentV2 s96 op97 hint97 (Eq.refl true)

def op98 : Instr := promote (.sub 255 48 12)
def hint98 : Cert.Hint := ⟨255, [[1, 2, 3, 4, 5, 6, 7, 8, 9, 10]], true⟩
def s98 := Cert.save (Cert.next paymentV2 s97 op98) hint98
theorem check98 : Cert.Covers paymentV2 s97 [op98] s98 :=
  Cert.certify paymentV2 s97 op98 hint98 (Eq.refl true)

def op99 : Instr := promote (.pma 256 235 232 0 236 237 238)
def hint99 : Cert.Hint := ⟨256, [[3, 4, 5, 6, 7, 8, 9, 10, 11, 12]], true⟩
def s99 := Cert.save (Cert.next paymentV2 s98 op99) hint99
theorem check99 : Cert.Covers paymentV2 s98 [op99] s99 :=
  Cert.certify paymentV2 s98 op99 hint99 (Eq.refl true)

def op100 : Instr := promote (.pma 257 221 232 239 240 241 242)
def hint100 : Cert.Hint := ⟨257, [[3, 4, 5, 6, 7, 8, 9, 10, 11, 12]], true⟩
def s100 := Cert.save (Cert.next paymentV2 s99 op100) hint100
theorem check100 : Cert.Covers paymentV2 s99 [op100] s100 :=
  Cert.certify paymentV2 s99 op100 hint100 (Eq.refl true)

def op101 : Instr := promote (.pma 258 223 232 243 244 245 0)
def hint101 : Cert.Hint := ⟨258, [[3, 4, 5, 6, 7, 8, 9, 10, 11, 12]], true⟩
def s101 := Cert.save (Cert.next paymentV2 s100 op101) hint101
theorem check101 : Cert.Covers paymentV2 s100 [op101] s101 :=
  Cert.certify paymentV2 s100 op101 hint101 (Eq.refl true)

def op102 : Instr := promote (.pma 259 258 231 0 0 0 246)
def hint102 : Cert.Hint := ⟨259, [[3, 4, 5, 6, 7, 8, 9, 10, 11, 12]], true⟩
def s102 := Cert.save (Cert.next paymentV2 s101 op102) hint102
theorem check102 : Cert.Covers paymentV2 s101 [op102] s102 :=
  Cert.certify paymentV2 s101 op102 hint102 (Eq.refl true)

def op103 : Instr := promote (.pma 260 225 231 247 248 249 250)
def hint103 : Cert.Hint := ⟨260, [[3, 4, 5, 6, 7, 8, 9, 10, 11, 12]], true⟩
def s103 := Cert.save (Cert.next paymentV2 s102 op103) hint103
theorem check103 : Cert.Covers paymentV2 s102 [op103] s103 :=
  Cert.certify paymentV2 s102 op103 hint103 (Eq.refl true)

def op104 : Instr := promote (.pma 261 226 231 251 252 253 254)
def hint104 : Cert.Hint := ⟨261, [[3, 4, 5, 6, 7, 8, 9, 10, 11, 12]], true⟩
def s104 := Cert.save (Cert.next paymentV2 s103 op104) hint104
theorem check104 : Cert.Covers paymentV2 s103 [op104] s104 :=
  Cert.certify paymentV2 s103 op104 hint104 (Eq.refl true)

def op105 : Instr := promote (.mul 262 231 255)
def hint105 : Cert.Hint := ⟨262, [[3, 4, 5, 6, 7, 8, 9, 10, 11, 12]], true⟩
def s105 := Cert.save (Cert.next paymentV2 s104 op105) hint105
theorem check105 : Cert.Covers paymentV2 s104 [op105] s105 :=
  Cert.certify paymentV2 s104 op105 hint105 (Eq.refl true)

theorem block7 : Cert.Covers paymentV2 s89 (upgrade packed5) s105 :=
  (Cert.join (Cert.join (Cert.join (Cert.join check90 check91) (Cert.join check92 check93)) (Cert.join (Cert.join check94 check95) (Cert.join check96 check97))) (Cert.join (Cert.join (Cert.join check98 check99) (Cert.join check100 check101)) (Cert.join (Cert.join check102 check103) (Cert.join check104 check105))))
end StarkGen.Bytecode.Payment.W2
