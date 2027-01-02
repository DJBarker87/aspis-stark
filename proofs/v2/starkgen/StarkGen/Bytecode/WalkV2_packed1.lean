import StarkGen.Bytecode.WalkV2_packed0
import StarkGen.Bytecode.WalkCertificate

-- Checked by payment_walk.py against the hints and PaymentData.
namespace StarkGen.Bytecode.Payment.W2
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

def op26 : Instr := promote (.add 183 175 182)
def hint26 : Cert.Hint := ⟨183, [[1, 1, 1, 1, 1, 1, 1, 1, 1, 1]], true⟩
def s26 := Cert.save (Cert.next paymentV2 s25 op26) hint26
theorem check26 : Cert.Covers paymentV2 s25 [op26] s26 :=
  Cert.certify paymentV2 s25 op26 hint26 (Eq.refl true)

def op27 : Instr := promote (.sum 184 [175, 177, 176])
def hint27 : Cert.Hint := ⟨184, [[1, 1, 1, 1, 1, 1, 1, 1, 1, 1]], true⟩
def s27 := Cert.save (Cert.next paymentV2 s26 op27) hint27
theorem check27 : Cert.Covers paymentV2 s26 [op27] s27 :=
  Cert.certify paymentV2 s26 op27 hint27 (Eq.refl true)

def op28 : Instr := promote (.sum 185 [80, 109, 169])
def hint28 : Cert.Hint := ⟨185, [[1, 1, 1, 1, 1, 1, 0, 0, 0, 0]], true⟩
def s28 := Cert.save (Cert.next paymentV2 s27 op28) hint28
theorem check28 : Cert.Covers paymentV2 s27 [op28] s28 :=
  Cert.certify paymentV2 s27 op28 hint28 (Eq.refl true)

def op29 : Instr := promote (.linc 186 [(82, .const 1095958537),
  (185, .const 1095958531),
  (104, .const 1095958530)])
def hint29 : Cert.Hint := ⟨186, [[1, 1, 1, 1, 1, 1, 0, 0, 0, 0]], true⟩
def s29 := Cert.save (Cert.next paymentV2 s28 op29) hint29
theorem check29 : Cert.Covers paymentV2 s28 [op29] s29 :=
  Cert.certify paymentV2 s28 op29 hint29 (Eq.refl true)

def op30 : Instr := promote (.linc 187 [(82, .const 10),
  (185, .const 22),
  (104, .const 20)])
def hint30 : Cert.Hint := ⟨187, [[1, 1, 1, 1, 1, 1, 0, 0, 0, 0]], true⟩
def s30 := Cert.save (Cert.next paymentV2 s29 op30) hint30
theorem check30 : Cert.Covers paymentV2 s29 [op30] s30 :=
  Cert.certify paymentV2 s29 op30 hint30 (Eq.refl true)

def op31 : Instr := promote (.mul 188 143 186)
def hint31 : Cert.Hint := ⟨188, [[1, 1, 1, 1, 1, 1, 1, 1, 1, 1]], true⟩
def s31 := Cert.save (Cert.next paymentV2 s30 op31) hint31
theorem check31 : Cert.Covers paymentV2 s30 [op31] s31 :=
  Cert.certify paymentV2 s30 op31 hint31 (Eq.refl true)

def op32 : Instr := promote (.mul 189 143 187)
def hint32 : Cert.Hint := ⟨189, [[1, 1, 1, 1, 1, 1, 1, 1, 1, 1]], true⟩
def s32 := Cert.save (Cert.next paymentV2 s31 op32) hint32
theorem check32 : Cert.Covers paymentV2 s31 [op32] s32 :=
  Cert.certify paymentV2 s31 op32 hint32 (Eq.refl true)

def op33 : Instr := promote (.fma 190 178 24 181)
def hint33 : Cert.Hint := ⟨190, [[2, 2, 2, 2, 2, 2, 2, 2, 2, 2]], true⟩
def s33 := Cert.save (Cert.next paymentV2 s32 op33) hint33
theorem check33 : Cert.Covers paymentV2 s32 [op33] s33 :=
  Cert.certify paymentV2 s32 op33 hint33 (Eq.refl true)

def op34 : Instr := promote (.linc 191 [(177, .const 1095962629),
  (180, .const 1),
  (176, .const 1095962631)])
def hint34 : Cert.Hint := ⟨191, [[1, 1, 1, 1, 1, 1, 1, 1, 1, 1]], true⟩
def s34 := Cert.save (Cert.next paymentV2 s33 op34) hint34
theorem check34 : Cert.Covers paymentV2 s33 [op34] s34 :=
  Cert.certify paymentV2 s33 op34 hint34 (Eq.refl true)

def op35 : Instr := promote (.pma 192 0 184 2 3 4 5)
def hint35 : Cert.Hint := ⟨192, [[2, 2, 2, 2, 2, 2, 2, 2, 2, 2]], true⟩
def s35 := Cert.save (Cert.next paymentV2 s34 op35) hint35
theorem check35 : Cert.Covers paymentV2 s34 [op35] s35 :=
  Cert.certify paymentV2 s34 op35 hint35 (Eq.refl true)

def op36 : Instr := promote (.pma 193 0 184 6 7 8 9)
def hint36 : Cert.Hint := ⟨193, [[2, 2, 2, 2, 2, 2, 2, 2, 2, 2]], true⟩
def s36 := Cert.save (Cert.next paymentV2 s35 op36) hint36
theorem check36 : Cert.Covers paymentV2 s35 [op36] s36 :=
  Cert.certify paymentV2 s35 op36 hint36 (Eq.refl true)

def op37 : Instr := promote (.pma 194 0 184 10 11 0 0)
def hint37 : Cert.Hint := ⟨194, [[2, 2, 2, 2, 2, 2, 2, 2, 2, 2]], true⟩
def s37 := Cert.save (Cert.next paymentV2 s36 op37) hint37
theorem check37 : Cert.Covers paymentV2 s36 [op37] s37 :=
  Cert.certify paymentV2 s36 op37 hint37 (Eq.refl true)

def op38 : Instr := promote (.pma 195 194 183 0 0 12 13)
def hint38 : Cert.Hint := ⟨195, [[2, 2, 2, 2, 2, 2, 2, 2, 2, 2]], true⟩
def s38 := Cert.save (Cert.next paymentV2 s37 op38) hint38
theorem check38 : Cert.Covers paymentV2 s37 [op38] s38 :=
  Cert.certify paymentV2 s37 op38 hint38 (Eq.refl true)

def op39 : Instr := promote (.pma 196 0 183 14 15 16 17)
def hint39 : Cert.Hint := ⟨196, [[2, 2, 2, 2, 2, 2, 2, 2, 2, 2]], true⟩
def s39 := Cert.save (Cert.next paymentV2 s38 op39) hint39
theorem check39 : Cert.Covers paymentV2 s38 [op39] s39 :=
  Cert.certify paymentV2 s38 op39 hint39 (Eq.refl true)

def op40 : Instr := promote (.pack4 197 0 0 188 189)
def hint40 : Cert.Hint := ⟨197, [[1, 1, 1, 1, 1, 1, 1, 1, 1, 1]], true⟩
def s40 := Cert.save (Cert.next paymentV2 s39 op40) hint40
theorem check40 : Cert.Covers paymentV2 s39 [op40] s40 :=
  Cert.certify paymentV2 s39 op40 hint40 (Eq.refl true)

def op41 : Instr := promote (.sub 198 196 197)
def hint41 : Cert.Hint := ⟨198, [[2, 2, 2, 2, 2, 2, 2, 2, 2, 2]], true⟩
def s41 := Cert.save (Cert.next paymentV2 s40 op41) hint41
theorem check41 : Cert.Covers paymentV2 s40 [op41] s41 :=
  Cert.certify paymentV2 s40 op41 hint41 (Eq.refl true)

theorem block3 : Cert.Covers paymentV2 s25 (upgrade packed1) s41 :=
  (Cert.join (Cert.join (Cert.join (Cert.join check26 check27) (Cert.join check28 check29)) (Cert.join (Cert.join check30 check31) (Cert.join check32 check33))) (Cert.join (Cert.join (Cert.join check34 check35) (Cert.join check36 check37)) (Cert.join (Cert.join check38 check39) (Cert.join check40 check41))))
end StarkGen.Bytecode.Payment.W2
