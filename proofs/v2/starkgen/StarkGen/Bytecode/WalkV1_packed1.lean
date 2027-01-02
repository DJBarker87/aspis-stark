import StarkGen.Bytecode.WalkV1_packed0
import StarkGen.Bytecode.WalkCertificate

-- Checked by payment_walk.py against the hints and PaymentData.
namespace StarkGen.Bytecode.Payment.W1
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

def op27 : Instr := .add 183 175 182
def hint27 : Cert.Hint := ⟨183, [[1, 1, 1, 1, 1, 1, 1, 1, 1, 1]], true⟩
def s27 := Cert.save (Cert.next payment_description s26 op27) hint27
theorem check27 : Cert.Covers payment_description s26 [op27] s27 :=
  Cert.certify payment_description s26 op27 hint27 (Eq.refl true)

def op28 : Instr := .sum 184 [175, 177, 176]
def hint28 : Cert.Hint := ⟨184, [[1, 1, 1, 1, 1, 1, 1, 1, 1, 1]], true⟩
def s28 := Cert.save (Cert.next payment_description s27 op28) hint28
theorem check28 : Cert.Covers payment_description s27 [op28] s28 :=
  Cert.certify payment_description s27 op28 hint28 (Eq.refl true)

def op29 : Instr := .sum 185 [80, 109, 169]
def hint29 : Cert.Hint := ⟨185, [[1, 1, 1, 1, 1, 1, 0, 0, 0, 0]], true⟩
def s29 := Cert.save (Cert.next payment_description s28 op29) hint29
theorem check29 : Cert.Covers payment_description s28 [op29] s29 :=
  Cert.certify payment_description s28 op29 hint29 (Eq.refl true)

def op30 : Instr := .linc 186 [(82, .const 1095958537),
  (185, .const 1095958531),
  (104, .const 1095958530)]
def hint30 : Cert.Hint := ⟨186, [[1, 1, 1, 1, 1, 1, 0, 0, 0, 0]], true⟩
def s30 := Cert.save (Cert.next payment_description s29 op30) hint30
theorem check30 : Cert.Covers payment_description s29 [op30] s30 :=
  Cert.certify payment_description s29 op30 hint30 (Eq.refl true)

def op31 : Instr := .linc 187 [(82, .const 10),
  (185, .const 22),
  (104, .const 20)]
def hint31 : Cert.Hint := ⟨187, [[1, 1, 1, 1, 1, 1, 0, 0, 0, 0]], true⟩
def s31 := Cert.save (Cert.next payment_description s30 op31) hint31
theorem check31 : Cert.Covers payment_description s30 [op31] s31 :=
  Cert.certify payment_description s30 op31 hint31 (Eq.refl true)

def op32 : Instr := .mul 188 143 186
def hint32 : Cert.Hint := ⟨188, [[1, 1, 1, 1, 1, 1, 1, 1, 1, 1]], true⟩
def s32 := Cert.save (Cert.next payment_description s31 op32) hint32
theorem check32 : Cert.Covers payment_description s31 [op32] s32 :=
  Cert.certify payment_description s31 op32 hint32 (Eq.refl true)

def op33 : Instr := .mul 189 143 187
def hint33 : Cert.Hint := ⟨189, [[1, 1, 1, 1, 1, 1, 1, 1, 1, 1]], true⟩
def s33 := Cert.save (Cert.next payment_description s32 op33) hint33
theorem check33 : Cert.Covers payment_description s32 [op33] s33 :=
  Cert.certify payment_description s32 op33 hint33 (Eq.refl true)

def op34 : Instr := .fma 190 178 24 181
def hint34 : Cert.Hint := ⟨190, [[2, 2, 2, 2, 2, 2, 2, 2, 2, 2]], true⟩
def s34 := Cert.save (Cert.next payment_description s33 op34) hint34
theorem check34 : Cert.Covers payment_description s33 [op34] s34 :=
  Cert.certify payment_description s33 op34 hint34 (Eq.refl true)

def op35 : Instr := .linc 191 [(177, .const 1095962629),
  (180, .const 1),
  (176, .const 1095962631)]
def hint35 : Cert.Hint := ⟨191, [[1, 1, 1, 1, 1, 1, 1, 1, 1, 1]], true⟩
def s35 := Cert.save (Cert.next payment_description s34 op35) hint35
theorem check35 : Cert.Covers payment_description s34 [op35] s35 :=
  Cert.certify payment_description s34 op35 hint35 (Eq.refl true)

def op36 : Instr := .pma 192 0 184 2 3 4 5
def hint36 : Cert.Hint := ⟨192, [[2, 2, 2, 2, 2, 2, 2, 2, 2, 2]], true⟩
def s36 := Cert.save (Cert.next payment_description s35 op36) hint36
theorem check36 : Cert.Covers payment_description s35 [op36] s36 :=
  Cert.certify payment_description s35 op36 hint36 (Eq.refl true)

def op37 : Instr := .pma 193 0 184 6 7 8 9
def hint37 : Cert.Hint := ⟨193, [[2, 2, 2, 2, 2, 2, 2, 2, 2, 2]], true⟩
def s37 := Cert.save (Cert.next payment_description s36 op37) hint37
theorem check37 : Cert.Covers payment_description s36 [op37] s37 :=
  Cert.certify payment_description s36 op37 hint37 (Eq.refl true)

def op38 : Instr := .pma 194 0 184 10 11 0 0
def hint38 : Cert.Hint := ⟨194, [[2, 2, 2, 2, 2, 2, 2, 2, 2, 2]], true⟩
def s38 := Cert.save (Cert.next payment_description s37 op38) hint38
theorem check38 : Cert.Covers payment_description s37 [op38] s38 :=
  Cert.certify payment_description s37 op38 hint38 (Eq.refl true)

def op39 : Instr := .pma 195 194 183 0 0 12 13
def hint39 : Cert.Hint := ⟨195, [[2, 2, 2, 2, 2, 2, 2, 2, 2, 2]], true⟩
def s39 := Cert.save (Cert.next payment_description s38 op39) hint39
theorem check39 : Cert.Covers payment_description s38 [op39] s39 :=
  Cert.certify payment_description s38 op39 hint39 (Eq.refl true)

def op40 : Instr := .pma 196 0 183 14 15 16 17
def hint40 : Cert.Hint := ⟨196, [[2, 2, 2, 2, 2, 2, 2, 2, 2, 2]], true⟩
def s40 := Cert.save (Cert.next payment_description s39 op40) hint40
theorem check40 : Cert.Covers payment_description s39 [op40] s40 :=
  Cert.certify payment_description s39 op40 hint40 (Eq.refl true)

def op41 : Instr := .pack4 197 0 0 188 189
def hint41 : Cert.Hint := ⟨197, [[1, 1, 1, 1, 1, 1, 1, 1, 1, 1]], true⟩
def s41 := Cert.save (Cert.next payment_description s40 op41) hint41
theorem check41 : Cert.Covers payment_description s40 [op41] s41 :=
  Cert.certify payment_description s40 op41 hint41 (Eq.refl true)

def op42 : Instr := .sub 198 196 197
def hint42 : Cert.Hint := ⟨198, [[2, 2, 2, 2, 2, 2, 2, 2, 2, 2]], true⟩
def s42 := Cert.save (Cert.next payment_description s41 op42) hint42
theorem check42 : Cert.Covers payment_description s41 [op42] s42 :=
  Cert.certify payment_description s41 op42 hint42 (Eq.refl true)

theorem block3 : Cert.Covers payment_description s26 packed1 s42 :=
  (Cert.join (Cert.join (Cert.join (Cert.join check27 check28) (Cert.join check29 check30)) (Cert.join (Cert.join check31 check32) (Cert.join check33 check34))) (Cert.join (Cert.join (Cert.join check35 check36) (Cert.join check37 check38)) (Cert.join (Cert.join check39 check40) (Cert.join check41 check42))))
end StarkGen.Bytecode.Payment.W1
