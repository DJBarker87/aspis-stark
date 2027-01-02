import StarkGen.Bytecode.WalkV1_packed3
import StarkGen.Bytecode.WalkCertificate

-- Checked by payment_walk.py against the hints and PaymentData.
namespace StarkGen.Bytecode.Payment.W1
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

def op75 : Instr := .mul 231 230 2
def hint75 : Cert.Hint := ⟨231, [[2, 2, 2, 2, 2, 2, 2, 2, 2, 2]], true⟩
def s75 := Cert.save (Cert.next payment_description s74 op75) hint75
theorem check75 : Cert.Covers payment_description s74 [op75] s75 :=
  Cert.certify payment_description s74 op75 hint75 (Eq.refl true)

def op76 : Instr := .sub 232 230 231
def hint76 : Cert.Hint := ⟨232, [[2, 2, 2, 2, 2, 2, 2, 2, 2, 2]], true⟩
def s76 := Cert.save (Cert.next payment_description s75 op76) hint76
theorem check76 : Cert.Covers payment_description s75 [op76] s76 :=
  Cert.certify payment_description s75 op76 hint76 (Eq.refl true)

def op77 : Instr := .mul 233 231 2
def hint77 : Cert.Hint := ⟨233, [[3, 3, 3, 3, 3, 3, 3, 3, 3, 3]], true⟩
def s77 := Cert.save (Cert.next payment_description s76 op77) hint77
theorem check77 : Cert.Covers payment_description s76 [op77] s77 :=
  Cert.certify payment_description s76 op77 hint77 (Eq.refl true)

def op78 : Instr := .sub 234 233 231
def hint78 : Cert.Hint := ⟨234, [[3, 3, 3, 3, 3, 3, 3, 3, 3, 3]], true⟩
def s78 := Cert.save (Cert.next payment_description s77 op78) hint78
theorem check78 : Cert.Covers payment_description s77 [op78] s78 :=
  Cert.certify payment_description s77 op78 hint78 (Eq.refl true)

def op79 : Instr := .add 235 219 234
def hint79 : Cert.Hint := ⟨235, [[3, 3, 3, 3, 3, 3, 3, 3, 3, 3]], true⟩
def s79 := Cert.save (Cert.next payment_description s78 op79) hint79
theorem check79 : Cert.Covers payment_description s78 [op79] s79 :=
  Cert.certify payment_description s78 op79 hint79 (Eq.refl true)

def op80 : Instr := .sub 236 29 3
def hint80 : Cert.Hint := ⟨236, [[1, 2, 3, 4, 5, 6, 7, 8, 9, 10]], true⟩
def s80 := Cert.save (Cert.next payment_description s79 op80) hint80
theorem check80 : Cert.Covers payment_description s79 [op80] s80 :=
  Cert.certify payment_description s79 op80 hint80 (Eq.refl true)

def op81 : Instr := .sub 237 30 4
def hint81 : Cert.Hint := ⟨237, [[1, 2, 3, 4, 5, 6, 7, 8, 9, 10]], true⟩
def s81 := Cert.save (Cert.next payment_description s80 op81) hint81
theorem check81 : Cert.Covers payment_description s80 [op81] s81 :=
  Cert.certify payment_description s80 op81 hint81 (Eq.refl true)

def op82 : Instr := .sub 238 31 5
def hint82 : Cert.Hint := ⟨238, [[1, 2, 3, 4, 5, 6, 7, 8, 9, 10]], true⟩
def s82 := Cert.save (Cert.next payment_description s81 op82) hint82
theorem check82 : Cert.Covers payment_description s81 [op82] s82 :=
  Cert.certify payment_description s81 op82 hint82 (Eq.refl true)

def op83 : Instr := .sub 239 32 6
def hint83 : Cert.Hint := ⟨239, [[1, 2, 3, 4, 5, 6, 7, 8, 9, 10]], true⟩
def s83 := Cert.save (Cert.next payment_description s82 op83) hint83
theorem check83 : Cert.Covers payment_description s82 [op83] s83 :=
  Cert.certify payment_description s82 op83 hint83 (Eq.refl true)

def op84 : Instr := .sub 240 33 7
def hint84 : Cert.Hint := ⟨240, [[1, 2, 3, 4, 5, 6, 7, 8, 9, 10]], true⟩
def s84 := Cert.save (Cert.next payment_description s83 op84) hint84
theorem check84 : Cert.Covers payment_description s83 [op84] s84 :=
  Cert.certify payment_description s83 op84 hint84 (Eq.refl true)

def op85 : Instr := .sub 241 34 8
def hint85 : Cert.Hint := ⟨241, [[1, 2, 3, 4, 5, 6, 7, 8, 9, 10]], true⟩
def s85 := Cert.save (Cert.next payment_description s84 op85) hint85
theorem check85 : Cert.Covers payment_description s84 [op85] s85 :=
  Cert.certify payment_description s84 op85 hint85 (Eq.refl true)

def op86 : Instr := .sub 242 35 9
def hint86 : Cert.Hint := ⟨242, [[1, 2, 3, 4, 5, 6, 7, 8, 9, 10]], true⟩
def s86 := Cert.save (Cert.next payment_description s85 op86) hint86
theorem check86 : Cert.Covers payment_description s85 [op86] s86 :=
  Cert.certify payment_description s85 op86 hint86 (Eq.refl true)

def op87 : Instr := .sub 243 36 10
def hint87 : Cert.Hint := ⟨243, [[1, 2, 3, 4, 5, 6, 7, 8, 9, 10]], true⟩
def s87 := Cert.save (Cert.next payment_description s86 op87) hint87
theorem check87 : Cert.Covers payment_description s86 [op87] s87 :=
  Cert.certify payment_description s86 op87 hint87 (Eq.refl true)

def op88 : Instr := .sub 244 37 11
def hint88 : Cert.Hint := ⟨244, [[1, 2, 3, 4, 5, 6, 7, 8, 9, 10]], true⟩
def s88 := Cert.save (Cert.next payment_description s87 op88) hint88
theorem check88 : Cert.Covers payment_description s87 [op88] s88 :=
  Cert.certify payment_description s87 op88 hint88 (Eq.refl true)

def op89 : Instr := .sub 245 38 12
def hint89 : Cert.Hint := ⟨245, [[1, 2, 3, 4, 5, 6, 7, 8, 9, 10]], true⟩
def s89 := Cert.save (Cert.next payment_description s88 op89) hint89
theorem check89 : Cert.Covers payment_description s88 [op89] s89 :=
  Cert.certify payment_description s88 op89 hint89 (Eq.refl true)

def op90 : Instr := .sub 246 39 3
def hint90 : Cert.Hint := ⟨246, [[1, 2, 3, 4, 5, 6, 7, 8, 9, 10]], true⟩
def s90 := Cert.save (Cert.next payment_description s89 op90) hint90
theorem check90 : Cert.Covers payment_description s89 [op90] s90 :=
  Cert.certify payment_description s89 op90 hint90 (Eq.refl true)

theorem block6 : Cert.Covers payment_description s74 packed4 s90 :=
  (Cert.join (Cert.join (Cert.join (Cert.join check75 check76) (Cert.join check77 check78)) (Cert.join (Cert.join check79 check80) (Cert.join check81 check82))) (Cert.join (Cert.join (Cert.join check83 check84) (Cert.join check85 check86)) (Cert.join (Cert.join check87 check88) (Cert.join check89 check90))))
end StarkGen.Bytecode.Payment.W1
