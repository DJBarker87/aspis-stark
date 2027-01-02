import StarkGen.Bytecode.WalkV1_poseidon
import StarkGen.Bytecode.WalkCertificate

-- Checked by payment_walk.py against the hints and PaymentData.
namespace StarkGen.Bytecode.Payment.W1
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

def op11 : Instr := .sum 167 [83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135]
def hint11 : Cert.Hint := ⟨167, [[1, 1, 1, 1, 1, 1, 0, 0, 0, 0]], true⟩
def s11 := Cert.save (Cert.next payment_description s10 op11) hint11
theorem check11 : Cert.Covers payment_description s10 [op11] s11 :=
  Cert.certify payment_description s10 op11 hint11 (Eq.refl true)

def op12 : Instr := .sum 168 [82, 80, 104, 109]
def hint12 : Cert.Hint := ⟨168, [[1, 1, 1, 1, 1, 1, 0, 0, 0, 0]], true⟩
def s12 := Cert.save (Cert.next payment_description s11 op12) hint12
theorem check12 : Cert.Covers payment_description s11 [op12] s12 :=
  Cert.certify payment_description s11 op12 hint12 (Eq.refl true)

def op13 : Instr := .sel 169 0 106 0
def hint13 : Cert.Hint := ⟨169, [[1, 1, 1, 1, 1, 1, 0, 0, 0, 0]], true⟩
def s13 := Cert.save (Cert.next payment_description s12 op13) hint13
theorem check13 : Cert.Covers payment_description s12 [op13] s13 :=
  Cert.certify payment_description s12 op13 hint13 (Eq.refl true)

def op14 : Instr := .sum 170 [106, 107, 111]
def hint14 : Cert.Hint := ⟨170, [[1, 1, 1, 1, 1, 1, 0, 0, 0, 0]], true⟩
def s14 := Cert.save (Cert.next payment_description s13 op14) hint14
theorem check14 : Cert.Covers payment_description s13 [op14] s14 :=
  Cert.certify payment_description s13 op14 hint14 (Eq.refl true)

def op15 : Instr := .sel 171 0 0 170
def hint15 : Cert.Hint := ⟨171, [[1, 1, 1, 1, 1, 1, 0, 0, 0, 0]], true⟩
def s15 := Cert.save (Cert.next payment_description s14 op15) hint15
theorem check15 : Cert.Covers payment_description s14 [op15] s15 :=
  Cert.certify payment_description s14 op15 hint15 (Eq.refl true)

def op16 : Instr := .sel 172 0 111 0
def hint16 : Cert.Hint := ⟨172, [[1, 1, 1, 1, 1, 1, 0, 0, 0, 0]], true⟩
def s16 := Cert.save (Cert.next payment_description s15 op16) hint16
theorem check16 : Cert.Covers payment_description s15 [op16] s16 :=
  Cert.certify payment_description s15 op16 hint16 (Eq.refl true)

def op17 : Instr := .sel 173 0 107 0
def hint17 : Cert.Hint := ⟨173, [[1, 1, 1, 1, 1, 1, 0, 0, 0, 0]], true⟩
def s17 := Cert.save (Cert.next payment_description s16 op17) hint17
theorem check17 : Cert.Covers payment_description s16 [op17] s17 :=
  Cert.certify payment_description s16 op17 hint17 (Eq.refl true)

def op18 : Instr := .sum 174 [168, 169, 171]
def hint18 : Cert.Hint := ⟨174, [[1, 1, 1, 1, 1, 1, 0, 0, 0, 0]], true⟩
def s18 := Cert.save (Cert.next payment_description s17 op18) hint18
theorem check18 : Cert.Covers payment_description s17 [op18] s18 :=
  Cert.certify payment_description s17 op18 hint18 (Eq.refl true)

def op19 : Instr := .mul 175 143 174
def hint19 : Cert.Hint := ⟨175, [[1, 1, 1, 1, 1, 1, 1, 1, 1, 1]], true⟩
def s19 := Cert.save (Cert.next payment_description s18 op19) hint19
theorem check19 : Cert.Covers payment_description s18 [op19] s19 :=
  Cert.certify payment_description s18 op19 hint19 (Eq.refl true)

def op20 : Instr := .mul 176 143 79
def hint20 : Cert.Hint := ⟨176, [[1, 1, 1, 1, 1, 1, 1, 1, 1, 1]], true⟩
def s20 := Cert.save (Cert.next payment_description s19 op20) hint20
theorem check20 : Cert.Covers payment_description s19 [op20] s20 :=
  Cert.certify payment_description s19 op20 hint20 (Eq.refl true)

def op21 : Instr := .mul 177 143 167
def hint21 : Cert.Hint := ⟨177, [[1, 1, 1, 1, 1, 1, 1, 1, 1, 1]], true⟩
def s21 := Cert.save (Cert.next payment_description s20 op21) hint21
theorem check21 : Cert.Covers payment_description s20 [op21] s21 :=
  Cert.certify payment_description s20 op21 hint21 (Eq.refl true)

def op22 : Instr := .mul 178 143 83
def hint22 : Cert.Hint := ⟨178, [[1, 1, 1, 1, 1, 1, 1, 1, 1, 1]], true⟩
def s22 := Cert.save (Cert.next payment_description s21 op22) hint22
theorem check22 : Cert.Covers payment_description s21 [op22] s22 :=
  Cert.certify payment_description s21 op22 hint22 (Eq.refl true)

def op23 : Instr := .mul 179 143 112
def hint23 : Cert.Hint := ⟨179, [[1, 1, 1, 1, 1, 1, 1, 1, 1, 1]], true⟩
def s23 := Cert.save (Cert.next payment_description s22 op23) hint23
theorem check23 : Cert.Covers payment_description s22 [op23] s23 :=
  Cert.certify payment_description s22 op23 hint23 (Eq.refl true)

def op24 : Instr := .add 180 178 179
def hint24 : Cert.Hint := ⟨180, [[1, 1, 1, 1, 1, 1, 1, 1, 1, 1]], true⟩
def s24 := Cert.save (Cert.next payment_description s23 op24) hint24
theorem check24 : Cert.Covers payment_description s23 [op24] s24 :=
  Cert.certify payment_description s23 op24 hint24 (Eq.refl true)

def op25 : Instr := .sel 181 0 179 0
def hint25 : Cert.Hint := ⟨181, [[1, 1, 1, 1, 1, 1, 1, 1, 1, 1]], true⟩
def s25 := Cert.save (Cert.next payment_description s24 op25) hint25
theorem check25 : Cert.Covers payment_description s24 [op25] s25 :=
  Cert.certify payment_description s24 op25 hint25 (Eq.refl true)

def op26 : Instr := .sel 182 0 0 179
def hint26 : Cert.Hint := ⟨182, [[1, 1, 1, 1, 1, 1, 1, 1, 1, 1]], true⟩
def s26 := Cert.save (Cert.next payment_description s25 op26) hint26
theorem check26 : Cert.Covers payment_description s25 [op26] s26 :=
  Cert.certify payment_description s25 op26 hint26 (Eq.refl true)

theorem block2 : Cert.Covers payment_description s10 packed0 s26 :=
  (Cert.join (Cert.join (Cert.join (Cert.join check11 check12) (Cert.join check13 check14)) (Cert.join (Cert.join check15 check16) (Cert.join check17 check18))) (Cert.join (Cert.join (Cert.join check19 check20) (Cert.join check21 check22)) (Cert.join (Cert.join check23 check24) (Cert.join check25 check26))))
end StarkGen.Bytecode.Payment.W1
