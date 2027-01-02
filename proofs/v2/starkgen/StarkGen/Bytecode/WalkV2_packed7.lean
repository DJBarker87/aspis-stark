import StarkGen.Bytecode.WalkV2_packed6
import StarkGen.Bytecode.WalkCertificate

-- Checked by payment_walk.py against the hints and PaymentData.
namespace StarkGen.Bytecode.Payment.W2
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

def op122 : Instr := promote (.sqsub 279 33)
def hint122 : Cert.Hint := ⟨279, [[2, 4, 6, 8, 10, 12, 14, 16, 18, 20]], true⟩
def s122 := Cert.save (Cert.next paymentV2 s121 op122) hint122
theorem check122 : Cert.Covers paymentV2 s121 [op122] s122 :=
  Cert.certify paymentV2 s121 op122 hint122 (Eq.refl true)

def op123 : Instr := promote (.sqsub 280 57)
def hint123 : Cert.Hint := ⟨280, [[2, 2, 2, 2, 2, 2, 2, 2, 2, 2]], true⟩
def s123 := Cert.save (Cert.next paymentV2 s122 op123) hint123
theorem check123 : Cert.Covers paymentV2 s122 [op123] s123 :=
  Cert.certify paymentV2 s122 op123 hint123 (Eq.refl true)

def op124 : Instr := promote (.sqsub 281 7)
def hint124 : Cert.Hint := ⟨281, [[2, 2, 2, 2, 2, 2, 2, 2, 2, 2]], true⟩
def s124 := Cert.save (Cert.next paymentV2 s123 op124) hint124
theorem check124 : Cert.Covers paymentV2 s123 [op124] s124 :=
  Cert.certify paymentV2 s123 op124 hint124 (Eq.refl true)

def op125 : Instr := promote (.sqsub 282 34)
def hint125 : Cert.Hint := ⟨282, [[2, 4, 6, 8, 10, 12, 14, 16, 18, 20]], true⟩
def s125 := Cert.save (Cert.next paymentV2 s124 op125) hint125
theorem check125 : Cert.Covers paymentV2 s124 [op125] s125 :=
  Cert.certify paymentV2 s124 op125 hint125 (Eq.refl true)

def op126 : Instr := promote (.sqsub 283 58)
def hint126 : Cert.Hint := ⟨283, [[2, 2, 2, 2, 2, 2, 2, 2, 2, 2]], true⟩
def s126 := Cert.save (Cert.next paymentV2 s125 op126) hint126
theorem check126 : Cert.Covers paymentV2 s125 [op126] s126 :=
  Cert.certify paymentV2 s125 op126 hint126 (Eq.refl true)

def op127 : Instr := promote (.sqsub 284 8)
def hint127 : Cert.Hint := ⟨284, [[2, 2, 2, 2, 2, 2, 2, 2, 2, 2]], true⟩
def s127 := Cert.save (Cert.next paymentV2 s126 op127) hint127
theorem check127 : Cert.Covers paymentV2 s126 [op127] s127 :=
  Cert.certify paymentV2 s126 op127 hint127 (Eq.refl true)

def op128 : Instr := promote (.sqsub 285 35)
def hint128 : Cert.Hint := ⟨285, [[2, 4, 6, 8, 10, 12, 14, 16, 18, 20]], true⟩
def s128 := Cert.save (Cert.next paymentV2 s127 op128) hint128
theorem check128 : Cert.Covers paymentV2 s127 [op128] s128 :=
  Cert.certify paymentV2 s127 op128 hint128 (Eq.refl true)

def op129 : Instr := promote (.sqsub 286 59)
def hint129 : Cert.Hint := ⟨286, [[2, 2, 2, 2, 2, 2, 2, 2, 2, 2]], true⟩
def s129 := Cert.save (Cert.next paymentV2 s128 op129) hint129
theorem check129 : Cert.Covers paymentV2 s128 [op129] s129 :=
  Cert.certify paymentV2 s128 op129 hint129 (Eq.refl true)

def op130 : Instr := promote (.sqsub 287 9)
def hint130 : Cert.Hint := ⟨287, [[2, 2, 2, 2, 2, 2, 2, 2, 2, 2]], true⟩
def s130 := Cert.save (Cert.next paymentV2 s129 op130) hint130
theorem check130 : Cert.Covers paymentV2 s129 [op130] s130 :=
  Cert.certify paymentV2 s129 op130 hint130 (Eq.refl true)

def op131 : Instr := promote (.sqsub 288 36)
def hint131 : Cert.Hint := ⟨288, [[2, 4, 6, 8, 10, 12, 14, 16, 18, 20]], true⟩
def s131 := Cert.save (Cert.next paymentV2 s130 op131) hint131
theorem check131 : Cert.Covers paymentV2 s130 [op131] s131 :=
  Cert.certify paymentV2 s130 op131 hint131 (Eq.refl true)

def op132 : Instr := promote (.sqsub 289 60)
def hint132 : Cert.Hint := ⟨289, [[2, 2, 2, 2, 2, 2, 2, 2, 2, 2]], true⟩
def s132 := Cert.save (Cert.next paymentV2 s131 op132) hint132
theorem check132 : Cert.Covers paymentV2 s131 [op132] s132 :=
  Cert.certify paymentV2 s131 op132 hint132 (Eq.refl true)

def op133 : Instr := promote (.sqsub 290 10)
def hint133 : Cert.Hint := ⟨290, [[2, 2, 2, 2, 2, 2, 2, 2, 2, 2]], true⟩
def s133 := Cert.save (Cert.next paymentV2 s132 op133) hint133
theorem check133 : Cert.Covers paymentV2 s132 [op133] s133 :=
  Cert.certify paymentV2 s132 op133 hint133 (Eq.refl true)

def op134 : Instr := promote (.sqsub 291 37)
def hint134 : Cert.Hint := ⟨291, [[2, 4, 6, 8, 10, 12, 14, 16, 18, 20]], true⟩
def s134 := Cert.save (Cert.next paymentV2 s133 op134) hint134
theorem check134 : Cert.Covers paymentV2 s133 [op134] s134 :=
  Cert.certify paymentV2 s133 op134 hint134 (Eq.refl true)

def op135 : Instr := promote (.sqsub 292 61)
def hint135 : Cert.Hint := ⟨292, [[2, 2, 2, 2, 2, 2, 2, 2, 2, 2]], true⟩
def s135 := Cert.save (Cert.next paymentV2 s134 op135) hint135
theorem check135 : Cert.Covers paymentV2 s134 [op135] s135 :=
  Cert.certify paymentV2 s134 op135 hint135 (Eq.refl true)

def op136 : Instr := promote (.sqsub 293 11)
def hint136 : Cert.Hint := ⟨293, [[2, 2, 2, 2, 2, 2, 2, 2, 2, 2]], true⟩
def s136 := Cert.save (Cert.next paymentV2 s135 op136) hint136
theorem check136 : Cert.Covers paymentV2 s135 [op136] s136 :=
  Cert.certify paymentV2 s135 op136 hint136 (Eq.refl true)

def op137 : Instr := promote (.sqsub 294 38)
def hint137 : Cert.Hint := ⟨294, [[2, 4, 6, 8, 10, 12, 14, 16, 18, 20]], true⟩
def s137 := Cert.save (Cert.next paymentV2 s136 op137) hint137
theorem check137 : Cert.Covers paymentV2 s136 [op137] s137 :=
  Cert.certify paymentV2 s136 op137 hint137 (Eq.refl true)

theorem block9 : Cert.Covers paymentV2 s121 (upgrade packed7) s137 :=
  (Cert.join (Cert.join (Cert.join (Cert.join check122 check123) (Cert.join check124 check125)) (Cert.join (Cert.join check126 check127) (Cert.join check128 check129))) (Cert.join (Cert.join (Cert.join check130 check131) (Cert.join check132 check133)) (Cert.join (Cert.join check134 check135) (Cert.join check136 check137))))
end StarkGen.Bytecode.Payment.W2
