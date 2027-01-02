import StarkGen.Bytecode.WalkV1_packed6
import StarkGen.Bytecode.WalkCertificate

-- Checked by payment_walk.py against the hints and PaymentData.
namespace StarkGen.Bytecode.Payment.W1
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

def op123 : Instr := .sqsub 279 33
def hint123 : Cert.Hint := ⟨279, [[2, 4, 6, 8, 10, 12, 14, 16, 18, 20]], true⟩
def s123 := Cert.save (Cert.next payment_description s122 op123) hint123
theorem check123 : Cert.Covers payment_description s122 [op123] s123 :=
  Cert.certify payment_description s122 op123 hint123 (Eq.refl true)

def op124 : Instr := .sqsub 280 57
def hint124 : Cert.Hint := ⟨280, [[2, 2, 2, 2, 2, 2, 2, 2, 2, 2]], true⟩
def s124 := Cert.save (Cert.next payment_description s123 op124) hint124
theorem check124 : Cert.Covers payment_description s123 [op124] s124 :=
  Cert.certify payment_description s123 op124 hint124 (Eq.refl true)

def op125 : Instr := .sqsub 281 7
def hint125 : Cert.Hint := ⟨281, [[2, 2, 2, 2, 2, 2, 2, 2, 2, 2]], true⟩
def s125 := Cert.save (Cert.next payment_description s124 op125) hint125
theorem check125 : Cert.Covers payment_description s124 [op125] s125 :=
  Cert.certify payment_description s124 op125 hint125 (Eq.refl true)

def op126 : Instr := .sqsub 282 34
def hint126 : Cert.Hint := ⟨282, [[2, 4, 6, 8, 10, 12, 14, 16, 18, 20]], true⟩
def s126 := Cert.save (Cert.next payment_description s125 op126) hint126
theorem check126 : Cert.Covers payment_description s125 [op126] s126 :=
  Cert.certify payment_description s125 op126 hint126 (Eq.refl true)

def op127 : Instr := .sqsub 283 58
def hint127 : Cert.Hint := ⟨283, [[2, 2, 2, 2, 2, 2, 2, 2, 2, 2]], true⟩
def s127 := Cert.save (Cert.next payment_description s126 op127) hint127
theorem check127 : Cert.Covers payment_description s126 [op127] s127 :=
  Cert.certify payment_description s126 op127 hint127 (Eq.refl true)

def op128 : Instr := .sqsub 284 8
def hint128 : Cert.Hint := ⟨284, [[2, 2, 2, 2, 2, 2, 2, 2, 2, 2]], true⟩
def s128 := Cert.save (Cert.next payment_description s127 op128) hint128
theorem check128 : Cert.Covers payment_description s127 [op128] s128 :=
  Cert.certify payment_description s127 op128 hint128 (Eq.refl true)

def op129 : Instr := .sqsub 285 35
def hint129 : Cert.Hint := ⟨285, [[2, 4, 6, 8, 10, 12, 14, 16, 18, 20]], true⟩
def s129 := Cert.save (Cert.next payment_description s128 op129) hint129
theorem check129 : Cert.Covers payment_description s128 [op129] s129 :=
  Cert.certify payment_description s128 op129 hint129 (Eq.refl true)

def op130 : Instr := .sqsub 286 59
def hint130 : Cert.Hint := ⟨286, [[2, 2, 2, 2, 2, 2, 2, 2, 2, 2]], true⟩
def s130 := Cert.save (Cert.next payment_description s129 op130) hint130
theorem check130 : Cert.Covers payment_description s129 [op130] s130 :=
  Cert.certify payment_description s129 op130 hint130 (Eq.refl true)

def op131 : Instr := .sqsub 287 9
def hint131 : Cert.Hint := ⟨287, [[2, 2, 2, 2, 2, 2, 2, 2, 2, 2]], true⟩
def s131 := Cert.save (Cert.next payment_description s130 op131) hint131
theorem check131 : Cert.Covers payment_description s130 [op131] s131 :=
  Cert.certify payment_description s130 op131 hint131 (Eq.refl true)

def op132 : Instr := .sqsub 288 36
def hint132 : Cert.Hint := ⟨288, [[2, 4, 6, 8, 10, 12, 14, 16, 18, 20]], true⟩
def s132 := Cert.save (Cert.next payment_description s131 op132) hint132
theorem check132 : Cert.Covers payment_description s131 [op132] s132 :=
  Cert.certify payment_description s131 op132 hint132 (Eq.refl true)

def op133 : Instr := .sqsub 289 60
def hint133 : Cert.Hint := ⟨289, [[2, 2, 2, 2, 2, 2, 2, 2, 2, 2]], true⟩
def s133 := Cert.save (Cert.next payment_description s132 op133) hint133
theorem check133 : Cert.Covers payment_description s132 [op133] s133 :=
  Cert.certify payment_description s132 op133 hint133 (Eq.refl true)

def op134 : Instr := .sqsub 290 10
def hint134 : Cert.Hint := ⟨290, [[2, 2, 2, 2, 2, 2, 2, 2, 2, 2]], true⟩
def s134 := Cert.save (Cert.next payment_description s133 op134) hint134
theorem check134 : Cert.Covers payment_description s133 [op134] s134 :=
  Cert.certify payment_description s133 op134 hint134 (Eq.refl true)

def op135 : Instr := .sqsub 291 37
def hint135 : Cert.Hint := ⟨291, [[2, 4, 6, 8, 10, 12, 14, 16, 18, 20]], true⟩
def s135 := Cert.save (Cert.next payment_description s134 op135) hint135
theorem check135 : Cert.Covers payment_description s134 [op135] s135 :=
  Cert.certify payment_description s134 op135 hint135 (Eq.refl true)

def op136 : Instr := .sqsub 292 61
def hint136 : Cert.Hint := ⟨292, [[2, 2, 2, 2, 2, 2, 2, 2, 2, 2]], true⟩
def s136 := Cert.save (Cert.next payment_description s135 op136) hint136
theorem check136 : Cert.Covers payment_description s135 [op136] s136 :=
  Cert.certify payment_description s135 op136 hint136 (Eq.refl true)

def op137 : Instr := .sqsub 293 11
def hint137 : Cert.Hint := ⟨293, [[2, 2, 2, 2, 2, 2, 2, 2, 2, 2]], true⟩
def s137 := Cert.save (Cert.next payment_description s136 op137) hint137
theorem check137 : Cert.Covers payment_description s136 [op137] s137 :=
  Cert.certify payment_description s136 op137 hint137 (Eq.refl true)

def op138 : Instr := .sqsub 294 38
def hint138 : Cert.Hint := ⟨294, [[2, 4, 6, 8, 10, 12, 14, 16, 18, 20]], true⟩
def s138 := Cert.save (Cert.next payment_description s137 op138) hint138
theorem check138 : Cert.Covers payment_description s137 [op138] s138 :=
  Cert.certify payment_description s137 op138 hint138 (Eq.refl true)

theorem block9 : Cert.Covers payment_description s122 packed7 s138 :=
  (Cert.join (Cert.join (Cert.join (Cert.join check123 check124) (Cert.join check125 check126)) (Cert.join (Cert.join check127 check128) (Cert.join check129 check130))) (Cert.join (Cert.join (Cert.join check131 check132) (Cert.join check133 check134)) (Cert.join (Cert.join check135 check136) (Cert.join check137 check138))))
end StarkGen.Bytecode.Payment.W1
