import StarkGen.Bytecode.WalkV1_packed5
import StarkGen.Bytecode.WalkCertificate

-- Checked by payment_walk.py against the hints and PaymentData.
namespace StarkGen.Bytecode.Payment.W1
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

def op107 : Instr := .add 263 227 262
def hint107 : Cert.Hint := ⟨263, [[3, 4, 5, 6, 7, 8, 9, 10, 11, 12]], true⟩
def s107 := Cert.save (Cert.next payment_description s106 op107) hint107
theorem check107 : Cert.Covers payment_description s106 [op107] s107 :=
  Cert.certify payment_description s106 op107 hint107 (Eq.refl true)

def op108 : Instr := .sum 264 [143, 145, 147]
def hint108 : Cert.Hint := ⟨264, [[0, 0, 0, 0, 0, 0, 1, 1, 1, 1]], true⟩
def s108 := Cert.save (Cert.next payment_description s107 op108) hint108
theorem check108 : Cert.Covers payment_description s107 [op108] s108 :=
  Cert.certify payment_description s107 op108 hint108 (Eq.refl true)

def op109 : Instr := .mul 265 142 264
def hint109 : Cert.Hint := ⟨265, [[1, 1, 1, 1, 1, 1, 1, 1, 1, 1]], true⟩
def s109 := Cert.save (Cert.next payment_description s108 op109) hint109
theorem check109 : Cert.Covers payment_description s108 [op109] s109 :=
  Cert.certify payment_description s108 op109 hint109 (Eq.refl true)

def op110 : Instr := .sqsub 266 2
def hint110 : Cert.Hint := ⟨266, [[2, 2, 2, 2, 2, 2, 2, 2, 2, 2]], true⟩
def s110 := Cert.save (Cert.next payment_description s109 op110) hint110
theorem check110 : Cert.Covers payment_description s109 [op110] s110 :=
  Cert.certify payment_description s109 op110 hint110 (Eq.refl true)

def op111 : Instr := .sqsub 267 29
def hint111 : Cert.Hint := ⟨267, [[2, 4, 6, 8, 10, 12, 14, 16, 18, 20]], true⟩
def s111 := Cert.save (Cert.next payment_description s110 op111) hint111
theorem check111 : Cert.Covers payment_description s110 [op111] s111 :=
  Cert.certify payment_description s110 op111 hint111 (Eq.refl true)

def op112 : Instr := .sqsub 268 53
def hint112 : Cert.Hint := ⟨268, [[2, 2, 2, 2, 2, 2, 2, 2, 2, 2]], true⟩
def s112 := Cert.save (Cert.next payment_description s111 op112) hint112
theorem check112 : Cert.Covers payment_description s111 [op112] s112 :=
  Cert.certify payment_description s111 op112 hint112 (Eq.refl true)

def op113 : Instr := .sqsub 269 3
def hint113 : Cert.Hint := ⟨269, [[2, 2, 2, 2, 2, 2, 2, 2, 2, 2]], true⟩
def s113 := Cert.save (Cert.next payment_description s112 op113) hint113
theorem check113 : Cert.Covers payment_description s112 [op113] s113 :=
  Cert.certify payment_description s112 op113 hint113 (Eq.refl true)

def op114 : Instr := .sqsub 270 30
def hint114 : Cert.Hint := ⟨270, [[2, 4, 6, 8, 10, 12, 14, 16, 18, 20]], true⟩
def s114 := Cert.save (Cert.next payment_description s113 op114) hint114
theorem check114 : Cert.Covers payment_description s113 [op114] s114 :=
  Cert.certify payment_description s113 op114 hint114 (Eq.refl true)

def op115 : Instr := .sqsub 271 54
def hint115 : Cert.Hint := ⟨271, [[2, 2, 2, 2, 2, 2, 2, 2, 2, 2]], true⟩
def s115 := Cert.save (Cert.next payment_description s114 op115) hint115
theorem check115 : Cert.Covers payment_description s114 [op115] s115 :=
  Cert.certify payment_description s114 op115 hint115 (Eq.refl true)

def op116 : Instr := .sqsub 272 4
def hint116 : Cert.Hint := ⟨272, [[2, 2, 2, 2, 2, 2, 2, 2, 2, 2]], true⟩
def s116 := Cert.save (Cert.next payment_description s115 op116) hint116
theorem check116 : Cert.Covers payment_description s115 [op116] s116 :=
  Cert.certify payment_description s115 op116 hint116 (Eq.refl true)

def op117 : Instr := .sqsub 273 31
def hint117 : Cert.Hint := ⟨273, [[2, 4, 6, 8, 10, 12, 14, 16, 18, 20]], true⟩
def s117 := Cert.save (Cert.next payment_description s116 op117) hint117
theorem check117 : Cert.Covers payment_description s116 [op117] s117 :=
  Cert.certify payment_description s116 op117 hint117 (Eq.refl true)

def op118 : Instr := .sqsub 274 55
def hint118 : Cert.Hint := ⟨274, [[2, 2, 2, 2, 2, 2, 2, 2, 2, 2]], true⟩
def s118 := Cert.save (Cert.next payment_description s117 op118) hint118
theorem check118 : Cert.Covers payment_description s117 [op118] s118 :=
  Cert.certify payment_description s117 op118 hint118 (Eq.refl true)

def op119 : Instr := .sqsub 275 5
def hint119 : Cert.Hint := ⟨275, [[2, 2, 2, 2, 2, 2, 2, 2, 2, 2]], true⟩
def s119 := Cert.save (Cert.next payment_description s118 op119) hint119
theorem check119 : Cert.Covers payment_description s118 [op119] s119 :=
  Cert.certify payment_description s118 op119 hint119 (Eq.refl true)

def op120 : Instr := .sqsub 276 32
def hint120 : Cert.Hint := ⟨276, [[2, 4, 6, 8, 10, 12, 14, 16, 18, 20]], true⟩
def s120 := Cert.save (Cert.next payment_description s119 op120) hint120
theorem check120 : Cert.Covers payment_description s119 [op120] s120 :=
  Cert.certify payment_description s119 op120 hint120 (Eq.refl true)

def op121 : Instr := .sqsub 277 56
def hint121 : Cert.Hint := ⟨277, [[2, 2, 2, 2, 2, 2, 2, 2, 2, 2]], true⟩
def s121 := Cert.save (Cert.next payment_description s120 op121) hint121
theorem check121 : Cert.Covers payment_description s120 [op121] s121 :=
  Cert.certify payment_description s120 op121 hint121 (Eq.refl true)

def op122 : Instr := .sqsub 278 6
def hint122 : Cert.Hint := ⟨278, [[2, 2, 2, 2, 2, 2, 2, 2, 2, 2]], true⟩
def s122 := Cert.save (Cert.next payment_description s121 op122) hint122
theorem check122 : Cert.Covers payment_description s121 [op122] s122 :=
  Cert.certify payment_description s121 op122 hint122 (Eq.refl true)

theorem block8 : Cert.Covers payment_description s106 packed6 s122 :=
  (Cert.join (Cert.join (Cert.join (Cert.join check107 check108) (Cert.join check109 check110)) (Cert.join (Cert.join check111 check112) (Cert.join check113 check114))) (Cert.join (Cert.join (Cert.join check115 check116) (Cert.join check117 check118)) (Cert.join (Cert.join check119 check120) (Cert.join check121 check122))))
end StarkGen.Bytecode.Payment.W1
