import StarkGen.Bytecode.WalkV2_packed8
import StarkGen.Bytecode.WalkCertificate

-- Checked by payment_walk.py against the hints and PaymentData.
namespace StarkGen.Bytecode.Payment.W2
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

def op154 : Instr := promote (.sqsub 311 15)
def hint154 : Cert.Hint := ⟨311, [[2, 2, 2, 2, 2, 2, 2, 2, 2, 2]], true⟩
def s154 := Cert.save (Cert.next paymentV2 s153 op154) hint154
theorem check154 : Cert.Covers paymentV2 s153 [op154] s154 :=
  Cert.certify paymentV2 s153 op154 hint154 (Eq.refl true)

def op155 : Instr := promote (.sqsub 312 16)
def hint155 : Cert.Hint := ⟨312, [[2, 2, 2, 2, 2, 2, 2, 2, 2, 2]], true⟩
def s155 := Cert.save (Cert.next paymentV2 s154 op155) hint155
theorem check155 : Cert.Covers paymentV2 s154 [op155] s155 :=
  Cert.certify paymentV2 s154 op155 hint155 (Eq.refl true)

def op156 : Instr := promote (.sqsub 313 17)
def hint156 : Cert.Hint := ⟨313, [[2, 2, 2, 2, 2, 2, 2, 2, 2, 2]], true⟩
def s156 := Cert.save (Cert.next paymentV2 s155 op156) hint156
theorem check156 : Cert.Covers paymentV2 s155 [op156] s156 :=
  Cert.certify paymentV2 s155 op156 hint156 (Eq.refl true)

def op157 : Instr := promote (.sqsub 314 18)
def hint157 : Cert.Hint := ⟨314, [[2, 2, 2, 2, 2, 2, 2, 2, 2, 2]], true⟩
def s157 := Cert.save (Cert.next paymentV2 s156 op157) hint157
theorem check157 : Cert.Covers paymentV2 s156 [op157] s157 :=
  Cert.certify paymentV2 s156 op157 hint157 (Eq.refl true)

def op158 : Instr := promote (.sqsub 315 19)
def hint158 : Cert.Hint := ⟨315, [[2, 2, 2, 2, 2, 2, 2, 2, 2, 2]], true⟩
def s158 := Cert.save (Cert.next paymentV2 s157 op158) hint158
theorem check158 : Cert.Covers paymentV2 s157 [op158] s158 :=
  Cert.certify paymentV2 s157 op158 hint158 (Eq.refl true)

def op159 : Instr := promote (.sqsub 316 20)
def hint159 : Cert.Hint := ⟨316, [[2, 2, 2, 2, 2, 2, 2, 2, 2, 2]], true⟩
def s159 := Cert.save (Cert.next paymentV2 s158 op159) hint159
theorem check159 : Cert.Covers paymentV2 s158 [op159] s159 :=
  Cert.certify paymentV2 s158 op159 hint159 (Eq.refl true)

def op160 : Instr := promote (.sqsub 317 39)
def hint160 : Cert.Hint := ⟨317, [[2, 4, 6, 8, 10, 12, 14, 16, 18, 20]], true⟩
def s160 := Cert.save (Cert.next paymentV2 s159 op160) hint160
theorem check160 : Cert.Covers paymentV2 s159 [op160] s160 :=
  Cert.certify paymentV2 s159 op160 hint160 (Eq.refl true)

def op161 : Instr := promote (.sqsub 318 40)
def hint161 : Cert.Hint := ⟨318, [[2, 4, 6, 8, 10, 12, 14, 16, 18, 20]], true⟩
def s161 := Cert.save (Cert.next paymentV2 s160 op161) hint161
theorem check161 : Cert.Covers paymentV2 s160 [op161] s161 :=
  Cert.certify paymentV2 s160 op161 hint161 (Eq.refl true)

def op162 : Instr := promote (.sqsub 319 41)
def hint162 : Cert.Hint := ⟨319, [[2, 4, 6, 8, 10, 12, 14, 16, 18, 20]], true⟩
def s162 := Cert.save (Cert.next paymentV2 s161 op162) hint162
theorem check162 : Cert.Covers paymentV2 s161 [op162] s162 :=
  Cert.certify paymentV2 s161 op162 hint162 (Eq.refl true)

def op163 : Instr := promote (.sqsub 320 42)
def hint163 : Cert.Hint := ⟨320, [[2, 4, 6, 8, 10, 12, 14, 16, 18, 20]], true⟩
def s163 := Cert.save (Cert.next paymentV2 s162 op163) hint163
theorem check163 : Cert.Covers paymentV2 s162 [op163] s163 :=
  Cert.certify paymentV2 s162 op163 hint163 (Eq.refl true)

def op164 : Instr := promote (.sqsub 321 43)
def hint164 : Cert.Hint := ⟨321, [[2, 4, 6, 8, 10, 12, 14, 16, 18, 20]], true⟩
def s164 := Cert.save (Cert.next paymentV2 s163 op164) hint164
theorem check164 : Cert.Covers paymentV2 s163 [op164] s164 :=
  Cert.certify paymentV2 s163 op164 hint164 (Eq.refl true)

def op165 : Instr := promote (.sqsub 322 44)
def hint165 : Cert.Hint := ⟨322, [[2, 4, 6, 8, 10, 12, 14, 16, 18, 20]], true⟩
def s165 := Cert.save (Cert.next paymentV2 s164 op165) hint165
theorem check165 : Cert.Covers paymentV2 s164 [op165] s165 :=
  Cert.certify paymentV2 s164 op165 hint165 (Eq.refl true)

def op166 : Instr := promote (.linc 323 [(5, .const 1),
  (6, .const 2),
  (7, .const 4),
  (8, .const 8),
  (9, .const 16),
  (10, .const 32),
  (11, .const 64),
  (12, .const 128),
  (13, .const 256),
  (14, .const 512),
  (15, .const 1024),
  (16, .const 2048),
  (17, .const 4096),
  (18, .const 8192),
  (19, .const 16384),
  (20, .const 32768),
  (31, .const 65536),
  (32, .const 131072),
  (33, .const 262144),
  (34, .const 524288),
  (35, .const 1048576),
  (36, .const 2097152),
  (37, .const 4194304),
  (38, .const 8388608),
  (39, .const 16777216),
  (40, .const 33554432),
  (41, .const 67108864),
  (42, .const 134217728),
  (43, .const 268435456),
  (44, .const 536870912)])
def hint166 : Cert.Hint := ⟨323, [[1, 2, 3, 4, 5, 6, 7, 8, 9, 10]], true⟩
def s166 := Cert.save (Cert.next paymentV2 s165 op166) hint166
theorem check166 : Cert.Covers paymentV2 s165 [op166] s166 :=
  Cert.certify paymentV2 s165 op166 hint166 (Eq.refl true)

def op167 : Instr := promote (.sub 324 4 323)
def hint167 : Cert.Hint := ⟨324, [[1, 2, 3, 4, 5, 6, 7, 8, 9, 10]], true⟩
def s167 := Cert.save (Cert.next paymentV2 s166 op167) hint167
theorem check167 : Cert.Covers paymentV2 s166 [op167] s167 :=
  Cert.certify paymentV2 s166 op167 hint167 (Eq.refl true)

def op168 : Instr := promote (.pma 325 298 307 275 278 281 284)
def hint168 : Cert.Hint := ⟨325, [[3, 3, 3, 3, 3, 3, 3, 3, 3, 3]], true⟩
def s168 := Cert.save (Cert.next paymentV2 s167 op168) hint168
theorem check168 : Cert.Covers paymentV2 s167 [op168] s168 :=
  Cert.certify paymentV2 s167 op168 hint168 (Eq.refl true)

def op169 : Instr := promote (.pma 326 299 307 287 290 293 308)
def hint169 : Cert.Hint := ⟨326, [[3, 3, 3, 3, 3, 3, 3, 3, 3, 3]], true⟩
def s169 := Cert.save (Cert.next paymentV2 s168 op169) hint169
theorem check169 : Cert.Covers paymentV2 s168 [op169] s169 :=
  Cert.certify paymentV2 s168 op169 hint169 (Eq.refl true)

theorem block11 : Cert.Covers paymentV2 s153 (upgrade packed9) s169 :=
  (Cert.join (Cert.join (Cert.join (Cert.join check154 check155) (Cert.join check156 check157)) (Cert.join (Cert.join check158 check159) (Cert.join check160 check161))) (Cert.join (Cert.join (Cert.join check162 check163) (Cert.join check164 check165)) (Cert.join (Cert.join check166 check167) (Cert.join check168 check169))))
end StarkGen.Bytecode.Payment.W2
