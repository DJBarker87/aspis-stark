import StarkGen.Bytecode.WalkV1_packed8
import StarkGen.Bytecode.WalkCertificate

-- Checked by payment_walk.py against the hints and PaymentData.
namespace StarkGen.Bytecode.Payment.W1
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

def op155 : Instr := .sqsub 311 15
def hint155 : Cert.Hint := ⟨311, [[2, 2, 2, 2, 2, 2, 2, 2, 2, 2]], true⟩
def s155 := Cert.save (Cert.next payment_description s154 op155) hint155
theorem check155 : Cert.Covers payment_description s154 [op155] s155 :=
  Cert.certify payment_description s154 op155 hint155 (Eq.refl true)

def op156 : Instr := .sqsub 312 16
def hint156 : Cert.Hint := ⟨312, [[2, 2, 2, 2, 2, 2, 2, 2, 2, 2]], true⟩
def s156 := Cert.save (Cert.next payment_description s155 op156) hint156
theorem check156 : Cert.Covers payment_description s155 [op156] s156 :=
  Cert.certify payment_description s155 op156 hint156 (Eq.refl true)

def op157 : Instr := .sqsub 313 17
def hint157 : Cert.Hint := ⟨313, [[2, 2, 2, 2, 2, 2, 2, 2, 2, 2]], true⟩
def s157 := Cert.save (Cert.next payment_description s156 op157) hint157
theorem check157 : Cert.Covers payment_description s156 [op157] s157 :=
  Cert.certify payment_description s156 op157 hint157 (Eq.refl true)

def op158 : Instr := .sqsub 314 18
def hint158 : Cert.Hint := ⟨314, [[2, 2, 2, 2, 2, 2, 2, 2, 2, 2]], true⟩
def s158 := Cert.save (Cert.next payment_description s157 op158) hint158
theorem check158 : Cert.Covers payment_description s157 [op158] s158 :=
  Cert.certify payment_description s157 op158 hint158 (Eq.refl true)

def op159 : Instr := .sqsub 315 19
def hint159 : Cert.Hint := ⟨315, [[2, 2, 2, 2, 2, 2, 2, 2, 2, 2]], true⟩
def s159 := Cert.save (Cert.next payment_description s158 op159) hint159
theorem check159 : Cert.Covers payment_description s158 [op159] s159 :=
  Cert.certify payment_description s158 op159 hint159 (Eq.refl true)

def op160 : Instr := .sqsub 316 20
def hint160 : Cert.Hint := ⟨316, [[2, 2, 2, 2, 2, 2, 2, 2, 2, 2]], true⟩
def s160 := Cert.save (Cert.next payment_description s159 op160) hint160
theorem check160 : Cert.Covers payment_description s159 [op160] s160 :=
  Cert.certify payment_description s159 op160 hint160 (Eq.refl true)

def op161 : Instr := .sqsub 317 39
def hint161 : Cert.Hint := ⟨317, [[2, 4, 6, 8, 10, 12, 14, 16, 18, 20]], true⟩
def s161 := Cert.save (Cert.next payment_description s160 op161) hint161
theorem check161 : Cert.Covers payment_description s160 [op161] s161 :=
  Cert.certify payment_description s160 op161 hint161 (Eq.refl true)

def op162 : Instr := .sqsub 318 40
def hint162 : Cert.Hint := ⟨318, [[2, 4, 6, 8, 10, 12, 14, 16, 18, 20]], true⟩
def s162 := Cert.save (Cert.next payment_description s161 op162) hint162
theorem check162 : Cert.Covers payment_description s161 [op162] s162 :=
  Cert.certify payment_description s161 op162 hint162 (Eq.refl true)

def op163 : Instr := .sqsub 319 41
def hint163 : Cert.Hint := ⟨319, [[2, 4, 6, 8, 10, 12, 14, 16, 18, 20]], true⟩
def s163 := Cert.save (Cert.next payment_description s162 op163) hint163
theorem check163 : Cert.Covers payment_description s162 [op163] s163 :=
  Cert.certify payment_description s162 op163 hint163 (Eq.refl true)

def op164 : Instr := .sqsub 320 42
def hint164 : Cert.Hint := ⟨320, [[2, 4, 6, 8, 10, 12, 14, 16, 18, 20]], true⟩
def s164 := Cert.save (Cert.next payment_description s163 op164) hint164
theorem check164 : Cert.Covers payment_description s163 [op164] s164 :=
  Cert.certify payment_description s163 op164 hint164 (Eq.refl true)

def op165 : Instr := .sqsub 321 43
def hint165 : Cert.Hint := ⟨321, [[2, 4, 6, 8, 10, 12, 14, 16, 18, 20]], true⟩
def s165 := Cert.save (Cert.next payment_description s164 op165) hint165
theorem check165 : Cert.Covers payment_description s164 [op165] s165 :=
  Cert.certify payment_description s164 op165 hint165 (Eq.refl true)

def op166 : Instr := .sqsub 322 44
def hint166 : Cert.Hint := ⟨322, [[2, 4, 6, 8, 10, 12, 14, 16, 18, 20]], true⟩
def s166 := Cert.save (Cert.next payment_description s165 op166) hint166
theorem check166 : Cert.Covers payment_description s165 [op166] s166 :=
  Cert.certify payment_description s165 op166 hint166 (Eq.refl true)

def op167 : Instr := .linc 323 [(5, .const 1),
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
  (44, .const 536870912)]
def hint167 : Cert.Hint := ⟨323, [[1, 2, 3, 4, 5, 6, 7, 8, 9, 10]], true⟩
def s167 := Cert.save (Cert.next payment_description s166 op167) hint167
theorem check167 : Cert.Covers payment_description s166 [op167] s167 :=
  Cert.certify payment_description s166 op167 hint167 (Eq.refl true)

def op168 : Instr := .sub 324 4 323
def hint168 : Cert.Hint := ⟨324, [[1, 2, 3, 4, 5, 6, 7, 8, 9, 10]], true⟩
def s168 := Cert.save (Cert.next payment_description s167 op168) hint168
theorem check168 : Cert.Covers payment_description s167 [op168] s168 :=
  Cert.certify payment_description s167 op168 hint168 (Eq.refl true)

def op169 : Instr := .pma 325 298 307 275 278 281 284
def hint169 : Cert.Hint := ⟨325, [[3, 3, 3, 3, 3, 3, 3, 3, 3, 3]], true⟩
def s169 := Cert.save (Cert.next payment_description s168 op169) hint169
theorem check169 : Cert.Covers payment_description s168 [op169] s169 :=
  Cert.certify payment_description s168 op169 hint169 (Eq.refl true)

def op170 : Instr := .pma 326 299 307 287 290 293 308
def hint170 : Cert.Hint := ⟨326, [[3, 3, 3, 3, 3, 3, 3, 3, 3, 3]], true⟩
def s170 := Cert.save (Cert.next payment_description s169 op170) hint170
theorem check170 : Cert.Covers payment_description s169 [op170] s170 :=
  Cert.certify payment_description s169 op170 hint170 (Eq.refl true)

theorem block11 : Cert.Covers payment_description s154 packed9 s170 :=
  (Cert.join (Cert.join (Cert.join (Cert.join check155 check156) (Cert.join check157 check158)) (Cert.join (Cert.join check159 check160) (Cert.join check161 check162))) (Cert.join (Cert.join (Cert.join check163 check164) (Cert.join check165 check166)) (Cert.join (Cert.join check167 check168) (Cert.join check169 check170))))
end StarkGen.Bytecode.Payment.W1
