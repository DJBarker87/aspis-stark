import StarkGen.Bytecode.WalkV2_packed7
import StarkGen.Bytecode.WalkCertificate

-- Checked by payment_walk.py against the hints and PaymentData.
namespace StarkGen.Bytecode.Payment.W2
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

def op138 : Instr := promote (.sqsub 295 62)
def hint138 : Cert.Hint := ⟨295, [[2, 2, 2, 2, 2, 2, 2, 2, 2, 2]], true⟩
def s138 := Cert.save (Cert.next paymentV2 s137 op138) hint138
theorem check138 : Cert.Covers paymentV2 s137 [op138] s138 :=
  Cert.certify paymentV2 s137 op138 hint138 (Eq.refl true)

def op139 : Instr := promote (.linc 296 [(2, .const 1),
  (29, .const 1024),
  (53, .const 1048576),
  (3, .const 2),
  (30, .const 2048),
  (54, .const 2097152),
  (4, .const 4),
  (31, .const 4096),
  (55, .const 4194304),
  (5, .const 8),
  (32, .const 8192),
  (56, .const 8388608),
  (6, .const 16),
  (33, .const 16384),
  (57, .const 16777216),
  (7, .const 32),
  (34, .const 32768),
  (58, .const 33554432),
  (8, .const 64),
  (35, .const 65536),
  (59, .const 67108864),
  (9, .const 128),
  (36, .const 131072),
  (60, .const 134217728),
  (10, .const 256),
  (37, .const 262144),
  (61, .const 268435456),
  (11, .const 512),
  (38, .const 524288),
  (62, .const 536870912)])
def hint139 : Cert.Hint := ⟨296, [[1, 2, 3, 4, 5, 6, 7, 8, 9, 10]], true⟩
def s139 := Cert.save (Cert.next paymentV2 s138 op139) hint139
theorem check139 : Cert.Covers paymentV2 s138 [op139] s139 :=
  Cert.certify paymentV2 s138 op139 hint139 (Eq.refl true)

def op140 : Instr := promote (.sub 297 12 296)
def hint140 : Cert.Hint := ⟨297, [[1, 2, 3, 4, 5, 6, 7, 8, 9, 10]], true⟩
def s140 := Cert.save (Cert.next paymentV2 s139 op140) hint140
theorem check140 : Cert.Covers paymentV2 s139 [op140] s140 :=
  Cert.certify paymentV2 s139 op140 hint140 (Eq.refl true)

def op141 : Instr := promote (.pma 298 0 265 266 269 272 275)
def hint141 : Cert.Hint := ⟨298, [[3, 3, 3, 3, 3, 3, 3, 3, 3, 3]], true⟩
def s141 := Cert.save (Cert.next paymentV2 s140 op141) hint141
theorem check141 : Cert.Covers paymentV2 s140 [op141] s141 :=
  Cert.certify paymentV2 s140 op141 hint141 (Eq.refl true)

def op142 : Instr := promote (.pma 299 0 265 278 281 284 287)
def hint142 : Cert.Hint := ⟨299, [[3, 3, 3, 3, 3, 3, 3, 3, 3, 3]], true⟩
def s142 := Cert.save (Cert.next paymentV2 s141 op142) hint142
theorem check142 : Cert.Covers paymentV2 s141 [op142] s142 :=
  Cert.certify paymentV2 s141 op142 hint142 (Eq.refl true)

def op143 : Instr := promote (.pma 300 0 265 290 293 267 270)
def hint143 : Cert.Hint := ⟨300, [[3, 5, 7, 9, 11, 13, 15, 17, 19, 21]], true⟩
def s143 := Cert.save (Cert.next paymentV2 s142 op143) hint143
theorem check143 : Cert.Covers paymentV2 s142 [op143] s143 :=
  Cert.certify paymentV2 s142 op143 hint143 (Eq.refl true)

def op144 : Instr := promote (.pma 301 0 265 273 276 279 282)
def hint144 : Cert.Hint := ⟨301, [[3, 5, 7, 9, 11, 13, 15, 17, 19, 21]], true⟩
def s144 := Cert.save (Cert.next paymentV2 s143 op144) hint144
theorem check144 : Cert.Covers paymentV2 s143 [op144] s144 :=
  Cert.certify paymentV2 s143 op144 hint144 (Eq.refl true)

def op145 : Instr := promote (.pma 302 0 265 285 288 291 294)
def hint145 : Cert.Hint := ⟨302, [[3, 5, 7, 9, 11, 13, 15, 17, 19, 21]], true⟩
def s145 := Cert.save (Cert.next paymentV2 s144 op145) hint145
theorem check145 : Cert.Covers paymentV2 s144 [op145] s145 :=
  Cert.certify paymentV2 s144 op145 hint145 (Eq.refl true)

def op146 : Instr := promote (.pma 303 0 265 268 271 274 277)
def hint146 : Cert.Hint := ⟨303, [[3, 3, 3, 3, 3, 3, 3, 3, 3, 3]], true⟩
def s146 := Cert.save (Cert.next paymentV2 s145 op146) hint146
theorem check146 : Cert.Covers paymentV2 s145 [op146] s146 :=
  Cert.certify paymentV2 s145 op146 hint146 (Eq.refl true)

def op147 : Instr := promote (.pma 304 0 265 280 283 286 289)
def hint147 : Cert.Hint := ⟨304, [[3, 3, 3, 3, 3, 3, 3, 3, 3, 3]], true⟩
def s147 := Cert.save (Cert.next paymentV2 s146 op147) hint147
theorem check147 : Cert.Covers paymentV2 s146 [op147] s147 :=
  Cert.certify paymentV2 s146 op147 hint147 (Eq.refl true)

def op148 : Instr := promote (.pma 305 0 265 292 295 297 39)
def hint148 : Cert.Hint := ⟨305, [[3, 3, 4, 5, 6, 7, 8, 9, 10, 11]], true⟩
def s148 := Cert.save (Cert.next paymentV2 s147 op148) hint148
theorem check148 : Cert.Covers paymentV2 s147 [op148] s148 :=
  Cert.certify paymentV2 s147 op148 hint148 (Eq.refl true)

def op149 : Instr := promote (.mul 306 265 63)
def hint149 : Cert.Hint := ⟨306, [[2, 2, 2, 2, 2, 2, 2, 2, 2, 2]], true⟩
def s149 := Cert.save (Cert.next paymentV2 s148 op149) hint149
theorem check149 : Cert.Covers paymentV2 s148 [op149] s149 :=
  Cert.certify paymentV2 s148 op149 hint149 (Eq.refl true)

def op150 : Instr := promote (.mul 307 142 149)
def hint150 : Cert.Hint := ⟨307, [[1, 1, 1, 1, 1, 1, 1, 1, 1, 1]], true⟩
def s150 := Cert.save (Cert.next paymentV2 s149 op150) hint150
theorem check150 : Cert.Covers paymentV2 s149 [op150] s150 :=
  Cert.certify paymentV2 s149 op150 hint150 (Eq.refl true)

def op151 : Instr := promote (.sqsub 308 12)
def hint151 : Cert.Hint := ⟨308, [[2, 2, 2, 2, 2, 2, 2, 2, 2, 2]], true⟩
def s151 := Cert.save (Cert.next paymentV2 s150 op151) hint151
theorem check151 : Cert.Covers paymentV2 s150 [op151] s151 :=
  Cert.certify paymentV2 s150 op151 hint151 (Eq.refl true)

def op152 : Instr := promote (.sqsub 309 13)
def hint152 : Cert.Hint := ⟨309, [[2, 2, 2, 2, 2, 2, 2, 2, 2, 2]], true⟩
def s152 := Cert.save (Cert.next paymentV2 s151 op152) hint152
theorem check152 : Cert.Covers paymentV2 s151 [op152] s152 :=
  Cert.certify paymentV2 s151 op152 hint152 (Eq.refl true)

def op153 : Instr := promote (.sqsub 310 14)
def hint153 : Cert.Hint := ⟨310, [[2, 2, 2, 2, 2, 2, 2, 2, 2, 2]], true⟩
def s153 := Cert.save (Cert.next paymentV2 s152 op153) hint153
theorem check153 : Cert.Covers paymentV2 s152 [op153] s153 :=
  Cert.certify paymentV2 s152 op153 hint153 (Eq.refl true)

theorem block10 : Cert.Covers paymentV2 s137 (upgrade packed8) s153 :=
  (Cert.join (Cert.join (Cert.join (Cert.join check138 check139) (Cert.join check140 check141)) (Cert.join (Cert.join check142 check143) (Cert.join check144 check145))) (Cert.join (Cert.join (Cert.join check146 check147) (Cert.join check148 check149)) (Cert.join (Cert.join check150 check151) (Cert.join check152 check153))))
end StarkGen.Bytecode.Payment.W2
