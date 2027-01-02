import StarkGen.Bytecode.WalkV2_packed13
import StarkGen.Bytecode.WalkCertificate

-- Checked by payment_walk.py against the hints and PaymentData.
namespace StarkGen.Bytecode.Payment.W2
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

def op234 : Instr := promote (.sub 421 420 413)
def hint234 : Cert.Hint := ⟨421, [[2, 2, 2, 2, 2, 2, 1, 1, 1, 1]], true⟩
def s234 := Cert.save (Cert.next paymentV2 s233 op234) hint234
theorem check234 : Cert.Covers paymentV2 s233 [op234] s234 :=
  Cert.certify paymentV2 s233 op234 hint234 (Eq.refl true)

def op235 : Instr := promote (.fma 422 155 421 410)
def hint235 : Cert.Hint := ⟨422, [[2, 2, 2, 2, 2, 2, 2, 2, 2, 2]], true⟩
def s235 := Cert.save (Cert.next paymentV2 s234 op235) hint235
theorem check235 : Cert.Covers paymentV2 s234 [op235] s235 :=
  Cert.certify paymentV2 s234 op235 hint235 (Eq.refl true)

def op236 : Instr := promote (.ldpub 423 42)
def hint236 : Cert.Hint := ⟨423, [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0]], true⟩
def s236 := Cert.save (Cert.next paymentV2 s235 op236) hint236
theorem check236 : Cert.Covers paymentV2 s235 [op236] s236 :=
  Cert.certify paymentV2 s235 op236 hint236 (Eq.refl true)

def op237 : Instr := promote (.sub 424 9 423)
def hint237 : Cert.Hint := ⟨424, [[1, 1, 1, 1, 1, 1, 1, 1, 1, 1]], true⟩
def s237 := Cert.save (Cert.next paymentV2 s236 op237) hint237
theorem check237 : Cert.Covers paymentV2 s236 [op237] s237 :=
  Cert.certify paymentV2 s236 op237 hint237 (Eq.refl true)

def op238 : Instr := promote (.mul 425 81 155)
def hint238 : Cert.Hint := ⟨425, [[1, 1, 1, 1, 1, 1, 1, 1, 1, 1]], true⟩
def s238 := Cert.save (Cert.next paymentV2 s237 op238) hint238
theorem check238 : Cert.Covers paymentV2 s237 [op238] s238 :=
  Cert.certify paymentV2 s237 op238 hint238 (Eq.refl true)

def op239 : Instr := promote (.mul 426 425 424)
def hint239 : Cert.Hint := ⟨426, [[2, 2, 2, 2, 2, 2, 2, 2, 2, 2]], true⟩
def s239 := Cert.save (Cert.next paymentV2 s238 op239) hint239
theorem check239 : Cert.Covers paymentV2 s238 [op239] s239 :=
  Cert.certify paymentV2 s238 op239 hint239 (Eq.refl true)

def op240 : Instr := promote (.mul 427 110 155)
def hint240 : Cert.Hint := ⟨427, [[1, 1, 1, 1, 1, 1, 1, 1, 1, 1]], true⟩
def s240 := Cert.save (Cert.next paymentV2 s239 op240) hint240
theorem check240 : Cert.Covers paymentV2 s239 [op240] s240 :=
  Cert.certify paymentV2 s239 op240 hint240 (Eq.refl true)

def op241 : Instr := promote (.mul 428 427 424)
def hint241 : Cert.Hint := ⟨428, [[2, 2, 2, 2, 2, 2, 2, 2, 2, 2]], true⟩
def s241 := Cert.save (Cert.next paymentV2 s240 op241) hint241
theorem check241 : Cert.Covers paymentV2 s240 [op241] s241 :=
  Cert.certify paymentV2 s240 op241 hint241 (Eq.refl true)

def op242 : Instr := promote (.mul 429 107 155)
def hint242 : Cert.Hint := ⟨429, [[1, 1, 1, 1, 1, 1, 1, 1, 1, 1]], true⟩
def s242 := Cert.save (Cert.next paymentV2 s241 op242) hint242
theorem check242 : Cert.Covers paymentV2 s241 [op242] s242 :=
  Cert.certify paymentV2 s241 op242 hint242 (Eq.refl true)

def op243 : Instr := promote (.mul 430 429 424)
def hint243 : Cert.Hint := ⟨430, [[2, 2, 2, 2, 2, 2, 2, 2, 2, 2]], true⟩
def s243 := Cert.save (Cert.next paymentV2 s242 op243) hint243
theorem check243 : Cert.Covers paymentV2 s242 [op243] s243 :=
  Cert.certify paymentV2 s242 op243 hint243 (Eq.refl true)

def op244 : Instr := promote (.ldpub 431 43)
def hint244 : Cert.Hint := ⟨431, [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0]], true⟩
def s244 := Cert.save (Cert.next paymentV2 s243 op244) hint244
theorem check244 : Cert.Covers paymentV2 s243 [op244] s244 :=
  Cert.certify paymentV2 s243 op244 hint244 (Eq.refl true)

def op245 : Instr := promote (.sub 432 12 431)
def hint245 : Cert.Hint := ⟨432, [[1, 1, 1, 1, 1, 1, 1, 1, 1, 1]], true⟩
def s245 := Cert.save (Cert.next paymentV2 s244 op245) hint245
theorem check245 : Cert.Covers paymentV2 s244 [op245] s245 :=
  Cert.certify paymentV2 s244 op245 hint245 (Eq.refl true)

def op246 : Instr := promote (.mul 433 142 145)
def hint246 : Cert.Hint := ⟨433, [[1, 1, 1, 1, 1, 1, 1, 1, 1, 1]], true⟩
def s246 := Cert.save (Cert.next paymentV2 s245 op246) hint246
theorem check246 : Cert.Covers paymentV2 s245 [op246] s246 :=
  Cert.certify paymentV2 s245 op246 hint246 (Eq.refl true)

def op247 : Instr := promote (.mul 434 433 432)
def hint247 : Cert.Hint := ⟨434, [[2, 2, 2, 2, 2, 2, 2, 2, 2, 2]], true⟩
def s247 := Cert.save (Cert.next paymentV2 s246 op247) hint247
theorem check247 : Cert.Covers paymentV2 s246 [op247] s247 :=
  Cert.certify paymentV2 s246 op247 hint247 (Eq.refl true)

def op248 : Instr := promote (.sel 435 0 430 434)
def hint248 : Cert.Hint := ⟨435, [[2, 2, 2, 2, 2, 2, 2, 2, 2, 2]], true⟩
def s248 := Cert.save (Cert.next paymentV2 s247 op248) hint248
theorem check248 : Cert.Covers paymentV2 s247 [op248] s248 :=
  Cert.certify paymentV2 s247 op248 hint248 (Eq.refl true)

def op249 : Instr := promote (.add 436 428 435)
def hint249 : Cert.Hint := ⟨436, [[2, 2, 2, 2, 2, 2, 2, 2, 2, 2]], true⟩
def s249 := Cert.save (Cert.next paymentV2 s248 op249) hint249
theorem check249 : Cert.Covers paymentV2 s248 [op249] s249 :=
  Cert.certify paymentV2 s248 op249 hint249 (Eq.refl true)

theorem block16 : Cert.Covers paymentV2 s233 (upgrade packed14) s249 :=
  (Cert.join (Cert.join (Cert.join (Cert.join check234 check235) (Cert.join check236 check237)) (Cert.join (Cert.join check238 check239) (Cert.join check240 check241))) (Cert.join (Cert.join (Cert.join check242 check243) (Cert.join check244 check245)) (Cert.join (Cert.join check246 check247) (Cert.join check248 check249))))
end StarkGen.Bytecode.Payment.W2
