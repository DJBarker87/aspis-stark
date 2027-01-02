import StarkGen.Bytecode.WalkV1_packed13
import StarkGen.Bytecode.WalkCertificate

-- Checked by payment_walk.py against the hints and PaymentData.
namespace StarkGen.Bytecode.Payment.W1
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

def op235 : Instr := .sub 421 420 413
def hint235 : Cert.Hint := ⟨421, [[2, 2, 2, 2, 2, 2, 1, 1, 1, 1]], true⟩
def s235 := Cert.save (Cert.next payment_description s234 op235) hint235
theorem check235 : Cert.Covers payment_description s234 [op235] s235 :=
  Cert.certify payment_description s234 op235 hint235 (Eq.refl true)

def op236 : Instr := .fma 422 155 421 410
def hint236 : Cert.Hint := ⟨422, [[2, 2, 2, 2, 2, 2, 2, 2, 2, 2]], true⟩
def s236 := Cert.save (Cert.next payment_description s235 op236) hint236
theorem check236 : Cert.Covers payment_description s235 [op236] s236 :=
  Cert.certify payment_description s235 op236 hint236 (Eq.refl true)

def op237 : Instr := .ldpub 423 42
def hint237 : Cert.Hint := ⟨423, [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0]], true⟩
def s237 := Cert.save (Cert.next payment_description s236 op237) hint237
theorem check237 : Cert.Covers payment_description s236 [op237] s237 :=
  Cert.certify payment_description s236 op237 hint237 (Eq.refl true)

def op238 : Instr := .sub 424 9 423
def hint238 : Cert.Hint := ⟨424, [[1, 1, 1, 1, 1, 1, 1, 1, 1, 1]], true⟩
def s238 := Cert.save (Cert.next payment_description s237 op238) hint238
theorem check238 : Cert.Covers payment_description s237 [op238] s238 :=
  Cert.certify payment_description s237 op238 hint238 (Eq.refl true)

def op239 : Instr := .mul 425 81 155
def hint239 : Cert.Hint := ⟨425, [[1, 1, 1, 1, 1, 1, 1, 1, 1, 1]], true⟩
def s239 := Cert.save (Cert.next payment_description s238 op239) hint239
theorem check239 : Cert.Covers payment_description s238 [op239] s239 :=
  Cert.certify payment_description s238 op239 hint239 (Eq.refl true)

def op240 : Instr := .mul 426 425 424
def hint240 : Cert.Hint := ⟨426, [[2, 2, 2, 2, 2, 2, 2, 2, 2, 2]], true⟩
def s240 := Cert.save (Cert.next payment_description s239 op240) hint240
theorem check240 : Cert.Covers payment_description s239 [op240] s240 :=
  Cert.certify payment_description s239 op240 hint240 (Eq.refl true)

def op241 : Instr := .mul 427 110 155
def hint241 : Cert.Hint := ⟨427, [[1, 1, 1, 1, 1, 1, 1, 1, 1, 1]], true⟩
def s241 := Cert.save (Cert.next payment_description s240 op241) hint241
theorem check241 : Cert.Covers payment_description s240 [op241] s241 :=
  Cert.certify payment_description s240 op241 hint241 (Eq.refl true)

def op242 : Instr := .mul 428 427 424
def hint242 : Cert.Hint := ⟨428, [[2, 2, 2, 2, 2, 2, 2, 2, 2, 2]], true⟩
def s242 := Cert.save (Cert.next payment_description s241 op242) hint242
theorem check242 : Cert.Covers payment_description s241 [op242] s242 :=
  Cert.certify payment_description s241 op242 hint242 (Eq.refl true)

def op243 : Instr := .mul 429 107 155
def hint243 : Cert.Hint := ⟨429, [[1, 1, 1, 1, 1, 1, 1, 1, 1, 1]], true⟩
def s243 := Cert.save (Cert.next payment_description s242 op243) hint243
theorem check243 : Cert.Covers payment_description s242 [op243] s243 :=
  Cert.certify payment_description s242 op243 hint243 (Eq.refl true)

def op244 : Instr := .mul 430 429 424
def hint244 : Cert.Hint := ⟨430, [[2, 2, 2, 2, 2, 2, 2, 2, 2, 2]], true⟩
def s244 := Cert.save (Cert.next payment_description s243 op244) hint244
theorem check244 : Cert.Covers payment_description s243 [op244] s244 :=
  Cert.certify payment_description s243 op244 hint244 (Eq.refl true)

def op245 : Instr := .ldpub 431 43
def hint245 : Cert.Hint := ⟨431, [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0]], true⟩
def s245 := Cert.save (Cert.next payment_description s244 op245) hint245
theorem check245 : Cert.Covers payment_description s244 [op245] s245 :=
  Cert.certify payment_description s244 op245 hint245 (Eq.refl true)

def op246 : Instr := .sub 432 12 431
def hint246 : Cert.Hint := ⟨432, [[1, 1, 1, 1, 1, 1, 1, 1, 1, 1]], true⟩
def s246 := Cert.save (Cert.next payment_description s245 op246) hint246
theorem check246 : Cert.Covers payment_description s245 [op246] s246 :=
  Cert.certify payment_description s245 op246 hint246 (Eq.refl true)

def op247 : Instr := .mul 433 142 145
def hint247 : Cert.Hint := ⟨433, [[1, 1, 1, 1, 1, 1, 1, 1, 1, 1]], true⟩
def s247 := Cert.save (Cert.next payment_description s246 op247) hint247
theorem check247 : Cert.Covers payment_description s246 [op247] s247 :=
  Cert.certify payment_description s246 op247 hint247 (Eq.refl true)

def op248 : Instr := .mul 434 433 432
def hint248 : Cert.Hint := ⟨434, [[2, 2, 2, 2, 2, 2, 2, 2, 2, 2]], true⟩
def s248 := Cert.save (Cert.next payment_description s247 op248) hint248
theorem check248 : Cert.Covers payment_description s247 [op248] s248 :=
  Cert.certify payment_description s247 op248 hint248 (Eq.refl true)

def op249 : Instr := .sel 435 0 430 434
def hint249 : Cert.Hint := ⟨435, [[2, 2, 2, 2, 2, 2, 2, 2, 2, 2]], true⟩
def s249 := Cert.save (Cert.next payment_description s248 op249) hint249
theorem check249 : Cert.Covers payment_description s248 [op249] s249 :=
  Cert.certify payment_description s248 op249 hint249 (Eq.refl true)

def op250 : Instr := .add 436 428 435
def hint250 : Cert.Hint := ⟨436, [[2, 2, 2, 2, 2, 2, 2, 2, 2, 2]], true⟩
def s250 := Cert.save (Cert.next payment_description s249 op250) hint250
theorem check250 : Cert.Covers payment_description s249 [op250] s250 :=
  Cert.certify payment_description s249 op250 hint250 (Eq.refl true)

theorem block16 : Cert.Covers payment_description s234 packed14 s250 :=
  (Cert.join (Cert.join (Cert.join (Cert.join check235 check236) (Cert.join check237 check238)) (Cert.join (Cert.join check239 check240) (Cert.join check241 check242))) (Cert.join (Cert.join (Cert.join check243 check244) (Cert.join check245 check246)) (Cert.join (Cert.join check247 check248) (Cert.join check249 check250))))
end StarkGen.Bytecode.Payment.W1
