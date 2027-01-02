import StarkGen.Bytecode.WalkV2_packed12
import StarkGen.Bytecode.WalkCertificate

-- Checked by payment_walk.py against the hints and PaymentData.
namespace StarkGen.Bytecode.Payment.W2
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

def op218 : Instr := promote (.mul 405 369 385)
def hint218 : Cert.Hint := ⟨405, [[2, 2, 2, 2, 2, 2, 1, 1, 1, 1]], true⟩
def s218 := Cert.save (Cert.next paymentV2 s217 op218) hint218
theorem check218 : Cert.Covers paymentV2 s217 [op218] s218 :=
  Cert.certify paymentV2 s217 op218 hint218 (Eq.refl true)

def op219 : Instr := promote (.sub 406 405 400)
def hint219 : Cert.Hint := ⟨406, [[2, 2, 2, 2, 2, 2, 1, 1, 1, 1]], true⟩
def s219 := Cert.save (Cert.next paymentV2 s218 op219) hint219
theorem check219 : Cert.Covers paymentV2 s218 [op219] s219 :=
  Cert.certify paymentV2 s218 op219 hint219 (Eq.refl true)

def op220 : Instr := promote (.fma 407 143 406 395)
def hint220 : Cert.Hint := ⟨407, [[2, 2, 2, 2, 2, 2, 2, 2, 2, 2]], true⟩
def s220 := Cert.save (Cert.next paymentV2 s219 op220) hint220
theorem check220 : Cert.Covers paymentV2 s219 [op220] s220 :=
  Cert.certify paymentV2 s219 op220 hint220 (Eq.refl true)

def op221 : Instr := promote (.mul 408 369 386)
def hint221 : Cert.Hint := ⟨408, [[2, 2, 2, 2, 2, 2, 1, 1, 1, 1]], true⟩
def s221 := Cert.save (Cert.next paymentV2 s220 op221) hint221
theorem check221 : Cert.Covers paymentV2 s220 [op221] s221 :=
  Cert.certify paymentV2 s220 op221 hint221 (Eq.refl true)

def op222 : Instr := promote (.sub 409 408 401)
def hint222 : Cert.Hint := ⟨409, [[2, 2, 2, 2, 2, 2, 1, 1, 1, 1]], true⟩
def s222 := Cert.save (Cert.next paymentV2 s221 op222) hint222
theorem check222 : Cert.Covers paymentV2 s221 [op222] s222 :=
  Cert.certify paymentV2 s221 op222 hint222 (Eq.refl true)

def op223 : Instr := promote (.fma 410 143 409 398)
def hint223 : Cert.Hint := ⟨410, [[2, 2, 2, 2, 2, 2, 2, 2, 2, 2]], true⟩
def s223 := Cert.save (Cert.next paymentV2 s222 op223) hint223
theorem check223 : Cert.Covers paymentV2 s222 [op223] s223 :=
  Cert.certify paymentV2 s222 op223 hint223 (Eq.refl true)

def op224 : Instr := promote (.pack4 411 370 371 372 373)
def hint224 : Cert.Hint := ⟨411, [[1, 1, 1, 1, 1, 1, 0, 0, 0, 0]], true⟩
def s224 := Cert.save (Cert.next paymentV2 s223 op224) hint224
theorem check224 : Cert.Covers paymentV2 s223 [op224] s224 :=
  Cert.certify paymentV2 s223 op224 hint224 (Eq.refl true)

def op225 : Instr := promote (.pack4 412 374 375 376 377)
def hint225 : Cert.Hint := ⟨412, [[1, 1, 1, 1, 1, 1, 0, 0, 0, 0]], true⟩
def s225 := Cert.save (Cert.next paymentV2 s224 op225) hint225
theorem check225 : Cert.Covers paymentV2 s224 [op225] s225 :=
  Cert.certify paymentV2 s224 op225 hint225 (Eq.refl true)

def op226 : Instr := promote (.pack4 413 378 379 0 0)
def hint226 : Cert.Hint := ⟨413, [[1, 1, 1, 1, 1, 1, 0, 0, 0, 0]], true⟩
def s226 := Cert.save (Cert.next paymentV2 s225 op226) hint226
theorem check226 : Cert.Covers paymentV2 s225 [op226] s226 :=
  Cert.certify paymentV2 s225 op226 hint226 (Eq.refl true)

def op227 : Instr := promote (.mul 414 380 381)
def hint227 : Cert.Hint := ⟨414, [[2, 2, 2, 2, 2, 2, 1, 1, 1, 1]], true⟩
def s227 := Cert.save (Cert.next paymentV2 s226 op227) hint227
theorem check227 : Cert.Covers paymentV2 s226 [op227] s227 :=
  Cert.certify paymentV2 s226 op227 hint227 (Eq.refl true)

def op228 : Instr := promote (.sub 415 414 411)
def hint228 : Cert.Hint := ⟨415, [[2, 2, 2, 2, 2, 2, 1, 1, 1, 1]], true⟩
def s228 := Cert.save (Cert.next paymentV2 s227 op228) hint228
theorem check228 : Cert.Covers paymentV2 s227 [op228] s228 :=
  Cert.certify paymentV2 s227 op228 hint228 (Eq.refl true)

def op229 : Instr := promote (.fma 416 155 415 404)
def hint229 : Cert.Hint := ⟨416, [[2, 2, 2, 2, 2, 2, 2, 2, 2, 2]], true⟩
def s229 := Cert.save (Cert.next paymentV2 s228 op229) hint229
theorem check229 : Cert.Covers paymentV2 s228 [op229] s229 :=
  Cert.certify paymentV2 s228 op229 hint229 (Eq.refl true)

def op230 : Instr := promote (.mul 417 380 382)
def hint230 : Cert.Hint := ⟨417, [[2, 2, 2, 2, 2, 2, 1, 1, 1, 1]], true⟩
def s230 := Cert.save (Cert.next paymentV2 s229 op230) hint230
theorem check230 : Cert.Covers paymentV2 s229 [op230] s230 :=
  Cert.certify paymentV2 s229 op230 hint230 (Eq.refl true)

def op231 : Instr := promote (.sub 418 417 412)
def hint231 : Cert.Hint := ⟨418, [[2, 2, 2, 2, 2, 2, 1, 1, 1, 1]], true⟩
def s231 := Cert.save (Cert.next paymentV2 s230 op231) hint231
theorem check231 : Cert.Covers paymentV2 s230 [op231] s231 :=
  Cert.certify paymentV2 s230 op231 hint231 (Eq.refl true)

def op232 : Instr := promote (.fma 419 155 418 407)
def hint232 : Cert.Hint := ⟨419, [[2, 2, 2, 2, 2, 2, 2, 2, 2, 2]], true⟩
def s232 := Cert.save (Cert.next paymentV2 s231 op232) hint232
theorem check232 : Cert.Covers paymentV2 s231 [op232] s232 :=
  Cert.certify paymentV2 s231 op232 hint232 (Eq.refl true)

def op233 : Instr := promote (.mul 420 380 383)
def hint233 : Cert.Hint := ⟨420, [[2, 2, 2, 2, 2, 2, 1, 1, 1, 1]], true⟩
def s233 := Cert.save (Cert.next paymentV2 s232 op233) hint233
theorem check233 : Cert.Covers paymentV2 s232 [op233] s233 :=
  Cert.certify paymentV2 s232 op233 hint233 (Eq.refl true)

theorem block15 : Cert.Covers paymentV2 s217 (upgrade packed13) s233 :=
  (Cert.join (Cert.join (Cert.join (Cert.join check218 check219) (Cert.join check220 check221)) (Cert.join (Cert.join check222 check223) (Cert.join check224 check225))) (Cert.join (Cert.join (Cert.join check226 check227) (Cert.join check228 check229)) (Cert.join (Cert.join check230 check231) (Cert.join check232 check233))))
end StarkGen.Bytecode.Payment.W2
