import StarkGen.Bytecode.WalkV1_packed12
import StarkGen.Bytecode.WalkCertificate

-- Checked by payment_walk.py against the hints and PaymentData.
namespace StarkGen.Bytecode.Payment.W1
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

def op219 : Instr := .mul 405 369 385
def hint219 : Cert.Hint := ⟨405, [[2, 2, 2, 2, 2, 2, 1, 1, 1, 1]], true⟩
def s219 := Cert.save (Cert.next payment_description s218 op219) hint219
theorem check219 : Cert.Covers payment_description s218 [op219] s219 :=
  Cert.certify payment_description s218 op219 hint219 (Eq.refl true)

def op220 : Instr := .sub 406 405 400
def hint220 : Cert.Hint := ⟨406, [[2, 2, 2, 2, 2, 2, 1, 1, 1, 1]], true⟩
def s220 := Cert.save (Cert.next payment_description s219 op220) hint220
theorem check220 : Cert.Covers payment_description s219 [op220] s220 :=
  Cert.certify payment_description s219 op220 hint220 (Eq.refl true)

def op221 : Instr := .fma 407 143 406 395
def hint221 : Cert.Hint := ⟨407, [[2, 2, 2, 2, 2, 2, 2, 2, 2, 2]], true⟩
def s221 := Cert.save (Cert.next payment_description s220 op221) hint221
theorem check221 : Cert.Covers payment_description s220 [op221] s221 :=
  Cert.certify payment_description s220 op221 hint221 (Eq.refl true)

def op222 : Instr := .mul 408 369 386
def hint222 : Cert.Hint := ⟨408, [[2, 2, 2, 2, 2, 2, 1, 1, 1, 1]], true⟩
def s222 := Cert.save (Cert.next payment_description s221 op222) hint222
theorem check222 : Cert.Covers payment_description s221 [op222] s222 :=
  Cert.certify payment_description s221 op222 hint222 (Eq.refl true)

def op223 : Instr := .sub 409 408 401
def hint223 : Cert.Hint := ⟨409, [[2, 2, 2, 2, 2, 2, 1, 1, 1, 1]], true⟩
def s223 := Cert.save (Cert.next payment_description s222 op223) hint223
theorem check223 : Cert.Covers payment_description s222 [op223] s223 :=
  Cert.certify payment_description s222 op223 hint223 (Eq.refl true)

def op224 : Instr := .fma 410 143 409 398
def hint224 : Cert.Hint := ⟨410, [[2, 2, 2, 2, 2, 2, 2, 2, 2, 2]], true⟩
def s224 := Cert.save (Cert.next payment_description s223 op224) hint224
theorem check224 : Cert.Covers payment_description s223 [op224] s224 :=
  Cert.certify payment_description s223 op224 hint224 (Eq.refl true)

def op225 : Instr := .pack4 411 370 371 372 373
def hint225 : Cert.Hint := ⟨411, [[1, 1, 1, 1, 1, 1, 0, 0, 0, 0]], true⟩
def s225 := Cert.save (Cert.next payment_description s224 op225) hint225
theorem check225 : Cert.Covers payment_description s224 [op225] s225 :=
  Cert.certify payment_description s224 op225 hint225 (Eq.refl true)

def op226 : Instr := .pack4 412 374 375 376 377
def hint226 : Cert.Hint := ⟨412, [[1, 1, 1, 1, 1, 1, 0, 0, 0, 0]], true⟩
def s226 := Cert.save (Cert.next payment_description s225 op226) hint226
theorem check226 : Cert.Covers payment_description s225 [op226] s226 :=
  Cert.certify payment_description s225 op226 hint226 (Eq.refl true)

def op227 : Instr := .pack4 413 378 379 0 0
def hint227 : Cert.Hint := ⟨413, [[1, 1, 1, 1, 1, 1, 0, 0, 0, 0]], true⟩
def s227 := Cert.save (Cert.next payment_description s226 op227) hint227
theorem check227 : Cert.Covers payment_description s226 [op227] s227 :=
  Cert.certify payment_description s226 op227 hint227 (Eq.refl true)

def op228 : Instr := .mul 414 380 381
def hint228 : Cert.Hint := ⟨414, [[2, 2, 2, 2, 2, 2, 1, 1, 1, 1]], true⟩
def s228 := Cert.save (Cert.next payment_description s227 op228) hint228
theorem check228 : Cert.Covers payment_description s227 [op228] s228 :=
  Cert.certify payment_description s227 op228 hint228 (Eq.refl true)

def op229 : Instr := .sub 415 414 411
def hint229 : Cert.Hint := ⟨415, [[2, 2, 2, 2, 2, 2, 1, 1, 1, 1]], true⟩
def s229 := Cert.save (Cert.next payment_description s228 op229) hint229
theorem check229 : Cert.Covers payment_description s228 [op229] s229 :=
  Cert.certify payment_description s228 op229 hint229 (Eq.refl true)

def op230 : Instr := .fma 416 155 415 404
def hint230 : Cert.Hint := ⟨416, [[2, 2, 2, 2, 2, 2, 2, 2, 2, 2]], true⟩
def s230 := Cert.save (Cert.next payment_description s229 op230) hint230
theorem check230 : Cert.Covers payment_description s229 [op230] s230 :=
  Cert.certify payment_description s229 op230 hint230 (Eq.refl true)

def op231 : Instr := .mul 417 380 382
def hint231 : Cert.Hint := ⟨417, [[2, 2, 2, 2, 2, 2, 1, 1, 1, 1]], true⟩
def s231 := Cert.save (Cert.next payment_description s230 op231) hint231
theorem check231 : Cert.Covers payment_description s230 [op231] s231 :=
  Cert.certify payment_description s230 op231 hint231 (Eq.refl true)

def op232 : Instr := .sub 418 417 412
def hint232 : Cert.Hint := ⟨418, [[2, 2, 2, 2, 2, 2, 1, 1, 1, 1]], true⟩
def s232 := Cert.save (Cert.next payment_description s231 op232) hint232
theorem check232 : Cert.Covers payment_description s231 [op232] s232 :=
  Cert.certify payment_description s231 op232 hint232 (Eq.refl true)

def op233 : Instr := .fma 419 155 418 407
def hint233 : Cert.Hint := ⟨419, [[2, 2, 2, 2, 2, 2, 2, 2, 2, 2]], true⟩
def s233 := Cert.save (Cert.next payment_description s232 op233) hint233
theorem check233 : Cert.Covers payment_description s232 [op233] s233 :=
  Cert.certify payment_description s232 op233 hint233 (Eq.refl true)

def op234 : Instr := .mul 420 380 383
def hint234 : Cert.Hint := ⟨420, [[2, 2, 2, 2, 2, 2, 1, 1, 1, 1]], true⟩
def s234 := Cert.save (Cert.next payment_description s233 op234) hint234
theorem check234 : Cert.Covers payment_description s233 [op234] s234 :=
  Cert.certify payment_description s233 op234 hint234 (Eq.refl true)

theorem block15 : Cert.Covers payment_description s218 packed13 s234 :=
  (Cert.join (Cert.join (Cert.join (Cert.join check219 check220) (Cert.join check221 check222)) (Cert.join (Cert.join check223 check224) (Cert.join check225 check226))) (Cert.join (Cert.join (Cert.join check227 check228) (Cert.join check229 check230)) (Cert.join (Cert.join check231 check232) (Cert.join check233 check234))))
end StarkGen.Bytecode.Payment.W1
