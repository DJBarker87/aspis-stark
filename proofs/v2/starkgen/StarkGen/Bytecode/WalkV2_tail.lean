import StarkGen.Bytecode.WalkV2_emit
import StarkGen.Bytecode.WalkCertificate

-- Checked by payment_walk.py against the hints and PaymentData.
namespace StarkGen.Bytecode.Payment.W2
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

def op288 : Instr := .ldch 446 15
def hint288 : Cert.Hint := ⟨446, [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0]], false⟩
def s288 := Cert.save (Cert.next paymentV2 s287 op288) hint288
theorem check288 : Cert.Covers paymentV2 s287 [op288] s288 :=
  Cert.certify paymentV2 s287 op288 hint288 (Eq.refl true)

def op289 : Instr := .sqr 447 446
def hint289 : Cert.Hint := ⟨447, [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0]], false⟩
def s289 := Cert.save (Cert.next paymentV2 s288 op289) hint289
theorem check289 : Cert.Covers paymentV2 s288 [op289] s289 :=
  Cert.certify paymentV2 s288 op289 hint289 (Eq.refl true)

def op290 : Instr := .sub 448 1 439
def hint290 : Cert.Hint := ⟨448, [[1, 1, 1, 1, 1, 1, 1, 1, 1, 1]], false⟩
def s290 := Cert.save (Cert.next paymentV2 s289 op290) hint290
theorem check290 : Cert.Covers paymentV2 s289 [op290] s290 :=
  Cert.certify paymentV2 s289 op290 hint290 (Eq.refl true)

def op291 : Instr := .fma 449 447 448 446
def hint291 : Cert.Hint := ⟨449, [[1, 1, 1, 1, 1, 1, 1, 1, 1, 1]], false⟩
def s291 := Cert.save (Cert.next paymentV2 s290 op291) hint291
theorem check291 : Cert.Covers paymentV2 s290 [op291] s291 :=
  Cert.certify paymentV2 s290 op291 hint291 (Eq.refl true)

def op292 : Instr := .fma 450 447 78 77
def hint292 : Cert.Hint := ⟨450, [[1, 1, 1, 1, 1, 1, 1, 1, 1, 1]], false⟩
def s292 := Cert.save (Cert.next paymentV2 s291 op292) hint292
theorem check292 : Cert.Covers paymentV2 s291 [op292] s292 :=
  Cert.certify paymentV2 s291 op292 hint292 (Eq.refl true)

def op293 : Instr := .mul 451 449 450
def hint293 : Cert.Hint := ⟨451, [[2, 2, 2, 2, 2, 2, 2, 2, 2, 2]], false⟩
def s293 := Cert.save (Cert.next paymentV2 s292 op293) hint293
theorem check293 : Cert.Covers paymentV2 s292 [op293] s293 :=
  Cert.certify paymentV2 s292 op293 hint293 (Eq.refl true)

def op294 : Instr := .emitsum 451
def hint294 : Cert.Hint := ⟨0, [], true⟩
def s294 := Cert.save (Cert.next paymentV2 s293 op294) hint294
theorem check294 : Cert.Covers paymentV2 s293 [op294] s294 :=
  Cert.certify paymentV2 s293 op294 hint294 (Eq.refl true)

theorem block20 : Cert.Covers paymentV2 s287 tail s294 :=
  (Cert.join (Cert.join (Cert.join check288 check289) (Cert.join check290 check291)) (Cert.join (Cert.join check292 check293) check294))

theorem certified : Cert.Covers paymentV2 Cert.start paymentV2.code s294 :=
  (Cert.join (Cert.join (Cert.join (Cert.join (Cert.join block0 block1) middleSaved) block18) block19) block20)

#print axioms certified
end StarkGen.Bytecode.Payment.W2
