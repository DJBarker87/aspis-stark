import StarkGen.Bytecode.WalkV1_emit
import StarkGen.Bytecode.WalkCertificate

-- Checked by payment_walk.py against the hints and PaymentData.
namespace StarkGen.Bytecode.Payment.W1
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

def op289 : Instr := .ldch 446 15
def hint289 : Cert.Hint := ⟨446, [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0]], false⟩
def s289 := Cert.save (Cert.next payment_description s288 op289) hint289
theorem check289 : Cert.Covers payment_description s288 [op289] s289 :=
  Cert.certify payment_description s288 op289 hint289 (Eq.refl true)

def op290 : Instr := .sqr 447 446
def hint290 : Cert.Hint := ⟨447, [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0]], false⟩
def s290 := Cert.save (Cert.next payment_description s289 op290) hint290
theorem check290 : Cert.Covers payment_description s289 [op290] s290 :=
  Cert.certify payment_description s289 op290 hint290 (Eq.refl true)

def op291 : Instr := .sub 448 1 439
def hint291 : Cert.Hint := ⟨448, [[1, 1, 1, 1, 1, 1, 1, 1, 1, 1]], false⟩
def s291 := Cert.save (Cert.next payment_description s290 op291) hint291
theorem check291 : Cert.Covers payment_description s290 [op291] s291 :=
  Cert.certify payment_description s290 op291 hint291 (Eq.refl true)

def op292 : Instr := .fma 449 447 448 446
def hint292 : Cert.Hint := ⟨449, [[1, 1, 1, 1, 1, 1, 1, 1, 1, 1]], false⟩
def s292 := Cert.save (Cert.next payment_description s291 op292) hint292
theorem check292 : Cert.Covers payment_description s291 [op292] s292 :=
  Cert.certify payment_description s291 op292 hint292 (Eq.refl true)

def op293 : Instr := .fma 450 447 78 77
def hint293 : Cert.Hint := ⟨450, [[1, 1, 1, 1, 1, 1, 1, 1, 1, 1]], false⟩
def s293 := Cert.save (Cert.next payment_description s292 op293) hint293
theorem check293 : Cert.Covers payment_description s292 [op293] s293 :=
  Cert.certify payment_description s292 op293 hint293 (Eq.refl true)

def op294 : Instr := .mul 451 449 450
def hint294 : Cert.Hint := ⟨451, [[2, 2, 2, 2, 2, 2, 2, 2, 2, 2]], false⟩
def s294 := Cert.save (Cert.next payment_description s293 op294) hint294
theorem check294 : Cert.Covers payment_description s293 [op294] s294 :=
  Cert.certify payment_description s293 op294 hint294 (Eq.refl true)

def op295 : Instr := .emitsum 451
def hint295 : Cert.Hint := ⟨0, [], true⟩
def s295 := Cert.save (Cert.next payment_description s294 op295) hint295
theorem check295 : Cert.Covers payment_description s294 [op295] s295 :=
  Cert.certify payment_description s294 op295 hint295 (Eq.refl true)

theorem block20 : Cert.Covers payment_description s288 tail s295 :=
  (Cert.join (Cert.join (Cert.join check289 check290) (Cert.join check291 check292)) (Cert.join (Cert.join check293 check294) check295))

theorem certified : Cert.Covers payment_description Cert.start payment_description.code s295 :=
  (Cert.join (Cert.join (Cert.join (Cert.join (Cert.join block0 block1) middleSaved) block18) block19) block20)

#print axioms certified
end StarkGen.Bytecode.Payment.W1
