import StarkGen.Bytecode.PaymentV2
import StarkGen.Bytecode.WalkCertificate

-- Checked by payment_walk.py against the hints and PaymentData.
namespace StarkGen.Bytecode.Payment.W1
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

def op1 : Instr := .ldcols 2 0 24 0
def hint1 : Cert.Hint := ⟨2, (List.replicate 24 [1, 1, 1, 1, 1, 1, 1, 1, 1, 1]), false⟩
def s1 := Cert.save (Cert.next payment_description Cert.start op1) hint1
theorem check1 : Cert.Covers payment_description Cert.start [op1] s1 :=
  Cert.certify payment_description Cert.start op1 hint1 (Eq.refl true)

def op2 : Instr := .ldcols 26 24 3 0
def hint2 : Cert.Hint := ⟨26, (List.replicate 3 [1, 1, 1, 1, 1, 1, 1, 1, 1, 1]), false⟩
def s2 := Cert.save (Cert.next payment_description s1 op2) hint2
theorem check2 : Cert.Covers payment_description s1 [op2] s2 :=
  Cert.certify payment_description s1 op2 hint2 (Eq.refl true)

def op3 : Instr := .ldcols 29 0 24 1
def hint3 : Cert.Hint := ⟨29, (List.replicate 24 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10]), false⟩
def s3 := Cert.save (Cert.next payment_description s2 op3) hint3
theorem check3 : Cert.Covers payment_description s2 [op3] s3 :=
  Cert.certify payment_description s2 op3 hint3 (Eq.refl true)

def op4 : Instr := .ldcols 53 0 24 2
def hint4 : Cert.Hint := ⟨53, (List.replicate 24 [1, 1, 1, 1, 1, 1, 1, 1, 1, 1]), false⟩
def s4 := Cert.save (Cert.next payment_description s3 op4) hint4
theorem check4 : Cert.Covers payment_description s3 [op4] s4 :=
  Cert.certify payment_description s3 op4 hint4 (Eq.refl true)

def op5 : Instr := .ldcol 77 27 0
def hint5 : Cert.Hint := ⟨77, [[1, 1, 1, 1, 1, 1, 1, 1, 1, 1]], false⟩
def s5 := Cert.save (Cert.next payment_description s4 op5) hint5
theorem check5 : Cert.Covers payment_description s4 [op5] s5 :=
  Cert.certify payment_description s4 op5 hint5 (Eq.refl true)

def op6 : Instr := .ldcol 78 28 0
def hint6 : Cert.Hint := ⟨78, [[1, 1, 1, 1, 1, 1, 1, 1, 1, 1]], false⟩
def s6 := Cert.save (Cert.next payment_description s5 op6) hint6
theorem check6 : Cert.Covers payment_description s5 [op6] s6 :=
  Cert.certify payment_description s5 op6 hint6 (Eq.refl true)

def op7 : Instr := .selprod 79 0 6
def hint7 : Cert.Hint := ⟨79, (List.replicate 64 [1, 1, 1, 1, 1, 1, 0, 0, 0, 0]), false⟩
def s7 := Cert.save (Cert.next payment_description s6 op7) hint7
theorem check7 : Cert.Covers payment_description s6 [op7] s7 :=
  Cert.certify payment_description s6 op7 hint7 (Eq.refl true)

def op8 : Instr := .selprod 143 6 4
def hint8 : Cert.Hint := ⟨143, (List.replicate 16 [0, 0, 0, 0, 0, 0, 1, 1, 1, 1]), false⟩
def s8 := Cert.save (Cert.next payment_description s7 op8) hint8
theorem check8 : Cert.Covers payment_description s7 [op8] s8 :=
  Cert.certify payment_description s7 op8 hint8 (Eq.refl true)

theorem block0 : Cert.Covers payment_description Cert.start loads s8 :=
  (Cert.join (Cert.join (Cert.join check1 check2) (Cert.join check3 check4)) (Cert.join (Cert.join check5 check6) (Cert.join check7 check8)))
end StarkGen.Bytecode.Payment.W1
