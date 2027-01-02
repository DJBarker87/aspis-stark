import StarkGen.Bytecode.WalkV2_packed15
import StarkGen.Bytecode.Upgrade
import StarkGen.Bytecode.Restore
import StarkGen.Bytecode.WalkCertificate

-- Checked by payment_walk.py against the hints and PaymentData.
namespace StarkGen.Bytecode.Payment.W2
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

theorem middleWalk : Cert.Covers paymentV2 s10 packedV2 s251 :=
  by rw [packedV2, packed, upgrade_append, upgrade_append, upgrade_append, upgrade_append, upgrade_append, upgrade_append, upgrade_append, upgrade_append, upgrade_append, upgrade_append, upgrade_append, upgrade_append, upgrade_append, upgrade_append, upgrade_append]; exact (Cert.join (Cert.join (Cert.join (Cert.join (Cert.join (Cert.join (Cert.join (Cert.join (Cert.join (Cert.join (Cert.join (Cert.join (Cert.join (Cert.join (Cert.join block2 block3) block4) block5) block6) block7) block8) block9) block10) block11) block12) block13) block14) block15) block16) block17)
def saved := Cert.restore s10 s251
theorem middleSaved : Cert.Covers paymentV2 s10 packedV2 saved :=
  Cert.restored middleWalk (Eq.refl true)

-- selsum block
def op252 : Instr := .selsum 439 0 79 143
def hint252 : Cert.Hint := ⟨439, [[1, 1, 1, 1, 1, 1, 1, 1, 1, 1]], false⟩
def s252 := Cert.save (Cert.next paymentV2 saved op252) hint252
theorem check252 : Cert.Covers paymentV2 saved [op252] s252 :=
  Cert.certify paymentV2 saved op252 hint252 (Eq.refl true)

def op253 : Instr := .ldchs 440 0 4
def hint253 : Cert.Hint := ⟨440, (List.replicate 4 [0, 0, 0, 0, 0, 0, 0, 0, 0, 0]), false⟩
def s253 := Cert.save (Cert.next paymentV2 s252 op253) hint253
theorem check253 : Cert.Covers paymentV2 s252 [op253] s253 :=
  Cert.certify paymentV2 s252 op253 hint253 (Eq.refl true)

-- logup block
def op254 : Instr := .logup 444 0 2 79 143 439 [⟨440, 441, 77⟩,
  ⟨442, 443, 78⟩]
def hint254 : Cert.Hint := ⟨444, (List.replicate 2 [18, 18, 18, 18, 18, 18, 18, 18, 18, 18]), false⟩
def s254 := Cert.save (Cert.next paymentV2 s253 op254) hint254
theorem check254 : Cert.Covers paymentV2 s253 [op254] s254 :=
  Cert.certify paymentV2 s253 op254 hint254 (Eq.refl true)

theorem block18 : Cert.Covers paymentV2 saved lookup s254 :=
  (Cert.join (Cert.join check252 check253) check254)
end StarkGen.Bytecode.Payment.W2
