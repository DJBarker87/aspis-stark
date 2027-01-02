import StarkGen.FiatShamir.Discharge.Charges
import Sound.Campaign

/-! Integer arithmetic for the registration threshold. The shift amounts
are bounded by M, so every division of W is exact. -/
open V2.Sound Finset
open StarkGen.Bytecode
namespace StarkGen.FiatShamir.Discharge

namespace IntPrice

def A : ℕ := 0x20000001400000078000002301
def E : ℕ := 2^256 - (2^31-1)*A

def V (d : Description) : ℕ :=
  (9*d.shape.n + 2*d.shape.nCols + d.protocol.oodPoints*d.protocol.oodMaxAttempts +
    2*d.protocol.queryBlocks + 31) +
    (d.slotNodes.1 + d.slotNodes.2.1 + d.slotNodes.2.2 +
     3*d.protocol.queries + 3*(d.protocol.queries-1))

def pairs (x : ℕ) := x*(x-1)/2
def j (v : ℕ) := pairs v + v*(v+1)
def deltaA (c : Config) := (c.n-1)*c.n*(1+c.dR)*c.L + (c.f-1)*2*c.f
def deltaB (c : Config) (v : ℕ) := v*c.L*c.copyDeg^2
def M (sq : ℕ) := max 512 sq
def W (k sq : ℕ) := E^k * 2^M sq

def U (c : Config) (v sq : ℕ) :=
  let w := W c.k sq
  (linear c + deltaA c)*A*(w >>> 256) +
    (quadratic c + deltaB c v)*A^2*(w >>> 512) +
    pairs c.L*(c.dO*A)^c.k*2^M sq +
    (c.T₁-1)^c.q*(w >>> sq)

def test (c : Config) (v s : ℕ) : Bool :=
  let sq := s*c.q
  let w := W c.k sq
  decide ((2^92+1)*U c v sq + j v*(w >>> 164) ≤ w >>> 36)

end IntPrice

open IntPrice

def fits128Int (d : Description) : Bool :=
  test (configOf d) (V d) (d.shape.n + d.protocol.logBlowup - 2)

namespace IntPrice

theorem E_pos : 0 < E := by decide

theorem atoms : atom = (A : ℚ) / 2^256 ∧ accepted = (A : ℚ) / E := by
  have ha : ⌈(2:ℚ)^256 / base^5⌉₊ = A := by
    rw [Nat.ceil_eq_iff (show A ≠ 0 by decide)]
    norm_num [base, A]
  have h : atom = (A : ℚ) / 2^256 := by rw [atom, ha]
  exact ⟨h, by rw [accepted, h]; norm_num [E, A, base]⟩

theorem W_pos (k sq : ℕ) : 0 < (W k sq : ℚ) := by
  have := E_pos
  unfold W
  positivity

theorem shift (k sq t : ℕ) (ht : t ≤ M sq) :
    ((W k sq >>> t : ℕ) : ℚ) = W k sq / (2:ℚ)^t := by
  apply (eq_div_iff (by positivity : (2:ℚ)^t ≠ 0)).mpr
  have h : (W k sq >>> t)*2^t = W k sq := by
    unfold W
    rw [Nat.shiftRight_eq_div_pow, ← Nat.sub_add_cancel ht, pow_add, ← mul_assoc,
      Nat.mul_div_cancel _ (by positivity)]
  exact_mod_cast h

theorem price (c : Config) :
    c.withM31.upper =
      (linear c : ℚ)*atom + (quadratic c : ℚ)*atom^2 +
      (pairs c.L : ℚ)*((c.dO : ℚ)*accepted)^c.k +
      (((c.T₁-1 : ℕ) : ℚ)/c.N₁)^c.q := by
  simp [Config.upper, Config.rowUpper, tests, others, Config.rowCost,
    Config.withM31, linear, quadratic, Config.copyDeg, Config.claims,
    pairs, Nat.choose_two_right]
  ring

set_option exponentiation.threshold 512 in
theorem scaled (c : Config) (v s : ℕ) (hs : c.N₁ = 2^s) :
    (U c v (s*c.q) : ℚ) =
      (c.withM31.upper + ((deltaA c : ℚ)*atom + (deltaB c v : ℚ)*atom^2)) *
        W c.k (s*c.q) := by
  let sq := s*c.q
  have hm : 512 ≤ M sq := le_max_left _ _
  have he : (E:ℚ) ≠ 0 := by exact_mod_cast E_pos.ne'
  have ho : ((c.dO:ℚ) * ((A:ℚ) / E))^c.k * W c.k sq =
      ((c.dO:ℚ)*A)^c.k * 2^M sq := by
    rw [← mul_div_assoc, div_pow, W, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow,
      Nat.cast_ofNat, ← mul_assoc, div_mul_cancel₀ _ (pow_ne_zero _ he)]
  rw [price, atoms.2, atoms.1, hs]
  simp only [U, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat,
    div_pow, ← pow_mul]
  rw [shift c.k sq 256 (by omega), shift c.k sq 512 hm, shift c.k sq sq (le_max_right _ _)]
  simp only [add_mul, mul_assoc]
  rw [ho]
  ring

theorem exact_test (c : Config) (v s : ℕ) (hs : c.N₁ = 2^s) :
    test c v s = true ↔
      (1 + 1/(2:ℚ)^92) *
        (c.withM31.upper + ((deltaA c : ℚ)*atom + (deltaB c v : ℚ)*atom^2)) +
        J v ≤ 1/2^128 := by
  let sq := s*c.q
  let w := W c.k sq
  have hm : 512 ≤ M sq := le_max_left _ _
  have hw : 0 < (w:ℚ) := W_pos _ _
  have hj : J v = (j v : ℚ) / 2^256 := by
    simp [J, j, pairs, Nat.choose_two_right]
  simp only [test, decide_eq_true_eq]
  rw [← Nat.cast_le (α := ℚ)]
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat,
    Nat.cast_one, scaled c v s hs, hj]
  rw [shift c.k sq 164 (by omega), shift c.k sq 36 (by omega)]
  conv_rhs => rw [← mul_le_mul_iff_left₀ (show (0:ℚ) < 2^92 * w by positivity)]
  change _ ↔ _ * ((2:ℚ)^92 * W c.k (s*c.q)) ≤ _ * ((2:ℚ)^92 * W c.k (s*c.q))
  apply iff_of_eq
  congr 1 <;> ring

theorem domain (d : Description) (hn : 2 ≤ d.shape.n + d.protocol.logBlowup) :
    (configOf d).N₁ = 2^(d.shape.n + d.protocol.logBlowup - 2) := by
  let n := d.shape.n + d.protocol.logBlowup
  change 2^n / 4 = 2^(n-2)
  conv_lhs => rw [← Nat.sub_add_cancel (show 2 ≤ n from hn), pow_add]
  exact Nat.mul_div_cancel _ (by decide : 0 < 4)

end IntPrice

#print axioms IntPrice.exact_test
#print axioms IntPrice.domain
end StarkGen.FiatShamir.Discharge
