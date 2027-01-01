import StarkGen.Lines

/-! # M31 nodes for the two four-point folds

For d = log_rows + log_blowup − 4, the first exponent is q = 2^(26−d)
and the step is 4q. In units of q the exponents are 1 modulo 4. This
separates the points from their conjugates, including after both folds.
The order of the fixed generator and the bit reversal lemmas come from
Geom/Group. -/

open V2.Sound (M)
open V2.Sound.IOP (Lane)
open V2.ZK.Honest.Trial.Domain
open V2.Sound.Geom (power_fst_eq_iff power_fst_eq_zero_iff power_snd_eq_zero_iff
  rev_lt rev_inj rev_mul4 power_two_pow_30 power_three_two_pow_29 power_double sqPoint
  stereo fromStereo fromStereo_stereo two_ne_zero_M)
open scoped Classical V2.Sound.Concrete
noncomputable section
namespace StarkGen.Domain

abbrev Depth := Fin 25
abbrev Last (d : Depth) := Fin (2^d.val)
abbrev First (d : Depth) := Last d × Lane
abbrev Points (d : Depth) := First d × Lane
def scale (d : Depth) : ℕ := 2^(26-d.val)

theorem scale_mul (d : Depth) : scale d * 2^d.val = 2^26 := by
  rw [scale, ← pow_add, Nat.sub_add_cancel (by omega)]

variable {d : Depth}

def idx (i : First d) := 4*i.1.val + i.2.val
theorem idx_lt (i : First d) : idx i < 2^(d.val+2) := by
  unfold idx
  rw [pow_add]
  have := i.1.isLt
  have := i.2.isLt
  omega

def fibreExp (i : First d) := scale d * (1 + 4 * rev (d.val+2) (idx i))

/-- The exponent used in the core's domain formula, with a fixed 26-bit reversal. -/
theorem fibre_formula (i : First d) :
    fibreExp i = 2^(30-(d.val+4)) + 16 * rev 26 (idx i) := by
  have e : rev 26 (idx i) = rev (d.val+2) (idx i) * 2^(24-d.val) := by
    conv => lhs; rw [show 26 = d.val+2+(24-d.val) by omega, revAdd, Nat.div_eq_of_lt (idx_lt i)]
    have zero (m : ℕ) : rev m 0 = 0 := by
      induction m with
      | zero => rfl
      | succ m ih => simp [rev, ih]
    rw [zero, add_zero]
  rw [e, fibreExp, scale, show 30-(d.val+4) = 26-d.val by omega,
    show 26-d.val = 24-d.val+2 by omega, pow_add]
  ring

attribute [local irreducible] rev power

private theorem projection_inj {n q : ℕ} (hq : q * 2^n = 2^28) {a b : ℕ}
    (ha : a < 2^n) (hb : b < 2^n)
    (h : (power (2*(q*(1+4*rev n a)))).1 = (power (2*(q*(1+4*rev n b)))).1) : a = b := by
  have pos : 0 < q := Nat.pos_of_ne_zero (by intro e; rw [e, zero_mul] at hq; omega)
  have bound (x : ℕ) : 2*(q*(1+4*rev n x)) < 2^31 := by
    have hlt := Nat.mul_le_mul_left q (show rev n x + 1 ≤ 2^n from rev_lt n x)
    rw [hq, mul_add, mul_one] at hlt
    rw [mul_add, mul_one, mul_left_comm q 4]
    omega
  rcases (power_fst_eq_iff _ _).mp h with he | ⟨m,hm⟩
  · rw [Nat.ModEq, Nat.mod_eq_of_lt (bound a), Nat.mod_eq_of_lt (bound b)] at he
    have := Nat.eq_of_mul_eq_mul_left pos (Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) he)
    exact rev_inj ha hb (by omega)
  · have e : q * (2*(1+4*rev n a) + 2*(1+4*rev n b)) = q * (8*(2^n*m)) := by
      calc
        _ = 2*(q*(1+4*rev n a)) + 2*(q*(1+4*rev n b)) := by ring
        _ = _ := by rw [hm, show (2:ℕ)^31 = 8*(q*2^n) by rw [hq]; ring]; ring
    have := Nat.eq_of_mul_eq_mul_left pos e
    omega

def fibrePt (i : First d) : Point := power (fibreExp i)
def yNode (i : First d) : M := 2 * (fibrePt i).1 ^ 2 - 1

private theorem double_power_fst (e : ℕ) : 2 * (power e).1 ^ 2 - 1 = (power (2 * e)).1 := by
  rw [power_double, sqPoint]
  simp only [mul]
  have hu := onCircle e
  unfold unit at hu
  linear_combination hu

theorem yNode_eq_power (i : First d) : yNode i = (power (2 * fibreExp i)).1 :=
  double_power_fst _

theorem yNode_inj : Function.Injective (yNode (d := d)) := by
  intro i j h
  rw [yNode_eq_power, yNode_eq_power] at h
  have e := projection_inj (q := scale d) (by rw [pow_add, ← mul_assoc, scale_mul]; omega)
    (idx_lt i) (idx_lt j) h
  unfold idx at e
  exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))

theorem fibreExp_line2 (v : Last d) (a : Lane) :
    fibreExp (v, a) = scale d * (1 + 4 * rev d.val v.val) +
      a.val % 2 * 2 ^ 29 + a.val / 2 * 2 ^ 28 := by
  simp only [fibreExp, idx, rev_mul4 d.val v.val a.val a.isLt, pow_succ 2 d.val]
  rw [show (2:ℕ)^29 = 8 * (scale d * 2^d.val) by rw [scale_mul]; omega,
      show (2:ℕ)^28 = 4 * (scale d * 2^d.val) by rw [scale_mul]; omega]
  ring

def lineX (v : Last d) : M := yNode (v, 0)

/-- `line_y = line_node(4*v + 3)` (`f5w24_one_tx.rs:51-53`). -/
def lineY (v : Last d) : M := yNode (v, 3)

/-- `z = 2 * line_x^2 - 1` (`f5w24_one_tx.rs:54`). -/
def lineZ (v : Last d) : M := 2 * (lineX v) ^ 2 - 1

/-- Second-fold node `node = 2 * z^2 - 1` (`f5w24_one_tx.rs:461,1030`). -/
def zNode (v : Last d) : M := 2 * (lineZ v) ^ 2 - 1

theorem yNode_fibre_0 (v : Last d) : yNode (v, 0) = lineX v := rfl

theorem yNode_fibre_3 (v : Last d) : yNode (v, 3) = lineY v := rfl

theorem yNode_fibre_1 (v : Last d) : yNode (v, 1) = -lineX v := by
  rw [lineX, yNode_eq_power, yNode_eq_power, fibreExp_line2 v 1, fibreExp_line2 v 0]
  have h1 : (1 : Lane).val = 1 := rfl
  have h0 : (0 : Lane).val = 0 := rfl
  rw [h1, h0]
  have heq : 2 * (scale d * (1 + 4 * rev d.val v.val) + 1 % 2 * 2 ^ 29 + 1 / 2 * 2 ^ 28) =
      2 * (scale d * (1 + 4 * rev d.val v.val) + 0 % 2 * 2 ^ 29 + 0 / 2 * 2 ^ 28) + 2 ^ 30 := by omega
  rw [heq, powerAdd, power_two_pow_30]
  simp [mul]

theorem yNode_fibre_2 (v : Last d) : yNode (v, 2) = -lineY v := by
  rw [lineY, yNode_eq_power, yNode_eq_power, fibreExp_line2 v 2, fibreExp_line2 v 3]
  have h2 : (2 : Lane).val = 2 := rfl
  have h3 : (3 : Lane).val = 3 := rfl
  rw [h2, h3]
  have heq : 2 * (scale d * (1 + 4 * rev d.val v.val) + 3 % 2 * 2 ^ 29 + 3 / 2 * 2 ^ 28) =
      2 * (scale d * (1 + 4 * rev d.val v.val) + 2 % 2 * 2 ^ 29 + 2 / 2 * 2 ^ 28) + 2 ^ 30 := by omega
  rw [heq, powerAdd, power_two_pow_30]
  simp [mul]

theorem lineY_eq_neg_snd (v : Last d) : lineY v = -(power (2 * fibreExp (v, 0))).2 := by
  rw [lineY, yNode_eq_power, fibreExp_line2 v 3, fibreExp_line2 v 0]
  have h3 : (3 : Lane).val = 3 := rfl
  have h0 : (0 : Lane).val = 0 := rfl
  rw [h3, h0]
  have heq : 2 * (scale d * (1 + 4 * rev d.val v.val) + 3 % 2 * 2 ^ 29 + 3 / 2 * 2 ^ 28) =
      2 * (scale d * (1 + 4 * rev d.val v.val) + 0 % 2 * 2 ^ 29 + 0 / 2 * 2 ^ 28) + 3 * 2 ^ 29 := by omega
  rw [heq, powerAdd, power_three_two_pow_29]
  simp [mul]

theorem lineX_sq_add_lineY_sq (v : Last d) : (lineX v) ^ 2 + (lineY v) ^ 2 = 1 := by
  rw [lineX, yNode_eq_power, lineY_eq_neg_snd, neg_sq]
  exact onCircle (2 * fibreExp (v, 0))

theorem lineZ_eq_power (v : Last d) : lineZ v = (power (4 * fibreExp (v, 0))).1 := by
  rw [lineZ, lineX, yNode_eq_power, double_power_fst]
  congr 2
  ring

theorem double_lineY (v : Last d) : 2 * (lineY v) ^ 2 - 1 = -lineZ v := by
  unfold lineZ
  linear_combination 2 * lineX_sq_add_lineY_sq v

theorem zNode_eq_power (v : Last d) : zNode v = (power (8 * fibreExp (v, 0))).1 := by
  rw [zNode, lineZ_eq_power, double_power_fst]
  congr 2
  ring

theorem phi_eval_yNode (v : Last d) (k : Lane) :
    8 * (yNode (v, k)) ^ 4 - 8 * (yNode (v, k)) ^ 2 + 1 = zNode v := by
  have hquad (x : M) : 8 * x ^ 4 - 8 * x ^ 2 + 1 = 2 * (2 * x ^ 2 - 1) ^ 2 - 1 := by ring
  rw [hquad]
  rcases k with ⟨k, hk⟩
  have hcases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
  rcases hcases with rfl | rfl | rfl | rfl
  · change 2 * (2 * yNode (v, 0) ^ 2 - 1) ^ 2 - 1 = zNode v; rw [yNode_fibre_0]; rfl
  · change 2 * (2 * yNode (v, 1) ^ 2 - 1) ^ 2 - 1 = zNode v; rw [yNode_fibre_1, neg_sq]; rfl
  · change 2 * (2 * yNode (v, 2) ^ 2 - 1) ^ 2 - 1 = zNode v
    rw [yNode_fibre_2, neg_sq, double_lineY, neg_sq]; rfl
  · change 2 * (2 * yNode (v, 3) ^ 2 - 1) ^ 2 - 1 = zNode v
    rw [yNode_fibre_3, double_lineY, neg_sq]; rfl

theorem zNode_inj : Function.Injective (zNode (d := d)) := by
  intro v w h
  have e (u : Last d) : zNode u = (power (2*(4*scale d*(1+4*rev d.val u.val)))).1 := by
    rw [zNode_eq_power, fibreExp_line2, Fin.val_zero]
    congr 2
    ring
  rw [e, e] at h
  exact Fin.ext (projection_inj (q := 4*scale d) (by rw [mul_assoc, scale_mul]; omega) v.isLt w.isLt h)

theorem odd_exp (i : First d) : ¬ 2^27 ∣ fibreExp i := by
  rintro ⟨u,hu⟩
  rw [fibreExp, show (2:ℕ)^27 = scale d * 2^d.val * 2 by rw [scale_mul]; omega,
    mul_assoc (scale d), mul_assoc (scale d)] at hu
  have e := Nat.eq_of_mul_eq_mul_left (show 0 < scale d by unfold scale; positivity) hu
  rw [mul_right_comm (2^d.val) 2 u] at e
  omega

theorem fibrePt_fst_ne_zero (i : First d) : (fibrePt i).1 ≠ 0 := by
  intro h
  rw [fibrePt, power_fst_eq_zero_iff] at h
  apply odd_exp i
  have hd := Nat.mod_add_div (fibreExp i) (2^27)
  suffices fibreExp i % 2^27 = 0 from Nat.dvd_of_mod_eq_zero this
  omega

theorem fibrePt_snd_ne_zero (i : First d) : (fibrePt i).2 ≠ 0 := by
  intro h
  rw [fibrePt, power_snd_eq_zero_iff] at h
  apply odd_exp i
  have hd := Nat.mod_add_div (fibreExp i) (2^27)
  suffices fibreExp i % 2^27 = 0 from Nat.dvd_of_mod_eq_zero this
  obtain ⟨k, hk⟩ := h
  omega

theorem lineX_ne_zero (v : Last d) : lineX v ≠ 0 := by
  intro h
  rw [lineX, yNode_eq_power, power_fst_eq_zero_iff] at h
  apply odd_exp (v, 0)
  have hd := Nat.mod_add_div (fibreExp (v, 0)) (2^27)
  suffices fibreExp (v, 0) % 2^27 = 0 from Nat.dvd_of_mod_eq_zero this
  omega

theorem lineY_ne_zero (v : Last d) : lineY v ≠ 0 := by
  intro h
  rw [lineY, yNode_eq_power, power_fst_eq_zero_iff] at h
  apply odd_exp (v, 3)
  have hd := Nat.mod_add_div (fibreExp (v, 3)) (2^27)
  suffices fibreExp (v, 3) % 2^27 = 0 from Nat.dvd_of_mod_eq_zero this
  omega

theorem lineZ_ne_zero (v : Last d) : lineZ v ≠ 0 := by
  intro h
  rw [lineZ_eq_power, power_fst_eq_zero_iff] at h
  apply odd_exp (v, 0)
  have hd := Nat.mod_add_div (fibreExp (v, 0)) (2^27)
  suffices fibreExp (v, 0) % 2^27 = 0 from Nat.dvd_of_mod_eq_zero this
  omega


#print axioms fibre_formula
#print axioms yNode_inj
#print axioms zNode_inj
end StarkGen.Domain
