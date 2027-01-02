import StarkGen.FiatShamir.Discharge.TestVerifier

/-! Structural equality proofs (part 1): `TestField.lean` operations, byte
decoders, transcript draws, semantic rounds, folding, geometry, weights and
mask modes. -/

open V2.Sound (p M prime_p card_f field_tower quintic quintic_irreducible degree_f quadratic)
open V2.Cost V2.Sound.RO StarkGen.Bytecode
open V2.Sound.RO.Exchange.Payload (word quinticBasis limbs)
open scoped Classical V2.Sound.Concrete

noncomputable section
namespace StarkGen.FiatShamir.Discharge.Executable
open Rust

/-! ## 1. Binary powering and field homomorphisms (`TestField.lean`) -/

private theorem binary_foldl {A : Type} (op : A → A → A) (unit x : A)
    (pow : ℕ → A)
    (h0 : pow 0 = unit)
    (hadd : ∀ m n, pow (m + n) = op (pow m) (pow n))
    (h1 : pow 1 = x)
    (n k : ℕ) :
    (List.range k).foldl (fun (p : A × A) i => (if n.testBit i then op p.1 p.2 else p.1, op p.2 p.2))
      (unit, x) = (pow (n % 2 ^ k), pow (2 ^ k)) := by
  induction k with
  | zero =>
    simp [Nat.mod_one, h0, h1]
  | succ k ih =>
    rw [List.range_succ, List.foldl_append, ih]
    simp only [List.foldl_cons, List.foldl_nil]
    have hsq : op (pow (2 ^ k)) (pow (2 ^ k)) = pow (2 ^ (k + 1)) := by
      rw [← hadd, pow_succ, mul_two]
    have hbit : n % 2 ^ (k + 1) = n % 2 ^ k + if n.testBit k then 2 ^ k else 0 := by
      rw [Nat.mod_pow_succ, Nat.testBit_eq_decide_div_mod_eq]
      rcases Nat.mod_two_eq_zero_or_one (n / 2 ^ k) with h | h <;> simp [h]
    rw [hsq, hbit]
    split_ifs <;> simp [hadd]

theorem binary_eq {A : Type} [Monoid A] (x : A) (n : ℕ) :
    binary (· * ·) 1 x n = x ^ n := by
  unfold binary
  have h := binary_foldl (· * ·) (1 : A) x (fun k => x ^ k)
    (pow_zero x) (fun m k => pow_add x m k) (pow_one x) n (n.log2 + 1)
  have hlt : n < 2 ^ (n.log2 + 1) := by
    by_cases hn : n = 0
    · subst hn; decide
    · exact Nat.lt_log2_self
  simpa [Nat.mod_eq_of_lt hlt] using congrArg Prod.fst h

theorem power_eq (n : ℕ) : power n = V2.ZK.Honest.Trial.Domain.power n := by
  unfold power binary
  have h := binary_foldl V2.ZK.Honest.Trial.Domain.mul ((1, 0) : M × M)
    V2.ZK.Honest.Trial.Domain.g V2.ZK.Honest.Trial.Domain.power
    rfl V2.ZK.Honest.Trial.Domain.powerAdd
    (by simp [V2.ZK.Honest.Trial.Domain.power, V2.ZK.Honest.Trial.Domain.mul])
    n (n.log2 + 1)
  have hlt : n < 2 ^ (n.log2 + 1) := by
    by_cases hn : n = 0
    · subst hn; decide
    · exact Nat.lt_log2_self
  simpa [Nat.mod_eq_of_lt hlt] using congrArg Prod.fst h

@[simp] theorem toF_zero : (0 : F5).toF = 0 := F5.toF_zero
@[simp] theorem toF_one : (1 : F5).toF = 1 := F5.toF_one
@[simp] theorem toF_add (a b : F5) : (a + b).toF = a.toF + b.toF := F5.toF_addM a b
@[simp] theorem toF_sub (a b : F5) : (a - b).toF = a.toF - b.toF := F5.toF_subM a b
@[simp] theorem toF_mul (a b : F5) : (a * b).toF = a.toF * b.toF := F5.toF_mulM a b
@[simp] theorem toF_natCast (n : ℕ) : (n : F5).toF = (n : V2.Sound.F) := by
  change (F5.ofM n).toF = _
  rw [F5.toF_ofM, map_natCast]
theorem toF_ofNat (n : ℕ) [n.AtLeastTwo] :
    (OfNat.ofNat n : F5).toF = (OfNat.ofNat n : V2.Sound.F) := by
  change (F5.ofM n).toF = _
  rw [F5.toF_ofM, map_natCast]; rfl
@[simp] theorem toF_two : (2 : F5).toF = 2 := toF_ofNat 2
@[simp] theorem toF_three : (3 : F5).toF = 3 := toF_ofNat 3
@[simp] theorem toF_four : (4 : F5).toF = 4 := toF_ofNat 4
@[simp] theorem toF_sixteen : (16 : F5).toF = 16 := toF_ofNat 16

theorem toF_binary (a : F5) (n : ℕ) : (binary (· * ·) 1 a n).toF = a.toF ^ n := by
  unfold binary
  have h : ∀ k (r x : F5),
      ((List.range k).foldl (fun (p : F5 × F5) i => (if n.testBit i then p.1 * p.2 else p.1, p.2 * p.2)) (r, x)).1.toF =
      ((List.range k).foldl (fun (p : V2.Sound.F × V2.Sound.F) i => (if n.testBit i then p.1 * p.2 else p.1, p.2 * p.2)) (r.toF, x.toF)).1 ∧
      ((List.range k).foldl (fun (p : F5 × F5) i => (if n.testBit i then p.1 * p.2 else p.1, p.2 * p.2)) (r, x)).2.toF =
      ((List.range k).foldl (fun (p : V2.Sound.F × V2.Sound.F) i => (if n.testBit i then p.1 * p.2 else p.1, p.2 * p.2)) (r.toF, x.toF)).2 := by
    intro k
    induction k with
    | zero => intro r x; exact ⟨rfl, rfl⟩
    | succ k ih =>
      intro r x
      simp only [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      obtain ⟨h1, h2⟩ := ih r x
      constructor
      · split_ifs <;> simp [h1, h2]
      · simp [h2]
  have h1 := (h (n.log2 + 1) 1 a).1
  rw [toF_one] at h1
  exact h1.trans (binary_eq a.toF n)

@[simp] theorem toF_pow (a : F5) (n : ℕ) : (a ^ n).toF = a.toF ^ n := toF_binary a n

private theorem four_ne_zero_F : (4 : V2.Sound.F) ≠ 0 := by
  intro h
  have h0 : algebraMap M V2.Sound.F (4 : M) = algebraMap M V2.Sound.F 0 := by
    rw [map_ofNat, map_zero, h]
  exact (by decide : (4 : M) ≠ 0) ((algebraMap M V2.Sound.F).injective h0)

private theorem sixteen_ne_zero_F : (16 : V2.Sound.F) ≠ 0 := by
  intro h
  have h0 : algebraMap M V2.Sound.F (16 : M) = algebraMap M V2.Sound.F 0 := by
    rw [map_ofNat, map_zero, h]
  exact (by decide : (16 : M) ≠ 0) ((algebraMap M V2.Sound.F).injective h0)

private theorem three_le_p : 3 ≤ p := by unfold p; decide
private theorem three_le_p5 : 3 ≤ p ^ 5 :=
  le_trans three_le_p (Nat.le_self_pow (by decide) p)
private theorem three_le_p10 : 3 ≤ p ^ 10 :=
  le_trans three_le_p (Nat.le_self_pow (by decide) p)

@[simp] theorem toF_div (a b : F5) : (a / b).toF = a.toF / b.toF := by
  change (if b = 4 then (F5.mulMM 536870912 a).val
    else if b = 16 then (F5.mulMM 134217728 a).val
    else a * binary (· * ·) 1 b (p ^ 5 - 2)).toF = a.toF / b.toF
  split_ifs with h4 h16
  · subst h4
    rw [F5.toF_mulMM, toF_four, eq_div_iff four_ne_zero_F]
    have h4m : (536870912 : M) * 4 = 1 := by decide
    have h4f : algebraMap M V2.Sound.F 536870912 * (4 : V2.Sound.F) = 1 := by
      have := congrArg (algebraMap M V2.Sound.F) h4m
      rwa [map_mul, map_ofNat, map_one] at this
    linear_combination a.toF * h4f
  · subst h16
    rw [F5.toF_mulMM, toF_sixteen, eq_div_iff sixteen_ne_zero_F]
    have h16m : (134217728 : M) * 16 = 1 := by decide
    have h16f : algebraMap M V2.Sound.F 134217728 * (16 : V2.Sound.F) = 1 := by
      have := congrArg (algebraMap M V2.Sound.F) h16m
      rwa [map_mul, map_ofNat, map_one] at this
    linear_combination a.toF * h16f
  · rw [toF_mul, toF_binary]
    have h3 := three_le_p5
    by_cases hb : b.toF = 0
    · rw [hb, div_zero, zero_pow (by omega), mul_zero]
    · have hcard : Fintype.card V2.Sound.F = p ^ 5 := by
        rw [← Nat.card_eq_fintype_card, card_f]
      have hfermat : b.toF ^ (p ^ 5 - 1) = 1 := by
        rw [← hcard]; exact FiniteField.pow_card_sub_one_eq_one b.toF hb
      have hinv : b.toF ^ (p ^ 5 - 2) * b.toF = 1 := by
        rw [← pow_succ, show p ^ 5 - 2 + 1 = p ^ 5 - 1 by omega, hfermat]
      rw [eq_div_iff hb]
      linear_combination a.toF * hinv

@[simp] theorem toG_zero : (0 : G10).toG = 0 := G10.toG_zero
@[simp] theorem toG_one : (1 : G10).toG = 1 := G10.toG_one
@[simp] theorem toG_add (a b : G10) : (a + b).toG = a.toG + b.toG := G10.toG_addM a b
@[simp] theorem toG_sub (a b : G10) : (a - b).toG = a.toG - b.toG := G10.toG_subM a b
@[simp] theorem toG_mul (a b : G10) : (a * b).toG = a.toG * b.toG := G10.toG_mulM a b
@[simp] theorem toG_natCast (n : ℕ) : (n : G10).toG = (n : V2.Sound.G) := by
  change (G10.ofM n).toG = _
  rw [G10.toG_ofM, map_natCast, map_natCast]
theorem toG_ofNat (n : ℕ) [n.AtLeastTwo] :
    (OfNat.ofNat n : G10).toG = (OfNat.ofNat n : V2.Sound.G) := by
  change (G10.ofM n).toG = _
  rw [G10.toG_ofM, map_natCast, map_natCast]; rfl
@[simp] theorem toG_four : (4 : G10).toG = 4 := toG_ofNat 4
@[simp] theorem toG_sixteen : (16 : G10).toG = 16 := toG_ofNat 16

theorem toG_binary (a : G10) (n : ℕ) : (binary (· * ·) 1 a n).toG = a.toG ^ n := by
  unfold binary
  have h : ∀ k (r x : G10),
      ((List.range k).foldl (fun (p : G10 × G10) i => (if n.testBit i then p.1 * p.2 else p.1, p.2 * p.2)) (r, x)).1.toG =
      ((List.range k).foldl (fun (p : V2.Sound.G × V2.Sound.G) i => (if n.testBit i then p.1 * p.2 else p.1, p.2 * p.2)) (r.toG, x.toG)).1 ∧
      ((List.range k).foldl (fun (p : G10 × G10) i => (if n.testBit i then p.1 * p.2 else p.1, p.2 * p.2)) (r, x)).2.toG =
      ((List.range k).foldl (fun (p : V2.Sound.G × V2.Sound.G) i => (if n.testBit i then p.1 * p.2 else p.1, p.2 * p.2)) (r.toG, x.toG)).2 := by
    intro k
    induction k with
    | zero => intro r x; exact ⟨rfl, rfl⟩
    | succ k ih =>
      intro r x
      simp only [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      obtain ⟨h1, h2⟩ := ih r x
      constructor
      · split_ifs <;> simp [h1, h2]
      · simp [h2]
  have h1 := (h (n.log2 + 1) 1 a).1
  rw [toG_one] at h1
  exact h1.trans (binary_eq a.toG n)

@[simp] theorem toG_pow (a : G10) (n : ℕ) : (a ^ n).toG = a.toG ^ n := toG_binary a n

@[simp] theorem toG_div (a b : G10) : (a / b).toG = a.toG / b.toG := by
  change (if b = 4 then (G10.mulMM 536870912 a).val
    else if b = 16 then (G10.mulMM 134217728 a).val
    else a * binary (· * ·) 1 b (p ^ 10 - 2)).toG = a.toG / b.toG
  split_ifs with h4 h16
  · subst h4
    have h4ne : (4 : V2.Sound.G) ≠ 0 := fun h =>
      four_ne_zero_F ((algebraMap V2.Sound.F V2.Sound.G).injective (by rw [map_ofNat, map_zero, h]))
    rw [G10.toG_mulMM, toG_four, eq_div_iff h4ne]
    have h4m : (536870912 : M) * 4 = 1 := by decide
    have h4g : algebraMap V2.Sound.F V2.Sound.G (algebraMap M V2.Sound.F 536870912) * (4 : V2.Sound.G) = 1 := by
      have := congrArg (fun z => algebraMap V2.Sound.F V2.Sound.G (algebraMap M V2.Sound.F z)) h4m
      rwa [map_mul, map_mul, map_ofNat, map_ofNat, map_one, map_one] at this
    linear_combination a.toG * h4g
  · subst h16
    have h16ne : (16 : V2.Sound.G) ≠ 0 := fun h =>
      sixteen_ne_zero_F ((algebraMap V2.Sound.F V2.Sound.G).injective (by rw [map_ofNat, map_zero, h]))
    rw [G10.toG_mulMM, toG_sixteen, eq_div_iff h16ne]
    have h16m : (134217728 : M) * 16 = 1 := by decide
    have h16g : algebraMap V2.Sound.F V2.Sound.G (algebraMap M V2.Sound.F 134217728) * (16 : V2.Sound.G) = 1 := by
      have := congrArg (fun z => algebraMap V2.Sound.F V2.Sound.G (algebraMap M V2.Sound.F z)) h16m
      rwa [map_mul, map_mul, map_ofNat, map_ofNat, map_one, map_one] at this
    linear_combination a.toG * h16g
  · rw [toG_mul, toG_binary]
    have h3 := three_le_p10
    by_cases hb : b.toG = 0
    · rw [hb, div_zero, zero_pow (by omega), mul_zero]
    · let _ : Fintype V2.Sound.G :=
        @Fintype.ofFinite _ (Nat.finite_of_card_ne_zero (by
          rw [field_tower.2]; exact pow_ne_zero _ prime_p.ne_zero))
      have hcard : Fintype.card V2.Sound.G = p ^ 10 := by
        rw [← Nat.card_eq_fintype_card, field_tower.2]
      have hfermat : b.toG ^ (p ^ 10 - 1) = 1 := by
        rw [← hcard]; exact FiniteField.pow_card_sub_one_eq_one b.toG hb
      have hinv : b.toG ^ (p ^ 10 - 2) * b.toG = 1 := by
        rw [← pow_succ, show p ^ 10 - 2 + 1 = p ^ 10 - 1 by omega, hfermat]
      rw [eq_div_iff hb]
      linear_combination a.toG * hinv

@[simp] theorem toF_eq (x : M) : (toF x).toF = Rust.toF x := F5.toF_ofM x
@[simp] theorem toG_eq (x : F5) : (toG x).toG = Rust.toG x.toF := G10.toG_ofF5 x

/-! ## 2. List helpers (`getD`, `mapM`, `sumL`, `prodL`) -/

@[simp] theorem option_map_toF_getD (o : Option F5) :
    (o.map F5.toF).getD 0 = (o.getD 0).toF := by
  cases o <;> simp

@[simp] theorem option_map_toG_getD (o : Option G10) :
    (o.map G10.toG).getD 0 = (o.getD 0).toG := by
  cases o <;> simp

@[simp] theorem option_map_pair_getD (o : Option (F5 × F5)) :
    (o.map fun q => (q.1.toF, q.2.toF)).getD (0, 0) = ((o.getD (0, 0)).1.toF, (o.getD (0, 0)).2.toF) := by
  cases o <;> simp

theorem getD_map_toF (xs : List F5) (i : ℕ) :
    (xs.map F5.toF).getD i 0 = (xs.getD i 0).toF := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map, option_map_toF_getD]

theorem getD_map_toG (xs : List G10) (i : ℕ) :
    (xs.map G10.toG).getD i 0 = (xs.getD i 0).toG := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map, option_map_toG_getD]

theorem getD_map_digit (ds : List Executable.Digit) (i : ℕ) (k : Fin 4) :
    ((ds.map fun (d : Executable.Digit) (j : Fin 4) => (d j).toF).getD i 0) k = (ds.getD i 0 k).toF := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases ds[i]? <;> simp

theorem mapM_option_map {α β γ : Type} (f : α → Option β) (g : β → γ) (xs : List α) :
    (xs.mapM (m := Option) f).map (List.map g) = xs.mapM (m := Option) (fun a => (f a).map g) := by
  induction xs with
  | nil => rfl
  | cons a t ih =>
    simp only [List.mapM_cons, pure, bind]
    cases f a with
    | none => rfl
    | some b =>
      simp only [Option.map_some, Option.bind_some]
      rw [← ih]
      cases t.mapM (m := Option) f <;> rfl

theorem guard_option {α : Type} (p : Prop) [Decidable p] (k : Unit → Option α) :
    (guard (f := Option) p >>= k) = if p then k () else none := by
  by_cases h : p <;> simp [guard, h, Alternative.failure]

theorem guard_option_bind {α : Type} (p : Prop) [Decidable p] (k : Unit → Option α) :
    (guard (f := Option) p).bind k = if p then k () else none :=
  guard_option p k

theorem retry_map {X Y Z : Type} (read : ℕ → Option X) (d₁ : X → Option Y) (d₂ : X → Option Z)
    (f : Y → Z) (h : ∀ x, (d₁ x).map f = d₂ x) :
    ∀ fuel c, (Rust.retry read d₁ fuel c).map (fun p => (f p.1, p.2)) = Rust.retry read d₂ fuel c
  | 0, _ => rfl
  | fuel + 1, c => by
    simp only [Rust.retry, Option.bind_eq_bind]
    cases read c with
    | none => rfl
    | some x =>
      simp only [Option.bind_some]
      have hx := h x
      cases h1 : d₁ x with
      | none =>
        rw [h1, Option.map_none] at hx
        rw [← hx]; exact retry_map read d₁ d₂ f h fuel (c + 1)
      | some y =>
        rw [h1, Option.map_some] at hx
        rw [← hx]; rfl

theorem list_sum_toF (xs : List F5) : xs.sum.toF = (xs.map F5.toF).sum := by
  induction xs with
  | nil => exact toF_zero
  | cons a t ih => simp [ih]

theorem list_prod_toF (xs : List F5) : xs.prod.toF = (xs.map F5.toF).prod := by
  induction xs with
  | nil => exact toF_one
  | cons a t ih => simp [ih]

theorem list_sum_toG (xs : List G10) : xs.sum.toG = (xs.map G10.toG).sum := by
  induction xs with
  | nil => exact toG_zero
  | cons a t ih => simp [ih]

theorem sumL_range_toF (n : ℕ) (f : ℕ → F5) :
    (sumL (List.range n) f).toF = ∑ i ∈ Finset.range n, (f i).toF := by
  rw [sumL, list_sum_toF, List.map_map, Finset.sum_range]
  have : ∀ m (g : ℕ → V2.Sound.F), ((List.range m).map g).sum = ∑ i : Fin m, g i.val := by
    intro m; induction m with
    | zero => intro g; simp
    | succ m ih =>
      intro g
      rw [List.range_succ, List.map_append, List.sum_append, ih, Fin.sum_univ_castSucc]
      simp
  exact this n (fun i => (f i).toF)

theorem prodL_range_toF (n : ℕ) (f : ℕ → F5) :
    (prodL (List.range n) f).toF = ∏ i ∈ Finset.range n, (f i).toF := by
  rw [prodL, list_prod_toF, List.map_map, Finset.prod_range]
  have : ∀ m (g : ℕ → V2.Sound.F), ((List.range m).map g).prod = ∏ i : Fin m, g i.val := by
    intro m; induction m with
    | zero => intro g; simp
    | succ m ih =>
      intro g
      rw [List.range_succ, List.map_append, List.prod_append, ih, Fin.prod_univ_castSucc]
      simp
  exact this n (fun i => (f i).toF)

theorem sumL_finRange_toF (n : ℕ) (f : Fin n → F5) :
    (sumL (List.finRange n) f).toF = ∑ i : Fin n, (f i).toF := by
  rw [sumL, list_sum_toF, List.map_map, ← Fin.sum_univ_def]
  rfl

theorem prodL_finRange_toF (n : ℕ) (f : Fin n → F5) :
    (prodL (List.finRange n) f).toF = ∏ i : Fin n, (f i).toF := by
  rw [prodL, list_prod_toF, List.map_map, ← Fin.prod_univ_def]
  rfl

theorem sumL_range_toG (n : ℕ) (f : ℕ → G10) :
    (sumL (List.range n) f).toG = ∑ i ∈ Finset.range n, (f i).toG := by
  rw [sumL, list_sum_toG, List.map_map, Finset.sum_range]
  have : ∀ m (g : ℕ → V2.Sound.G), ((List.range m).map g).sum = ∑ i : Fin m, g i.val := by
    intro m; induction m with
    | zero => intro g; simp
    | succ m ih =>
      intro g
      rw [List.range_succ, List.map_append, List.sum_append, ih, Fin.sum_univ_castSucc]
      simp
  exact this n (fun i => (f i).toG)

theorem sumL_finRange_toG (n : ℕ) (f : Fin n → G10) :
    (sumL (List.finRange n) f).toG = ∑ i : Fin n, (f i).toG := by
  rw [sumL, list_sum_toG, List.map_map, ← Fin.sum_univ_def]
  rfl

/-! ## 3. Encoding, decoding and sampling -/

theorem toF_ofVec (v : Fin 5 → M) : (F5.ofVec v).toF = quinticBasis.symm v := by
  apply quinticBasis.injective
  rw [Equiv.apply_symm_apply]
  funext j
  let pb := AdjoinRoot.powerBasis quintic_irreducible.ne_zero
  have hdim : pb.dim = 5 := (AdjoinRoot.powerBasis_dim quintic_irreducible.ne_zero).trans degree_f
  have hsum : (F5.ofVec v).toF = ∑ i : Fin pb.dim, v (finCongr hdim i) • pb.basis i := by
    rw [← (finCongr hdim).symm.sum_comp, Fin.sum_univ_five]
    have hpow : ∀ k : Fin 5, pb.basis ((finCongr hdim).symm k) = (AdjoinRoot.root quintic) ^ k.val := by
      intro k; rw [PowerBasis.basis_eq_pow]; rfl
    simp only [Equiv.apply_symm_apply, hpow, Algebra.smul_def, F5.toF, F5.ofVec,
      Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, pow_one, mul_one]
    rfl
  change pb.basis.repr (F5.ofVec v).toF ((finCongr hdim).symm j) = v j
  rw [hsum, map_sum, Finsupp.finsetSum_apply, Finset.sum_eq_single ((finCongr hdim).symm j)]
  · rw [map_smul, Module.Basis.repr_self, Finsupp.smul_apply, Finsupp.single_eq_same,
      smul_eq_mul, mul_one, Equiv.apply_symm_apply]
  · intro k _ hne
    rw [map_smul, Module.Basis.repr_self, Finsupp.smul_apply,
      Finsupp.single_eq_of_ne (Ne.symm hne), smul_eq_mul, mul_zero]
  · simp

theorem quinticBasis_toF (a : F5) : quinticBasis a.toF = a.toVec := by
  have h := congrArg quinticBasis (toF_ofVec a.toVec)
  rw [F5.ofVec_toVec, Equiv.apply_symm_apply] at h
  exact h

theorem toG_mk (a b : F5) :
    (G10.mk a b).toG = limbs.symm fun j => if j.val = 0 then a.toVec else b.toVec := by
  apply limbs.injective
  rw [Equiv.apply_symm_apply]
  funext j
  let pb := AdjoinRoot.powerBasis field_tower.1.ne_zero
  have hd : (quadratic V2.Sound.F).natDegree = 2 := by
    rw [quadratic, Polynomial.natDegree_sub_C, Polynomial.natDegree_X_pow]
  have hdim : pb.dim = 2 := (AdjoinRoot.powerBasis_dim field_tower.1.ne_zero).trans hd
  have hsum : (G10.mk a b).toG =
      ∑ i : Fin pb.dim, (if (finCongr hdim i).val = 0 then a.toF else b.toF) • pb.basis i := by
    rw [← (finCongr hdim).symm.sum_comp, Fin.sum_univ_two]
    have hpow : ∀ k : Fin 2, pb.basis ((finCongr hdim).symm k) =
        (AdjoinRoot.root (quadratic V2.Sound.F)) ^ k.val := by
      intro k; rw [PowerBasis.basis_eq_pow]; rfl
    simp only [Equiv.apply_symm_apply, hpow, Algebra.smul_def, G10.toG,
      Fin.val_zero, Fin.val_one, ↓reduceIte, one_ne_zero, pow_zero, pow_one, mul_one]
    rfl
  change quinticBasis (pb.basis.repr (G10.mk a b).toG ((finCongr hdim).symm j)) = _
  rw [hsum, map_sum, Finsupp.finsetSum_apply, Finset.sum_eq_single ((finCongr hdim).symm j)]
  · rw [map_smul, Module.Basis.repr_self, Finsupp.smul_apply, Finsupp.single_eq_same,
      smul_eq_mul, mul_one, Equiv.apply_symm_apply]
    split_ifs <;> simp [quinticBasis_toF]
  · intro k _ hne
    rw [map_smul, Module.Basis.repr_self, Finsupp.smul_apply,
      Finsupp.single_eq_of_ne (Ne.symm hne), smul_eq_mul, mul_zero]
  · simp

theorem readF_eq (x : Bytes) (i : ℕ) :
    (readF x i).toF = V2.Sound.RO.Exchange.Strict.Sequential.readF x i :=
  toF_ofVec _

theorem readG_eq (x : Bytes) (i : ℕ) :
    (readG x i).toG = V2.Sound.RO.Exchange.Strict.Sequential.readG x i := by
  rw [readG, toG_mk, V2.Sound.RO.Exchange.Strict.Sequential.readG]
  congr 1
  funext j k
  fin_cases j <;> simp [readF, F5.toVec_ofVec] <;> ring_nf

theorem encodeG_eq (v : G10) : encodeG v = Rust.encodeG v.toG := by
  have hlimbs : limbs v.toG = fun i => if i.val = 0 then v.lo.toVec else v.hi.toVec := by
    cases v; rw [toG_mk, Equiv.apply_symm_apply]
  simp only [encodeG, Rust.encodeG, List.finRange_succ, List.finRange_zero,
    List.flatMap_cons, List.flatMap_nil, List.append_nil, hlimbs]
  rfl

theorem ordinarySampleF_eq (b : Digest) :
    (ordinarySampleF b).toF = Rust.ordinarySampleF b := by
  rw [ordinarySampleF, toF_ofVec, Rust.ordinarySampleF, reduce, Rust.fieldEnum]
  simp only [Equiv.trans_apply]
  congr 1
  funext i
  have hcard : Fintype.card V2.Sound.F = p ^ 5 := by
    rw [← Nat.card_eq_fintype_card, card_f]
  have hmod : (b.val % p ^ 5) / p ^ i.val % p = b.val / p ^ i.val % p := by
    have hdvd : p ^ i.val * p ∣ p ^ 5 := by
      rw [← Nat.pow_succ]; exact Nat.pow_dvd_pow p (by omega)
    rw [← Nat.mod_mul_right_div_self, Nat.mod_mod_of_dvd b.val hdvd, Nat.mod_mul_right_div_self]
  apply ZMod.val_injective
  have hlhs : ((b.val / p ^ i.val % p : ℕ) : M).val = b.val / p ^ i.val % p := by
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt (Nat.mod_lt _ prime_p.pos)]
  have hrhs : (((Equiv.piCongrRight fun _ => (ZMod.finEquiv p).toEquiv)
      ((finFunctionFinEquiv (n := 5) (m := p)).symm
        ((finCongr (Nat.card_eq_fintype_card.symm.trans card_f))
          ⟨b.val % Fintype.card V2.Sound.F, Nat.mod_lt _ Fintype.card_pos⟩))) i).val =
      (b.val % Fintype.card V2.Sound.F) / p ^ i.val % p := rfl
  rw [hlhs, hrhs, hcard, hmod]

theorem ordinarySampleG_eq (lo hi : Digest) :
    (ordinarySampleG lo hi).toG = Rust.ordinarySampleG lo hi := by
  rw [ordinarySampleG, toG_mk, Rust.ordinarySampleG]
  congr 1
  funext j
  split_ifs <;> simp [← ordinarySampleF_eq, quinticBasis_toF]

theorem decodeFSlice_eq (x : Bytes) (count : ℕ) :
    (decodeFSlice x count).map (List.map F5.toF) = Rust.decodeFSlice x count := by
  simp only [decodeFSlice, Rust.decodeFSlice]
  by_cases h1 : x.length = 20 * count
  · by_cases h2 : scanWordsCanonical x = true
    · simp [guard, h1, h2, List.map_map, Function.comp_def, readF_eq]
    · simp [guard, h1, h2]
  · simp [guard, h1]

theorem publicValue_eq (d : Description) (x : Bytes) (i : ℕ) :
    (publicValue d x i).toF = Rust.publicValue d x i := by
  unfold publicValue Rust.publicValue
  cases d.pubs[i]? with
  | none => exact toF_zero
  | some t =>
    cases t
    · exact toF_eq _
    · exact toF_eq _
    · exact readF_eq _ 0

/-! ## 4. Transcript draws and semantic rounds -/

theorem scalarF_eq (hash : Hash) (s : Digest) (r : ℕ) (payload : Bytes) :
    (scalarF hash s r payload).map (fun p => (p.1.toF, p.2)) =
      Rust.scalarF hash s r payload := by
  simp only [scalarF, Rust.scalarF, Option.bind_eq_bind]
  cases hash (absorbInput s r payload) <;> simp
  rename_i a
  cases hash (octets a ++ [1]) <;> simp
  rename_i b
  cases hash (octets a ++ [2]) <;> simp [ordinarySampleF_eq]

theorem scalarG_eq (hash : Hash) (s : Digest) (r : ℕ) (payload : Bytes) :
    (scalarG hash s r payload).map (fun p => (p.1.toG, p.2)) =
      Rust.scalarG hash s r payload := by
  simp only [scalarG, Rust.scalarG, Option.bind_eq_bind]
  cases hash (absorbInput s r payload) <;> simp
  rename_i a
  cases hash (octets a ++ [1, 0]) <;> simp
  rename_i lo
  cases hash (octets a ++ [1, 1]) <;> simp
  rename_i hi
  cases hash (octets a ++ [2]) <;> simp [ordinarySampleG_eq]

theorem sampleAffineG_eq (hash : Hash) (s : Digest) (r : ℕ) (payload : Bytes) (cols : ℕ) :
    (sampleAffineG hash s r payload cols).map (fun p => (p.1.map G10.toG, p.2)) =
      Rust.sampleAffineG hash s r payload cols := by
  simp only [sampleAffineG, Rust.sampleAffineG, Option.bind_eq_bind]
  cases hash (absorbInput s r payload) with
  | none => rfl
  | some a =>
    simp only [Option.bind_some]
    have hstep : ∀ j : ℕ,
        ((hash (octets a ++ [(1 : UInt8), (j + 1).toUInt8, 0])).bind fun lo =>
          (hash (octets a ++ [(1 : UInt8), (j + 1).toUInt8, 1])).bind fun hi =>
            pure (ordinarySampleG lo hi)).map G10.toG =
        ((hash (octets a ++ [(1 : UInt8), (j + 1).toUInt8, 0])).bind fun lo =>
          (hash (octets a ++ [(1 : UInt8), (j + 1).toUInt8, 1])).bind fun hi =>
            pure (Rust.ordinarySampleG lo hi)) := by
      intro j
      cases hash (octets a ++ [(1 : UInt8), (j + 1).toUInt8, 0]) with
      | none => rfl
      | some lo =>
        cases hash (octets a ++ [(1 : UInt8), (j + 1).toUInt8, 1]) with
        | none => rfl
        | some hi => simp only [Option.bind_some, pure, Option.map_some, ordinarySampleG_eq]
    have htail :
        ((List.range (cols - 1)).mapM (m := Option) fun j =>
          (hash (octets a ++ [(1 : UInt8), (j + 1).toUInt8, 0])).bind fun lo =>
          (hash (octets a ++ [(1 : UInt8), (j + 1).toUInt8, 1])).bind fun hi =>
            pure (ordinarySampleG lo hi)).map (List.map G10.toG) =
        (List.range (cols - 1)).mapM (m := Option) fun j =>
          (hash (octets a ++ [(1 : UInt8), (j + 1).toUInt8, 0])).bind fun lo =>
          (hash (octets a ++ [(1 : UInt8), (j + 1).toUInt8, 1])).bind fun hi =>
            pure (Rust.ordinarySampleG lo hi) := by
      rw [mapM_option_map]
      congr 1; funext j; exact hstep j
    rw [← htail]
    cases (List.range (cols - 1)).mapM (m := Option) (fun j =>
        (hash (octets a ++ [(1 : UInt8), (j + 1).toUInt8, 0])).bind fun lo =>
        (hash (octets a ++ [(1 : UInt8), (j + 1).toUInt8, 1])).bind fun hi =>
          pure (ordinarySampleG lo hi)) with
    | none => rfl
    | some tail =>
      simp only [Option.map_some, Option.bind_some]
      cases hash (octets a ++ [2]) <;> simp

theorem circlePoint_eq (t : F5) :
    (circlePoint t).map (fun p => (p.1.toF, p.2.toF)) = Rust.circlePoint t.toF := by
  have hexcl : (t ≠ F5.ofM t.c0) ↔ t.toF ∉ V2.Sound.Record.excluded := by
    constructor
    · intro hne hm
      rw [V2.Sound.Record.excluded, Finset.mem_image] at hm
      obtain ⟨m, _, hm⟩ := hm
      have heq : t = F5.ofM m := F5.toF_injective (by rw [F5.toF_ofM, hm])
      subst heq; exact hne rfl
    · intro hnot heq
      apply hnot
      rw [V2.Sound.Record.excluded, Finset.mem_image]
      refine ⟨t.c0, Finset.mem_univ _, ?_⟩
      calc algebraMap M V2.Sound.F t.c0 = (F5.ofM t.c0).toF := (F5.toF_ofM t.c0).symm
        _ = t.toF := congrArg F5.toF heq.symm
  have hsq : (1 + t ^ 2 ≠ 0) ↔ (1 + t.toF ^ 2 ≠ 0) := by
    constructor
    · intro h e; apply h; apply F5.toF_injective; simpa using e
    · intro h e; apply h; have := congrArg F5.toF e; simpa using this
  unfold circlePoint Rust.circlePoint
  rw [guard_option, guard_option]
  split_ifs with h h' h'
  · simp only [pure, Option.map_some, Option.some.injEq, Prod.mk.injEq]
    constructor
    · rw [toF_div, toF_sub, toF_add, toF_one, toF_pow]
    · rw [toF_div, toF_mul, toF_two, toF_add, toF_one, toF_pow]
  · exact absurd ⟨hexcl.mp h.1, hsq.mp h.2⟩ h'
  · exact absurd ⟨hexcl.mpr h'.1, hsq.mpr h'.2⟩ h
  · rfl

private theorem drawOOD_def (hash : Hash) (a : Digest) (j fuel c : ℕ) :
    drawOOD hash a j fuel c =
      Rust.retry (fun c => hash (octets a ++ [1, j.toUInt8, c.toUInt8]))
        (circlePoint ∘ ordinarySampleF) fuel c := rfl

private theorem rust_drawOOD_def (hash : Hash) (a : Digest) (j fuel c : ℕ) :
    Rust.drawOOD hash a j fuel c =
      Rust.retry (fun c => hash (octets a ++ [1, j.toUInt8, c.toUInt8]))
        (Rust.circlePoint ∘ Rust.ordinarySampleF) fuel c := rfl

private theorem retry_map_ood (hash : Hash) (a : Digest) (j fuel c : ℕ)
    (d₁ : Digest → Option (F5 × F5)) (d₂ : Digest → Option (V2.Sound.F × V2.Sound.F))
    (hstep : ∀ b, (d₁ b).map (fun q => (q.1.toF, q.2.toF)) = d₂ b) :
    (Rust.retry (fun c => hash (octets a ++ [1, j.toUInt8, c.toUInt8])) d₁ fuel c).map
      (fun p => ((p.1.1.toF, p.1.2.toF), p.2)) =
    Rust.retry (fun c => hash (octets a ++ [1, j.toUInt8, c.toUInt8])) d₂ fuel c :=
  retry_map _ d₁ d₂ (fun q => (q.1.toF, q.2.toF)) hstep fuel c

private theorem drawOOD_step (b : Digest) :
    ((circlePoint ∘ ordinarySampleF) b).map (fun q => (q.1.toF, q.2.toF)) =
      (Rust.circlePoint ∘ Rust.ordinarySampleF) b := by
  rw [Function.comp_apply, Function.comp_apply, circlePoint_eq, ordinarySampleF_eq]

theorem drawOOD_eq (hash : Hash) (a : Digest) (j fuel c : ℕ) :
    (drawOOD hash a j fuel c).map (fun p => ((p.1.1.toF, p.1.2.toF), p.2)) =
      Rust.drawOOD hash a j fuel c := by
  rw [drawOOD_def, rust_drawOOD_def]
  exact retry_map_ood hash a j fuel c
    (circlePoint ∘ ordinarySampleF) (Rust.circlePoint ∘ Rust.ordinarySampleF) drawOOD_step

theorem sampleOOD_eq (d : Description) (s : Digest) (row : ℕ) (record : Bytes) (hash : Hash) :
    (sampleOOD d s row record hash).map (fun p => (p.1, p.2.map fun q => (q.1.toF, q.2.toF))) =
      Rust.sampleOOD d s row record hash := by
  simp only [sampleOOD, Rust.sampleOOD, Option.bind_eq_bind]
  cases hash (semanticInput s row record) with
  | none => rfl
  | some a =>
    simp only [Option.bind_some]
    have hhits :
        ((List.range d.protocol.oodPoints).mapM (m := Option) fun j =>
          drawOOD hash a j d.protocol.oodMaxAttempts 0).map
          (List.map fun p => ((p.1.1.toF, p.1.2.toF), p.2)) =
        (List.range d.protocol.oodPoints).mapM (m := Option) fun j =>
          Rust.drawOOD hash a j d.protocol.oodMaxAttempts 0 := by
      rw [mapM_option_map]
      congr 1; funext j; exact drawOOD_eq hash a j d.protocol.oodMaxAttempts 0
    rw [← hhits]
    cases (List.range d.protocol.oodPoints).mapM (m := Option)
        (fun j => drawOOD hash a j d.protocol.oodMaxAttempts 0) with
    | none => rfl
    | some hits =>
      simp only [Option.map_some, Option.bind_some]
      have hinj : Function.Injective (fun q : F5 × F5 => (q.1.toF, q.2.toF)) := by
        intro p q hpq; cases p; cases q
        simp only [Prod.mk.injEq] at hpq
        exact Prod.ext (F5.toF_injective hpq.1) (F5.toF_injective hpq.2)
      have hnodup : (hits.map Prod.fst).Nodup ↔
          ((hits.map Prod.fst).map fun q => (q.1.toF, q.2.toF)).Nodup :=
        (List.nodup_map_iff hinj).symm
      have hmap1 : List.map Prod.fst (List.map (fun p => ((p.1.1.toF, p.1.2.toF), p.2)) hits) =
          (hits.map Prod.fst).map fun q => (q.1.toF, q.2.toF) := by
        simp [List.map_map, Function.comp_def]
      have hmap2 : List.map Prod.snd (List.map (fun p => ((p.1.1.toF, p.1.2.toF), p.2)) hits) =
          hits.map Prod.snd := by
        simp [List.map_map, Function.comp_def]
      rw [hmap1, hmap2, ← Option.bind_eq_bind, ← Option.bind_eq_bind]
      change (guard (f := Option) (List.map Prod.fst hits).Nodup >>= _).map _ =
        guard (f := Option) ((hits.map Prod.fst).map fun q => (q.1.toF, q.2.toF)).Nodup >>= _
      rw [guard_option, guard_option]
      by_cases hn : (hits.map Prod.fst).Nodup
      · simp only [hn, hnodup.mp hn, ↓reduceIte, Option.bind_eq_bind]
        cases hash (octets a ++ 2 :: hits.map Prod.snd) <;> rfl
      · simp only [hn, mt hnodup.mpr hn, ↓reduceIte, Option.map_none]

theorem roundEval_eq (x : Bytes) (deg : ℕ) (running alpha : F5) :
    (roundEval x deg running alpha).map F5.toF =
      Rust.roundEval x deg running.toF alpha.toF := by
  unfold roundEval Rust.roundEval
  rw [guard_option, guard_option]
  by_cases hd : 2 ≤ deg
  · simp only [hd, ↓reduceIte, Option.bind_eq_bind]
    rw [← decodeFSlice_eq]
    cases decodeFSlice x deg with
    | none => rfl
    | some cs =>
      simp only [Option.map_some, Option.bind_some, pure, Option.some.injEq]
      have hfold : ∀ (ls : List F5),
          (ls.foldr (fun c a => c + alpha * a) 0).toF =
            (ls.map F5.toF).foldr (fun c a => c + alpha.toF * a) 0 := by
        intro ls; induction ls with
        | nil => exact toF_zero
        | cons c ls ih => simp [ih]
      have hget : (cs.map F5.toF).getD 0 0 = (cs.getD 0 0).toF := getD_map_toF cs 0
      have htail : (cs.map F5.toF).tail = cs.tail.map F5.toF := by
        cases cs <;> rfl
      rw [hfold]
      simp only [List.map_cons, hget, htail, toF_sub, toF_add, toF_mul, toF_two, list_sum_toF]
  · simp only [hd, ↓reduceIte, Option.map_none]

theorem readRow_eq (l : Layout) (d : Description) (r : ℕ) (sem : Bytes) (pos : ℕ)
    (hash : Hash) (state : Digest) (running : F5) :
    (readRow l d r sem pos hash state running).map
      (fun t => (t.1, t.2.1, t.2.2.1.toF, t.2.2.2.toF)) =
      Rust.readRow l d r sem pos hash state running.toF := by
  unfold readRow Rust.readRow
  cases semShape d r with
  | none => rfl
  | some sh =>
    simp only [bind, Option.bind_some]
    change (guard (f := Option) (pos + 5 + sh.2 ≤ sem.length) >>= _).map _ =
      guard (f := Option) (pos + 5 + sh.2 ≤ sem.length) >>= _
    rw [guard_option, guard_option]
    by_cases hle : pos + 5 + sh.2 ≤ sem.length
    · simp only [hle, ↓reduceIte]
      cases parseRecord d r (slice sem pos (5 + sh.2)) with
      | none => rfl
      | some payload =>
        simp only [Option.bind_some]
        cases hash (semanticInput state r (slice sem pos (5 + sh.2))) with
        | none => rfl
        | some a =>
          simp only [Option.bind_some]
          cases hash (octets a ++ [1]) with
          | none => rfl
          | some b =>
            simp only [Option.bind_some]
            cases hash (octets a ++ [2]) with
            | none => rfl
            | some next =>
              simp only [Option.bind_some]
              by_cases hlt : r < l.firstRound
              · simp only [hlt, ↓reduceIte]
                by_cases heq : r + 1 = l.firstRound
                · simp only [heq, ↓reduceIte]
                  rw [guard_option_bind, guard_option_bind]
                  split_ifs
                  · simp only [pure, Option.bind_some, Option.map_some, ordinarySampleF_eq, readF_eq]
                  · rfl
                · simp only [heq, ↓reduceIte, pure, Option.bind_some,
                    Option.map_some, ordinarySampleF_eq]
              · simp only [hlt, ↓reduceIte]
                rw [← ordinarySampleF_eq, ← roundEval_eq]
                cases roundEval payload d.protocol.sumcheckDegree running (ordinarySampleF b) <;>
                  simp only [Option.map_none, Option.map_some, Option.bind_none, Option.bind_some,
                    pure, ordinarySampleF_eq]
    · simp only [hle, ↓reduceIte, Option.map_none]

theorem batchClaim_eq (d : Description) (g : List G10) (values : List F5) (ood : Bytes)
    (boundary : G10) (kappa : F5) :
    (batchClaim d g values ood boundary kappa).toG =
      Rust.batchClaim d (g.map G10.toG) (values.map F5.toF) ood boundary.toG kappa.toF := by
  unfold batchClaim Rust.batchClaim
  simp only [List.length_map, toG_add, toG_mul, toG_eq, list_sum_toG, List.map_map]
  have hh : ∀ j,
      (((((List.range (d.shape.nOpen + 1)).map fun k => values.getD (k * g.length + j) 0) ++
        ((List.range d.protocol.oodPoints).map fun k => readF ood (k * g.length + j))).foldr
        (fun c a => c + kappa * a) 0)).toF =
      ((((List.range (d.shape.nOpen + 1)).map fun k => (values.map F5.toF).getD (k * g.length + j) 0) ++
        ((List.range d.protocol.oodPoints).map fun k =>
          V2.Sound.RO.Exchange.Strict.Sequential.readF ood (k * g.length + j))).foldr
        (fun c a => c + kappa.toF * a) 0) := by
    intro j
    have hfold : ∀ ls : List F5,
        (ls.foldr (fun c a => c + kappa * a) 0).toF =
        (ls.map F5.toF).foldr (fun c a => c + kappa.toF * a) 0 := by
      intro ls; induction ls with
      | nil => exact toF_zero
      | cons c ls ih => simp [ih]
    rw [hfold, List.map_append, List.map_map, List.map_map]
    have h1 : (List.map (F5.toF ∘ fun k => values.getD (k * g.length + j) 0) (List.range (d.shape.nOpen + 1))) =
        List.map (fun k => (values.map F5.toF).getD (k * g.length + j) 0) (List.range (d.shape.nOpen + 1)) := by
      apply List.map_congr_left; intro k _; exact (getD_map_toF values _).symm
    have h2 : (List.map (F5.toF ∘ fun k => readF ood (k * g.length + j)) (List.range d.protocol.oodPoints)) =
        List.map (fun k => V2.Sound.RO.Exchange.Strict.Sequential.readF ood (k * g.length + j))
          (List.range d.protocol.oodPoints) := by
      apply List.map_congr_left; intro k _; exact readF_eq ood _
    rw [h1, h2]
  rw [hh 0]
  have hrest : (List.map (G10.toG ∘ fun i => g.getD (i + 1) 0 * toG
      ((((List.range (d.shape.nOpen + 1)).map fun k => values.getD (k * g.length + (i + 1)) 0) ++
        ((List.range d.protocol.oodPoints).map fun k => readF ood (k * g.length + (i + 1)))).foldr
        (fun c a => c + kappa * a) 0)) (List.range (g.length - 1))) =
      List.map (fun i => (g.map G10.toG).getD (i + 1) 0 * Rust.toG
      ((((List.range (d.shape.nOpen + 1)).map fun k => (values.map F5.toF).getD (k * g.length + (i + 1)) 0) ++
        ((List.range d.protocol.oodPoints).map fun k =>
          V2.Sound.RO.Exchange.Strict.Sequential.readF ood (k * g.length + (i + 1)))).foldr
        (fun c a => c + kappa.toF * a) 0)) (List.range (g.length - 1)) := by
    apply List.map_congr_left; intro i _
    simp only [Function.comp_apply, toG_mul, toG_eq, hh (i + 1), getD_map_toG]
  rw [hrest]

/-! ## 5. Folding, geometry, weights and mask modes -/

theorem fibrePoint_eq (L u : ℕ) : fibrePoint L u = Rust.fibrePoint L u := by
  unfold fibrePoint Rust.fibrePoint
  exact power_eq _

theorem doubleX_M_eq (x : M) : doubleX x = Rust.doubleX x := rfl

theorem doubleX_F_eq (x : F5) : (doubleX x).toF = Rust.doubleX x.toF := by
  simp only [doubleX, Rust.doubleX, toF_sub, toF_mul, toF_two, toF_pow, toF_one]

theorem doubleX_iter_F_eq (k : ℕ) (x : F5) :
    ((doubleX^[k]) x).toF = (Rust.doubleX^[k]) x.toF := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih => simp only [Function.iterate_succ_apply, doubleX_F_eq, ih]

theorem checkedGeometry_eq (d : Description) (qs : List ℕ) (hints : Bytes) :
    checkedGeometry d qs hints = Rust.checkedGeometry d qs hints := by
  simp only [checkedGeometry, Rust.checkedGeometry, fibrePoint_eq, doubleX_M_eq]

theorem powersF_eq (x : F5) (n : ℕ) :
    (powersF x n).map F5.toF = Rust.powersF x.toF n := by
  simp [powersF, Rust.powersF, List.map_map, Function.comp_def]

def toProjected (p : Projected) : Rust.Projected :=
  ⟨p.circle.map F5.toF, p.line.map fun q => (q.1.toF, q.2.toF)⟩

theorem projected_eq (w : List F5) (geo : Geometry) :
    toProjected (projected w geo) = Rust.projected (w.map F5.toF) geo := by
  unfold toProjected projected Rust.projected
  simp only [List.length_map, List.map_flatMap, List.map_map, Function.comp_def]
  congr 1
  · apply List.flatMap_congr; intro k _
    apply List.map_congr_left; intro i _
    rw [toF_mul, toF_div, getD_map_toF, toF_four]
    congr 1
    rcases k with _ | _ | _ | _ | k <;> simp [toF_eq]
  · apply List.map_congr_left; intro i _
    simp only [toF_mul, toF_div, toF_four, toF_eq, getD_map_toF]

theorem colValue_eq (d : Description) (l : Layout) (q : Bytes) (j k : ℕ) :
    (colValue d l q j k).toF = Rust.colValue d l q j k := by
  unfold colValue Rust.colValue
  by_cases h1 : j < d.shape.nBase
  · simp [h1, toF_eq]
  · by_cases h2 : j < d.shape.nBase + d.shape.nC2
    · simp [h1, h2, readF_eq]
    · simp [h1, h2, readF_eq]

theorem channels4_F_eq (a b c d x y : F5) (k : Fin 4) :
    (channels4 a b c d x y k).toF = Rust.channels4 a.toF b.toF c.toF d.toF x.toF y.toF k := by
  fin_cases k <;> simp [channels4, Rust.channels4]

theorem channels4_G_eq (a b c d x y : G10) (k : Fin 4) :
    (channels4 a b c d x y k).toG = Rust.channels4 a.toG b.toG c.toG d.toG x.toG y.toG k := by
  fin_cases k <;> simp [channels4, Rust.channels4]

theorem jointBaseG_eq (d : Description) (l : Layout) (openings : Bytes) (g : List G10)
    (circle : List F5) (k : Fin 4) :
    (jointBaseG d l openings g circle k).toG =
      Rust.jointBaseG d l openings (g.map G10.toG) (circle.map F5.toF) k := by
  unfold jointBaseG jointBaseGA Rust.jointBaseG
  simp only [Array.getD_eq_getD_getElem?, Array.getElem?_ofFn, k.isLt, ↓reduceDIte,
    Option.getD_some, toG_add, toG_eq, sumL_range_toG]
  have hval : ∀ j,
      (sumL (List.range d.protocol.queries) fun i =>
        let q := if h : i < d.protocol.queries then
          (Array.ofFn (n := d.protocol.queries) fun i => slice openings (i.val * l.opening) l.opening)[i]'(by simp [h])
          else slice openings (i * l.opening) l.opening
        let v := colValue d l q j
        channels4 (v 0) (v 1) (v 2) (v 3) 1 1 k * circle.getD (k.val * d.protocol.queries + i) 0).toF =
      ∑ i ∈ Finset.range d.protocol.queries,
        let v := Rust.colValue d l (slice openings (i * l.opening) l.opening) j
        Rust.channels4 (v 0) (v 1) (v 2) (v 3) 1 1 k * (circle.map F5.toF).getD (k.val * d.protocol.queries + i) 0 := by
    intro j
    rw [sumL_range_toF]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hlt : i < d.protocol.queries := Finset.mem_range.mp hi
    simp only [hlt, ↓reduceDIte, Array.getElem_ofFn, toF_mul, channels4_F_eq, colValue_eq, toF_one,
      getD_map_toF]
  rw [hval 0]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [toG_mul, toG_eq, hval (j + 1), getD_map_toG]

theorem cubicG_eq (x : G10) (v : Fin 4 → G10) :
    (cubicG x v).toG = Rust.cubicG x.toG (fun k => (v k).toG) := by
  simp [cubicG, Rust.cubicG]

theorem lineSumsAndCubicG_eq (l : Layout) (openings : Bytes) (qs : List ℕ) (geo : Geometry)
    (w : List F5) (ln : List (F5 × F5)) (fold : G10 × G10) (merged : Fin 4 → G10) :
    let res := lineSumsAndCubicG l openings qs geo w ln fold merged
    (res.1.toG, res.2.1.toG, res.2.2.toG) =
      Rust.lineSumsAndCubicG l openings qs geo (w.map F5.toF)
        (ln.map fun q => (q.1.toF, q.2.toF)) (fold.1.toG, fold.2.toG) (fun k => (merged k).toG) := by
  unfold lineSumsAndCubicG Rust.lineSumsAndCubicG
  simp only [Prod.mk.injEq]
  refine ⟨cubicG_eq _ _, ?_, ?_⟩
  · rw [sumL_range_toG]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hlt : i < qs.length := Finset.mem_range.mp hi
    simp only [hlt, ↓reduceDIte, Array.getElem_ofFn, toG_mul, readG_eq, toG_eq, getD_map_toF]
  · rw [cubicG_eq]
    congr 1
    funext k
    rw [sumL_range_toG]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hlt : i < qs.length := Finset.mem_range.mp hi
    simp only [hlt, ↓reduceDIte, Array.getElem_ofFn, toG_mul, channels4_G_eq, readG_eq, toG_eq, toF_eq]
    congr 1
    have hl : (ln.map fun q => (q.1.toF, q.2.toF)).getD i (0, 0) =
        ((ln.getD i (0, 0)).1.toF, (ln.getD i (0, 0)).2.toF) := by
      simp only [List.getD_eq_getElem?_getD, List.getElem?_map, option_map_pair_getD]
    rw [hl]
    by_cases hk : k.val < 2 <;> simp [hk]

theorem finishRelationRoundG_eq (x : Bytes) (alpha claim : G10) :
    (finishRelationRoundG x alpha claim).toG =
      Rust.finishRelationRoundG x alpha.toG claim.toG := by
  unfold finishRelationRoundG Rust.finishRelationRoundG
    V2.Sound.RO.Exchange.Strict.Sequential.foldRound
  simp only [List.range_succ, List.range_zero, List.nil_append,
    List.cons_append, List.foldr_cons, List.foldr_nil]
  rw [Polynomial.ofFn_eq_sum_monomial, Polynomial.eval_finsetSum]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Polynomial.eval_monomial, Fin.val_zero,
    Fin.val_succ, add_zero]
  norm_num
  simp only [readG_eq]
  ring

private theorem finalRoundsG_loop (hash : Hash) (cert : Bytes) :
    ∀ (xs : List ℕ) (cur : G10) (st : Digest) (rs : List F5),
      (forIn (m := Option) xs (cur, st, rs) fun i p =>
        (guard (f := Option) ((slice cert (80 * i) 80).length = 80)).bind fun _ =>
        (guard (f := Option) (scanWordsCanonical (slice cert (80 * i) 80) = true)).bind fun _ =>
        (scalarF hash p.2.1 (50 + i) (slice cert (80 * i) 80)).bind fun rn =>
          pure (ForInStep.yield
            ((readG (slice cert (80 * i) 80) 1 * toG rn.1 +
              (p.1 - readG (slice cert (80 * i) 80) 0 - readG (slice cert (80 * i) 80) 0 -
                readG (slice cert (80 * i) 80) 1)) * toG rn.1 +
              readG (slice cert (80 * i) 80) 0, rn.2, p.2.2 ++ [rn.1]))).map
        (fun t => (t.1.toG, t.2.1, t.2.2.map F5.toF)) =
      forIn (m := Option) xs (cur.toG, st, rs.map F5.toF) fun i p =>
        (guard (f := Option) ((slice cert (80 * i) 80).length = 80)).bind fun _ =>
        (guard (f := Option) (scanWordsCanonical (slice cert (80 * i) 80) = true)).bind fun _ =>
        (Rust.scalarF hash p.2.1 (50 + i) (slice cert (80 * i) 80)).bind fun rn =>
          pure (ForInStep.yield
            ((V2.Sound.RO.Exchange.Strict.Sequential.readG (slice cert (80 * i) 80) 1 * Rust.toG rn.1 +
              (p.1 - V2.Sound.RO.Exchange.Strict.Sequential.readG (slice cert (80 * i) 80) 0 -
                V2.Sound.RO.Exchange.Strict.Sequential.readG (slice cert (80 * i) 80) 0 -
                V2.Sound.RO.Exchange.Strict.Sequential.readG (slice cert (80 * i) 80) 1)) * Rust.toG rn.1 +
              V2.Sound.RO.Exchange.Strict.Sequential.readG (slice cert (80 * i) 80) 0, rn.2, p.2.2 ++ [rn.1]))
  | [], _, _, _ => rfl
  | i :: is, cur, st, rs => by
    simp only [List.forIn_cons]
    rw [guard_option_bind (p := (slice cert (80 * i) 80).length = 80),
        guard_option_bind (p := (slice cert (80 * i) 80).length = 80)]
    split_ifs
    · rw [guard_option_bind (p := scanWordsCanonical (slice cert (80 * i) 80) = true),
          guard_option_bind (p := scanWordsCanonical (slice cert (80 * i) 80) = true)]
      split_ifs
      · simp only [Option.bind_eq_bind]
        rw [← scalarF_eq]
        cases scalarF hash st (50 + i) (slice cert (80 * i) 80) with
        | none => rfl
        | some rn =>
          simp only [Option.map_some, Option.bind_some]
          change (forIn (m := Option) is _ _).map _ = forIn (m := Option) is _ _
          have h := finalRoundsG_loop hash cert is
            ((readG (slice cert (80 * i) 80) 1 * toG rn.1 +
              (cur - readG (slice cert (80 * i) 80) 0 - readG (slice cert (80 * i) 80) 0 -
                readG (slice cert (80 * i) 80) 1)) * toG rn.1 +
              readG (slice cert (80 * i) 80) 0) rn.2 (rs ++ [rn.1])
          simpa only [toG_add, toG_mul, toG_sub, toG_eq, readG_eq, List.map_append,
            List.map_cons, List.map_nil] using h
      · rfl
    · rfl

theorem finalRoundsG_eq (hash : Hash) (s : Digest) (cert : Bytes) (start : G10) (n : ℕ) :
    (finalRoundsG hash s cert start n).map (fun t => (t.1.toG, t.2.1, t.2.2.map F5.toF)) =
      Rust.finalRoundsG hash s cert start.toG n := by
  unfold finalRoundsG Rust.finalRoundsG
  have h := finalRoundsG_loop hash cert (List.range n) start s []
  simp only [List.map_nil] at h
  simp only [Option.bind_eq_bind]
  rw [← h]
  cases forIn (m := Option) (List.range n) (start, s, ([] : List F5)) _ <;> rfl

theorem equalityTables_eq (r : List F5) :
    let res := equalityTables r
    (res.1.map F5.toF, res.2.map fun d i => (d i).toF) =
      Rust.equalityTables (r.map F5.toF) := by
  unfold equalityTables Rust.equalityTables
  simp only [Prod.mk.injEq, List.length_map, List.map_map, Function.comp_def]
  constructor
  · have hfold : ∀ (ls acc : List F5),
        (ls.foldl (fun t z => t.map (fun a => a - a * z) ++ t.map (· * z)) acc).map F5.toF =
        (ls.map F5.toF).foldl (fun t z => t.map (fun a => a - a * z) ++ t.map (· * z))
          (acc.map F5.toF) := by
      intro ls; induction ls with
      | nil => intro acc; rfl
      | cons z zs ih =>
        intro acc
        simp only [List.foldl_cons, List.map_cons, ih]
        congr 1
        simp [List.map_append, List.map_map, Function.comp_def]
    simpa using hfold r [1]
  · apply List.map_congr_left; intro i _
    funext j
    fin_cases j <;> simp

theorem finalMessageAtG_eq (x : Bytes) (eq : List F5) :
    (finalMessageAtG x eq).toG = Rust.finalMessageAtG x (eq.map F5.toF) := by
  unfold finalMessageAtG Rust.finalMessageAtG
  rw [sumL_range_toG, List.length_map]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [toG_mul, readG_eq, toG_eq, getD_map_toF]

theorem queryWeightMlePairs_eq (geo : Geometry) (r : List F5) (digits : List Executable.Digit)
    (w : List F5) :
    (queryWeightMlePairs geo r digits w).toF =
      Rust.queryWeightMlePairs geo (r.map F5.toF) (digits.map fun d k => (d k).toF) (w.map F5.toF) := by
  unfold queryWeightMlePairs Rust.queryWeightMlePairs
  rw [sumL_range_toF, List.length_map, List.length_map]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [toF_mul, prodL_range_toF, getD_map_toF]
  congr 1
  have hdx : (doubleX : M → M) = Rust.doubleX := funext doubleX_M_eq
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [toF_add, toF_add, toF_add, toF_one, toF_mul, toF_mul, toF_mul, toF_mul,
    toF_eq, toF_eq, hdx, getD_map_toF, getD_map_toF, getD_map_digit]

def toPointWeights (pw : PointWeights) : Rust.PointWeights :=
  ⟨pw.levels, pw.wide.map fun row => row.map fun d k => (d k).toF⟩

theorem pointWeights_eq (d : Description) (z : List (F5 × F5)) :
    toPointWeights (pointWeights d z) =
      Rust.pointWeights d (z.map fun q => (q.1.toF, q.2.toF)) := by
  unfold toPointWeights pointWeights Rust.pointWeights
  congr 1
  simp only [List.map_map, Function.comp_def]
  apply List.map_congr_left; intro pt _
  apply List.map_congr_left; intro i _
  funext k
  by_cases hi : i = 0
  · subst hi; fin_cases k <;> simp
  · simp only [hi, ↓reduceIte]
    fin_cases k
    · exact toF_one
    · exact doubleX_iter_F_eq _ _
    · exact (doubleX_F_eq _).trans (congrArg Rust.doubleX (doubleX_iter_F_eq _ _))
    · change (doubleX^[2 * i - 1] pt.1 * doubleX (doubleX^[2 * i - 1] pt.1)).toF = _
      rw [toF_mul, doubleX_F_eq, doubleX_iter_F_eq]; rfl

theorem scaleG_eq (q : List F5) (tau : ℕ) (a : G10) :
    (scaleG q tau a).toG = Rust.scaleG (q.map F5.toF) tau a.toG := by
  unfold scaleG Rust.scaleG
  simp only [List.length_map, toG_add, toG_sub, toG_mul, toG_pow, toG_one, toG_eq, getD_map_toF]

theorem succPt_eq (n : ℕ) (x : Fin n → F5) (j : Fin n) :
    (succPt n x j).toF = StarkGen.Bytecode.succPt n (fun i => (x i).toF) j := by
  unfold succPt StarkGen.Bytecode.succPt
  simp only [toF_sub, toF_add, toF_mul, toF_two, prodL_finRange_toF]
  have h : (∏ k : Fin n, (if j < k then x k else 1).toF) =
      ∏ k : Fin n, if j < k then (x k).toF else 1 := by
    refine Finset.prod_congr rfl fun k _ => ?_; split_ifs <;> simp
  rw [h]

theorem openPt_eq (n : ℕ) (o : Opening) (x : Fin n → F5) (j : Fin n) :
    (openPt n o x j).toF = StarkGen.Bytecode.openPt n o (fun i => (x i).toF) j := by
  cases o with
  | identity => rfl
  | successor => exact succPt_eq n x j
  | xor m =>
    unfold openPt StarkGen.Bytecode.openPt
    by_cases hb : m.testBit (n - 1 - j.val) = true
    · simp [hb]
    · simp [hb]

theorem openingPoint_eq (o : Opening) (alpha : List F5) :
    (openingPoint o alpha).map F5.toF = Rust.openingPoint o (alpha.map F5.toF) := by
  unfold openingPoint Rust.openingPoint
  rw [List.map_ofFn, List.length_map]
  congr 1; funext i
  rw [Function.comp_apply, openPt_eq]
  congr 1; funext j
  exact (getD_map_toF alpha j.val).symm

theorem openingTerm_eq (d : Description) (alpha : List F5) (fold : G10 × G10) (r : List F5)
    (kappa : F5) (j : ℕ) :
    (openingTerm d alpha fold r kappa j).toG =
      Rust.openingTerm d (alpha.map F5.toF) (fold.1.toG, fold.2.toG) (r.map F5.toF) kappa.toF j := by
  unfold openingTerm Rust.openingTerm
  rw [← openingPoint_eq, toG_mul, toG_mul, scaleG_eq, scaleG_eq, toG_eq, toF_mul,
    toF_pow, prodL_range_toF, List.length_map]
  congr 3
  refine Finset.prod_congr rfl fun i _ => ?_
  simp only [toF_add, toF_sub, toF_mul, toF_one, toF_two, getD_map_toF]

theorem wideTerm_eq (wf : List Executable.Digit) (digits : List Executable.Digit) (u v : Fin 4) :
    (wideTerm wf digits u v).toF =
      Rust.wideTerm (wf.map fun d k => (d k).toF) (digits.map fun d k => (d k).toF) u v := by
  unfold wideTerm Rust.wideTerm
  simp only [toF_mul, getD_map_digit, prodL_range_toF, List.length_map]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [sumL_finRange_toF]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [toF_mul]

theorem atTableG_eq (pw : PointWeights) (d : Description) (alpha : List F5) (fold : G10 × G10)
    (kappa : F5) (r eq : List F5) (digits : List Executable.Digit) :
    (atTableG pw d alpha fold kappa r eq digits).toG =
      Rust.atTableG (toPointWeights pw) d (alpha.map F5.toF) (fold.1.toG, fold.2.toG)
        kappa.toF (r.map F5.toF) (eq.map F5.toF) (digits.map fun d k => (d k).toF) := by
  unfold atTableG Rust.atTableG
  rw [toG_div, toG_sixteen, toG_add, sumL_finRange_toG, sumL_range_toG]
  congr 1
  congr 1
  · refine Finset.sum_congr rfl fun v _ => ?_
    rw [toG_mul, toG_pow, sumL_finRange_toG]
    congr 1
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [toG_mul, toG_pow, toG_eq, sumL_range_toF]
    congr 2
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [toF_mul, toF_pow, wideTerm_eq]
    congr 1
    have hp : (toPointWeights pw).wide.getD j [] =
        (pw.wide.getD j []).map fun d k => (d k).toF := by
      simp only [toPointWeights, List.getD_eq_getElem?_getD, List.getElem?_map]
      cases pw.wide[j]? <;> simp
    rw [hp]
  · refine Finset.sum_congr rfl fun j _ => openingTerm_eq d alpha fold r kappa j

theorem maskMatrix_eq (d : Description) (suffix : Option Declared.Layout) (alpha eq : List F5)
    (kappa : F5) (u v : Fin 4) :
    (maskMatrix d suffix alpha eq kappa u v).toF =
      Rust.maskMatrix d suffix (alpha.map F5.toF) (eq.map F5.toF) kappa.toF u v := by
  unfold maskMatrix Rust.maskMatrix
  rw [toF_add, sumL_range_toF]
  congr 1
  · cases suffix with
    | none => exact toF_zero
    | some a =>
      rw [sumL_range_toF, List.length_map]
      refine Finset.sum_congr rfl fun b _ => ?_
      by_cases hb : Declared.boundaryBit a (16 * b + 4 * v.val + u.val) = true
      · simp only [hb, ↓reduceIte, getD_map_toF]
      · simp only [hb, Bool.false_eq_true, ↓reduceIte, toF_zero]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [sumL_range_toF]
    refine Finset.sum_congr rfl fun l _ => ?_
    by_cases hm : maskPosition d suffix i l % 4 = u.val ∧ (maskPosition d suffix i l / 4) % 4 = v.val
    · simp only [hm, and_self, ↓reduceIte, toF_mul, toF_pow, getD_map_toF]
    · simp only [hm, ↓reduceIte, toF_zero]

theorem withMask_eq (suffix : Option Declared.Layout) (pw : PointWeights) (d : Description)
    (alpha : List F5) (fold : G10 × G10) (kappa : F5) (r eq : List F5)
    (digits : List Executable.Digit) :
    (withMask suffix pw d alpha fold kappa r eq digits).toG =
      Rust.withMask suffix (toPointWeights pw) d (alpha.map F5.toF) (fold.1.toG, fold.2.toG)
        kappa.toF (r.map F5.toF) (eq.map F5.toF) (digits.map fun d k => (d k).toF) := by
  unfold withMask Rust.withMask
  rw [toG_add, atTableG_eq, toG_div, toG_sixteen, sumL_finRange_toG]
  congr 2
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [toG_mul, toG_pow, sumL_finRange_toG]
  congr 1
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [toG_mul, toG_pow, toG_eq, maskMatrix_eq]

theorem tableFor_eq (d : Description) (suffix : Option Declared.Layout) (pw : PointWeights)
    (alpha : List F5) (fold : G10 × G10) (kappa : F5) (r eq : List F5)
    (digits : List Executable.Digit) :
    (tableFor d suffix pw d alpha fold kappa r eq digits).toG =
      Rust.tableFor d suffix (toPointWeights pw) d (alpha.map F5.toF) (fold.1.toG, fold.2.toG)
        kappa.toF (r.map F5.toF) (eq.map F5.toF) (digits.map fun d k => (d k).toF) := by
  unfold tableFor Rust.tableFor
  split_ifs
  · exact withMask_eq suffix pw d alpha fold kappa r eq digits
  · exact atTableG_eq pw d alpha fold kappa r eq digits

end StarkGen.FiatShamir.Discharge.Executable
