import StarkGen.Bytecode.FibBound

open V2.Sound
namespace StarkGen.Bytecode.Fibonacci

def vector (n b q : ℕ) : Description where
  shape := ⟨n,2,1,1,[.identity,.successor],List.range (n/2)⟩
  protocol := ⟨b,q,8,64,2,16,n+2,4,n+2,true,3,5,4,[2,2],5,0,0,0⟩
  domains := .ascii "ASPIS-STARK:TEST:SEED" "ASPIS-STARK:TEST:OPENING" 1
  slotNodes := let k := q*(n+b-2); (k,k,k)
  pubs := [.base,.base,.base]
  consts := []
  poseidon := none
  rowSets := []
  tables := []
  nRegs := 23
  code := [.ldcol 2 0 0, .ldcol 3 1 0, .ldcol 4 0 1, .ldcol 5 1 1, .rowsel 6 0,
    .rowsel 7 (2^n-1), .sub 8 1 7, .sub 9 4 3, .mul 10 8 9, .add 11 2 3, .sub 12 5 11,
    .mul 13 8 12, .ldpub 14 0, .ldpub 15 1, .ldpub 16 2, .sub 17 2 14, .mul 18 6 17,
    .sub 19 3 15, .mul 20 6 19, .sub 21 3 16, .mul 22 7 21, .emit 10, .emit 13,
    .emit 18, .emit 20, .emit 22]

private def sizes (n q L N t u k₀ k₁ k₂ : ℕ) : Config where
  n := n
  dR := n+2
  L := L
  cols := 4
  base := 2
  lanes := 5
  helpers := 0
  links := 0
  dLink := 0
  openings := 3
  k := 2
  dO := 2^n
  N₀ := N
  N₁ := N/4
  N₂ := N/16
  d₁ := 2^n/4-1
  d₂ := 2^n/16-1
  T₀ := t
  T₁ := 4*u
  T₂ := u
  K₀ := k₀
  K₁ := k₁
  K₂ := k₂
  dF := 6
  q := q
  f := n-4
  a := atom
  b := atom^2
  c := accepted

private theorem small (n q L N t u k₀ k₁ k₂ : ℕ)
    (hl : L ≤ 665) (hn : n ≤ 12) (hq : q ≤ 21)
    (h₀ : k₀ ≤ 10^15) (h₁ : k₁ ≤ 10^15) (h₂ : k₂ ≤ 10^15)
    (hd : 2^n ≤ 4096) (hp : L.choose 2 ≤ 220780)
    (i : Test) (hi : i ≠ Test.queries) :
    (sizes n q L N t u k₀ k₁ k₂).rowCost i ≤ 1000000 * atom ∨
    (sizes n q L N t u k₀ k₁ k₂).rowCost i ≤ (1000:ℚ)^6 * atom^2 := by
  have hL : (L:ℚ) ≤ 665 := by exact_mod_cast hl
  have hN : (n:ℚ) ≤ 12 := by exact_mod_cast hn
  have hQ : ((q-1:ℕ):ℚ) ≤ 21 := by exact_mod_cast (show q-1 ≤ 21 by omega)
  have hf : ((n-4:ℕ):ℚ) ≤ 12 := by exact_mod_cast (show n-4 ≤ 12 by omega)
  have a := atom_nonneg
  have hA : (k₀:ℚ) ≤ 1000^5 := by exact_mod_cast (show k₀ ≤ 1000^5 by omega)
  have hB : (k₁:ℚ) ≤ 1000^5 := by exact_mod_cast (show k₁ ≤ 1000^5 by omega)
  have hC : (k₂:ℚ) ≤ 1000^5 := by exact_mod_cast (show k₂ ≤ 1000^5 by omega)
  cases i
  case queries => contradiction
  case ood =>
    right
    apply ood _ _ (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    have p : (L.choose 2 : ℚ) ≤ 220780 := by exact_mod_cast hp
    have r : ((2^n : ℕ) : ℚ) ≤ 4096 := by exact_mod_cast hd
    exact (mul_le_mul p (pow_le_pow_left₀ (by positivity)
      (mul_le_mul_of_nonneg_right r (by norm_num : (0:ℚ) ≤ 2)) 2)
      (sq_nonneg _) (by norm_num)).trans (by norm_num)
  case affineBatch | fold₀ | fold₁ =>
    right
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg atom)
    norm_num [sizes]
    <;> linarith
  case equality =>
    left
    exact mul_le_mul_of_nonneg_right ((mul_le_mul hN hL (by positivity) (by norm_num)).trans
      (by norm_num)) a
  case masked =>
    left
    apply mul_le_mul_of_nonneg_right _ a
    change (n:ℚ) * ((n+2:ℕ):ℚ) * L ≤ 1000000
    have hd' : ((n+2:ℕ):ℚ) ≤ 14 := by exact_mod_cast (show n+2 ≤ 14 by omega)
    exact (mul_le_mul (mul_le_mul hN hd' (by positivity) (by norm_num)) hL
      (by positivity) (by norm_num)).trans (by norm_num)
  all_goals
    left
    norm_num [Config.rowCost,Config.copyDeg,Config.claims,sizes]
    <;> first | positivity | apply mul_le_mul_of_nonneg_right _ a; linarith | linarith

private theorem threshold (x c m : ℕ) (hc : (x+99)/100 = c)
    (hlo : m*m < c) (hhi : c < (m+1)*(m+1)) : leastThreshold x = m+1 := by
  have hs : Nat.sqrt c = m := (Nat.eq_sqrt.mpr ⟨hlo.le,hhi⟩).symm
  simp only [leastThreshold,hc,hs,ite_eq_right hlo.ne]

theorem registered_10_13 : Registered (vector 10 13 21) ∧ Scope (vector 10 13 21) := by
  have hd : (configOf (vector 10 13 21)).withM31 =
      sizes 10 21 469 8388608 101951 6372 30488541178539 22956078063841 5807341176865 := by
    have h := threshold (121*1024*8388608) 10393820857 101950 (by omega) (by omega) (by omega)
    simp only [configOf,vector,show (2:ℕ)^10 = 1024 by omega,
      show (2:ℕ)^(10+13) = 8388608 by omega,h]
    rfl
  refine ⟨⟨?_,?_,?_⟩,?_⟩
  · unfold validOk
    simp only [Bool.and_eq_true]
    repeat' constructor
  · rfl
  · rw [hd]
    apply decide_eq_true
    refine ⟨?_,by decide,by decide,by decide,upper _ ?_ ?_⟩
    · unfold Config.WFc
      refine ⟨atom_nonneg,sq_nonneg _,accepted_bound.1,?_⟩
      decide
    · change ((25487:ℚ)/2097152)^21 ≤ _
      exact q21 _ (by positivity) (by norm_num)
    · apply small <;> (try rw [Nat.choose_two_right]) <;> decide
  · exact ⟨rfl,rfl,rfl,rfl,rfl⟩

#print axioms registered_10_13

theorem registered_10_14 : Registered (vector 10 14 19) ∧ Scope (vector 10 14 19) := by
  have hd : (configOf (vector 10 14 19)).withM31 =
      sizes 10 19 665 16777216 144180 9012 121954164714155 91824312255364 23229364707459 := by
    have h := threshold (121*1024*16777216) 20787641713 144179 (by omega) (by omega) (by omega)
    simp only [configOf,vector,show (2:ℕ)^10 = 1024 by omega,
      show (2:ℕ)^(10+14) = 16777216 by omega,h]
    rfl
  refine ⟨⟨?_,?_,?_⟩,?_⟩
  · unfold validOk
    simp only [Bool.and_eq_true]
    repeat' constructor
  · rfl
  · rw [hd]
    apply decide_eq_true
    refine ⟨?_,by decide,by decide,by decide,upper _ ?_ ?_⟩
    · unfold Config.WFc
      refine ⟨atom_nonneg,sq_nonneg _,accepted_bound.1,?_⟩
      decide
    · change ((36047:ℚ)/4194304)^19 ≤ _
      exact q19 _ (by positivity) (by norm_num)
    · apply small <;> (try rw [Nat.choose_two_right]) <;> decide
  · exact ⟨rfl,rfl,rfl,rfl,rfl⟩

#print axioms registered_10_14

theorem registered_12_13 : Registered (vector 12 13 21) ∧ Scope (vector 12 13 21) := by
  have hd : (configOf (vector 12 13 21)).withM31 =
      sizes 12 21 469 33554432 407801 25488 121954164714155 91555032747284 22956078063841 := by
    have h := threshold (121*4096*33554432) 166301133702 407800 (by omega) (by omega) (by omega)
    simp only [configOf,vector,show (2:ℕ)^12 = 4096 by omega,
      show (2:ℕ)^(12+13) = 33554432 by omega,h]
    rfl
  refine ⟨⟨?_,?_,?_⟩,?_⟩
  · unfold validOk
    simp only [Bool.and_eq_true]
    repeat' constructor
  · rfl
  · rw [hd]
    apply decide_eq_true
    refine ⟨?_,by decide,by decide,by decide,upper _ ?_ ?_⟩
    · unfold Config.WFc
      refine ⟨atom_nonneg,sq_nonneg _,accepted_bound.1,?_⟩
      decide
    · change ((101951:ℚ)/8388608)^21 ≤ _
      exact q21 _ (by positivity) (by norm_num)
    · apply small <;> (try rw [Nat.choose_two_right]) <;> decide
  · exact ⟨rfl,rfl,rfl,rfl,rfl⟩

#print axioms registered_12_13

end StarkGen.Bytecode.Fibonacci
