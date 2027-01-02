import StarkGen.FiatShamir.Query
import StarkGen.FiatShamir.Grammar
import StarkGen.Bytecode.AirOf
import StarkGen.RegisteredDomain
import P4.Blocks
import P4.Draw
import Mathlib.Algebra.BigOperators.Fin

/-!
# Parametric stream schedule, byte-oracle packing, predecessor routing, and costs

Generalises `P4/Scan.lean`, `P4/Schedule.lean`, `P5/Exchange.lean`,
`P5/Packing.lean`, `P5/Causal.lean`, and `P5/Reserve.lean` to every registered
description `d : Description` (`Registered d`) and both transcript seed formats
(`SeedFormat.bound` and `SeedFormat.unbound`).

For every `d`:
* `genSchedule d hreg e` matches the coin space of `StarkGen.IOP.Game (cfgOf d)`
  stage for stage (`genEncodable`), with per-stage density inflation at most
  `genFactor d` (`genLimits`).
* `genSupply d hreg e Q` couples a `Q`-step byte oracle (`byteRun`) with grouped
  random-oracle answers via the involutive causal exchange `shuffle` (`genBytes`),
  using predecessor-based routing `genLocate` / `genProposed`.
* `verifierCalls d`, `genReadLimit (cfgOf d)`, `genSubmission d`, and
  `genError d Q k L` generalise `1369`, `readLimit`, `submissionNK`, and
  `errorNK Q k L` of the pinned payment proof.
-/

open Finset
open V2.Sound V2.Sound.RO
open V2.Sound.Record (excluded excluded_size)
open StarkGen StarkGen.Bytecode StarkGen.Domain
open scoped Classical V2.Sound.Concrete

noncomputable section
namespace StarkGen.FiatShamir

/-! ## 1. Parametric query-set scan (`P4/Scan.lean` for arbitrary `draws`, `q`) -/

def collectN {I : Type} (q : ℕ) : (n : ℕ) → (Fin n → I) → Finset I → Finset I
  | 0, _, s => s
  | n + 1, x, s => if s.card = q then s else collectN q n (Fin.tail x) (insert (x 0) s)

/-! ## 2. Parametric streams and grouped sampler (`P4/Schedule.lean`) -/

structure GenStream where
  X : Type
  Y : Type
  [fx : Fintype X]
  [fy : Fintype Y]
  [nx : Nonempty X]
  [ny : Nonempty Y]
  count : ℕ
  draw : X → Option Y
  a : ℚ
  law : ∀ y, prob (event fun x => draw x = some y) ≤ a

attribute [instance] GenStream.fx GenStream.fy GenStream.nx GenStream.ny

def genInflation (t : GenStream) : ℚ := (t.a * Fintype.card t.Y) ^ t.count

theorem genStream_density (t : GenStream) {Z : Type} [Fintype Z]
    (decode : (Fin t.count → t.Y) ≃ Z) :
    Density (pack t.draw decode) (genInflation t) := by
  intro z
  apply (packed t.draw decode t.law z).trans
  rw [genInflation, ← Fintype.card_congr decode, Fintype.card_pi_const, Nat.cast_pow,
    mul_pow, mul_div_cancel_right₀ _ (by positivity)]

abbrev GenRaw (schedule : Test → GenStream) := ∀ i, Fin (schedule i).count → (schedule i).X
abbrev GenPacking (schedule : Test → GenStream) (s : Test → Stage) :=
  ∀ i, (Fin (schedule i).count → (schedule i).Y) ≃ (s i).coins

def genGrouped {schedule : Test → GenStream} {s : Test → Stage}
    (decode : GenPacking schedule s) : Sampler s (GenRaw schedule) :=
  fun i x => pack (schedule i).draw (decode i) (x i)

theorem genGrouped_density {schedule : Test → GenStream} {s : Test → Stage}
    (decode : GenPacking schedule s) (i : Test) :
    Density (genGrouped decode i) (genInflation (schedule i)) := by
  intro z
  let e := Equiv.piSplitAt i (fun j => Fin (schedule j).count → (schedule j).X)
  have h := sections e (fun _ => event fun x =>
    pack (schedule i).draw (decode i) x = some z)
    (fun _ => genStream_density (schedule i) (decode i) z)
  apply le_trans _ h
  apply prob_mono
  intro x hx
  rw [occurs] at hx ⊢
  rw [occurs]
  exact hx

abbrev orderF := Fintype.card F
local instance : NeZero orderF := ⟨Fintype.card_ne_zero⟩

theorem f_size : (orderF : ℚ) = base ^ 5 := by
  unfold orderF
  rw [← Nat.card_eq_fintype_card, card_f, p, Nat.cast_pow, Nat.cast_sub (by decide),
    Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
  rfl

def genFieldStream (e : Fin orderF ≃ F) (n : ℕ) : GenStream where
  X := Digest
  Y := F
  count := n
  draw x := some (reduce e x)
  a := atom
  law y := by simpa only [Option.some.injEq] using reduction e f_size y

def genCircleStream (d : Description) (e : Fin orderF ≃ F) : GenStream where
  X := Fin d.protocol.oodMaxAttempts → Digest
  Y := Outside excluded
  count := d.protocol.oodPoints
  draw := outsideDraw excluded (reduce e) d.protocol.oodMaxAttempts
  a := accepted
  law := outside_mass excluded (reduce e) (reduction e f_size)
    (by rw [excluded_size, p, Nat.cast_sub (by decide), Nat.cast_pow, Nat.cast_ofNat,
      Nat.cast_one]; rfl) d.protocol.oodMaxAttempts

theorem protocol_query_draws_le {d : Description} (hreg : Registered d) :
    d.protocol.queryDraws ≤ 8 * d.protocol.queryBlocks := by
  have hv := hreg.1
  simp only [validOk, protocolOk, Bool.and_eq_true, decide_eq_true_eq] at hv
  omega

def genQueryStream (d : Description) (hreg : Registered d) : GenStream :=
  haveI : Nonempty (StarkGen.Sample (cfgOf d) (Last (depthOf d hreg))) := sample_exists d hreg
  { X := Fin (8 * d.protocol.queryBlocks) → IOP.Line₁ (Last (depthOf d hreg))
    Y := OrderedSample (cfgOf d) (Last (depthOf d hreg))
    count := 1
    draw := chooseOrdered (cfgOf d) d.protocol.queryDraws
    a := 1 / Fintype.card (OrderedSample (cfgOf d) (Last (depthOf d hreg)))
    law := by
      intro s
      exact scan_densityN (I := Last (depthOf d hreg)) (cfgOf d)
        (8 * d.protocol.queryBlocks) d.protocol.queryDraws s }

/-- The fifteen-stage random-oracle stream schedule of a registered description `d`. -/
def genSchedule (d : Description) (hreg : Registered d) (e : Fin orderF ≃ F) : Test → GenStream
  | .copy => genFieldStream e 4
  | .theta => genFieldStream e 1
  | .equality => genFieldStream e (cfgOf d).n
  | .mu => genFieldStream e 1
  | .eta => genFieldStream e 1
  | .masked => genFieldStream e (cfgOf d).n
  | .ood => genCircleStream d e
  | .affineBatch => genFieldStream e (2 * ((cfgOf d).cols - 1))
  | .kappa => genFieldStream e 1
  | .fold₀ => genFieldStream e 2
  | .fold₁ => genFieldStream e 2
  | .queries => genQueryStream d hreg
  | .residual => genFieldStream e 1
  | .finalBatch => genFieldStream e 1
  | .finalRounds => genFieldStream e (cfgOf d).f

theorem genEncodable (d : Description) (hreg : Registered d) (e : Fin orderF ≃ F) :
    haveI : Nonempty (StarkGen.Sample (cfgOf d) (Last (depthOf d hreg))) := sample_exists d hreg
    Nonempty (GenPacking (genSchedule d hreg e)
      (IOP.Game (cfgOf d) (geometry (cfgOf d) (depthOf d hreg)) excluded)) := by
  haveI : Nonempty (StarkGen.Sample (cfgOf d) (Last (depthOf d hreg))) := sample_exists d hreg
  have hG : Nat.card G = Nat.card F ^ 2 := by
    rw [field_tower.2, card_f, ← pow_mul]
  refine ⟨fun i => Fintype.equivOfCardEq ?_⟩
  rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card]
  cases i <;>
    simp only [genSchedule, genFieldStream, genCircleStream, genQueryStream, IOP.Game, stage,
      Coeff, Nat.card_prod, Nat.card_fun, Nat.card_fin, pow_one, hG]
  all_goals first
    | rfl
    | ring

/-- Largest number of quintic field draws in one stage of `d`.
For payment (`n = 10`, `cols = 30`), this is `58`. -/
def maxFieldCount (d : Description) : ℕ :=
  max (max 4 d.shape.n) (2 * (d.shape.nCols - 1))

/-- Density inflation factor of `d` across all fifteen stages.
For payment (`maxFieldCount = 58`, `oodPoints = 3`), this equals `V2.Sound.RO.factor`. -/
def genFactor (d : Description) : ℚ :=
  max (max 1 ((atom * base ^ 5) ^ maxFieldCount d))
      ((accepted * (base ^ 5 - base)) ^ d.protocol.oodPoints)

theorem genFactor_ge_one (d : Description) : 1 ≤ genFactor d :=
  le_trans (le_max_left _ _) (le_max_left _ _)

theorem genFactor_nonneg (d : Description) : 0 ≤ genFactor d :=
  zero_le_one.trans (genFactor_ge_one d)

theorem genLimits (d : Description) (hreg : Registered d) (e : Fin orderF ≃ F) (i : Test) :
    genInflation (genSchedule d hreg e i) ≤ genFactor d := by
  haveI : Nonempty (StarkGen.Sample (cfgOf d) (Last (depthOf d hreg))) := sample_exists d hreg
  have fld (n : ℕ) (hn : n ≤ maxFieldCount d) : genInflation (genFieldStream e n) ≤ genFactor d := by
    change (atom * (orderF : ℚ)) ^ n ≤ _
    rw [f_size]
    unfold genFactor
    refine le_trans ?_ (le_max_left _ _)
    rcases le_total 1 (atom * base ^ 5) with h | h
    · exact (pow_le_pow_right₀ h hn).trans (le_max_right _ _)
    · have hb := (by norm_num : (0 : ℚ) ≤ 200).trans base_lower
      exact (pow_le_one₀ (mul_nonneg atom_nonneg (by positivity)) h).trans (le_max_left _ _)
  have hn_le : (cfgOf d).n ≤ maxFieldCount d := le_trans (le_max_right _ _) (le_max_left _ _)
  have hf_le : (cfgOf d).f ≤ maxFieldCount d := by
    have : (cfgOf d).f ≤ (cfgOf d).n := by
      change d.shape.n - 4 ≤ d.shape.n; omega
    exact this.trans hn_le
  have h4_le : 4 ≤ maxFieldCount d := le_trans (le_max_left _ _) (le_max_left _ _)
  have haff_le : 2 * ((cfgOf d).cols - 1) ≤ maxFieldCount d := le_max_right _ _
  cases i with
  | copy => exact fld 4 h4_le
  | theta => exact fld 1 (by omega)
  | equality => exact fld _ hn_le
  | mu => exact fld 1 (by omega)
  | eta => exact fld 1 (by omega)
  | masked => exact fld _ hn_le
  | affineBatch => exact fld _ haff_le
  | kappa => exact fld 1 (by omega)
  | fold₀ => exact fld 2 (by omega)
  | fold₁ => exact fld 2 (by omega)
  | residual => exact fld 1 (by omega)
  | finalBatch => exact fld 1 (by omega)
  | finalRounds => exact fld _ hf_le
  | ood =>
    unfold genFactor
    refine le_trans ?_ (le_max_right _ _)
    change (accepted * (Fintype.card (Outside excluded) : ℚ)) ^ d.protocol.oodPoints ≤ _
    have h : Fintype.card (Outside excluded) + excluded.card = orderF := by
      unfold Outside
      rw [Fintype.card_subtype_compl, Fintype.card_coe]
      exact Nat.sub_add_cancel (card_le_univ _)
    have hc : (Fintype.card (Outside excluded) : ℚ) + excluded.card = orderF := by exact_mod_cast h
    have ex : (excluded.card : ℚ) = base := by
      rw [excluded_size, p, Nat.cast_sub (by decide), Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
      rfl
    rw [f_size, ex] at hc
    rw [show (Fintype.card (Outside excluded) : ℚ) = base ^ 5 - base from eq_sub_of_add_eq hc]
  | queries =>
    change (1 / (Fintype.card (OrderedSample (cfgOf d) (Last (depthOf d hreg))) : ℚ) *
      Fintype.card (OrderedSample (cfgOf d) (Last (depthOf d hreg)))) ^ 1 ≤ _
    rw [pow_one, div_mul_cancel₀ _ (by positivity)]
    exact genFactor_ge_one d

/-! ## 3. Involutive causal exchange (`P5/Exchange.lean`) and parametric packing (`P5/Packing.lean`) -/

abbrev Words (n : ℕ) := Fin n → Digest
abbrev Supply (n : ℕ) (J : Type) := Words n × (J → Digest)
abbrev Route (n : ℕ) (J : Type) := (i : Fin n) → Words i.val → Option J
abbrev Trace := List (Bytes × Digest)
abbrev User := ℕ → Trace → Bytes
abbrev Tape (X : Type) (Q : ℕ) := Fin Q → Answer X

def past {Q : ℕ} (i : Fin Q) (w : Words Q) : Words i.val :=
  fun j => w ⟨j.val, lt_trans j.isLt i.isLt⟩

def trade {Q : ℕ} {J : Type} (i : Fin Q) (j : Option J) (w : Supply Q J) : Supply Q J :=
  match j with
  | none => w
  | some k => (Function.update w.1 i (w.2 k), Function.update w.2 k (w.1 i))

theorem earlier {Q : ℕ} {J : Type} (i : Fin Q) (j : Option J) (w : Supply Q J) :
    past i (trade i j w).1 = past i w.1 := by
  cases j with
  | none => rfl
  | some k =>
    funext r
    exact Function.update_of_ne (ne_of_lt (show
      (⟨r.val, lt_trans r.isLt i.isLt⟩ : Fin Q) < i from r.isLt)) _ _

theorem twice {Q : ℕ} {J : Type} (i : Fin Q) (j : Option J) (w : Supply Q J) :
    trade i j (trade i j w) = w := by
  cases j <;> simp [trade]

def swap {Q : ℕ} {J : Type} (route : Route Q J) (i : Fin Q) : Equiv.Perm (Supply Q J) :=
  (show Function.Involutive (fun w : Supply Q J => trade i (route i (past i w.1)) w) from
    fun w => by simp only [earlier, twice]).toPerm

def shuffle {Q : ℕ} {J : Type} (route : Route Q J) : ℕ → Equiv.Perm (Supply Q J)
  | 0 => Equiv.refl _
  | n + 1 => if hn : n < Q then (shuffle route n).trans (swap route ⟨n, hn⟩) else shuffle route n

def answers {Q : ℕ} {J : Type} (route : Route Q J) (w : Supply Q J) := (shuffle route Q w).1

theorem stable {Q : ℕ} {J : Type} (route : Route Q J) (w : Supply Q J) (i : Fin Q)
    (n : ℕ) (hn : n ≤ Q) (hi : i.val < n) :
    (shuffle route n w).1 i = answers route w i := by
  unfold answers
  suffices ∀ t, n ≤ t → t ≤ Q → (shuffle route n w).1 i = (shuffle route t w).1 i from
    this Q hn le_rfl
  intro t ht
  induction t, ht using Nat.le_induction with
  | base => exact fun _ => rfl
  | succ t ht ih =>
    intro h
    rw [ih (by omega), shuffle, dite_eq_left (show t < Q from h), Equiv.trans_apply]
    let k : Fin Q := ⟨t, h⟩
    change _ = (trade k (route k _) _).1 i
    have ne : i ≠ k := ne_of_lt (show i < k from Nat.lt_of_lt_of_le hi ht)
    cases route k (past k (shuffle route t w).1) <;> simp [trade, ne]

theorem reveal {Q : ℕ} {J : Type} (route : Route Q J) (w : Supply Q J) (i : Fin Q)
    (unused : ∀ j : Fin Q, j < i → ∀ k, route i (past i (answers route w)) = some k →
      route j (past j (answers route w)) ≠ some k) :
    answers route w i = (route i (past i (answers route w))).elim (w.1 i) w.2 := by
  have history (j : Fin Q) : past j (shuffle route j.val w).1 = past j (answers route w) := by
    funext l
    exact stable route w _ _ j.isLt.le l.isLt
  have atStep (j : Fin Q) : shuffle route (j.val + 1) w =
      trade j (route j (past j (answers route w))) (shuffle route j.val w) := by
    rw [shuffle, dite_eq_left j.isLt, Equiv.trans_apply, ← history]; rfl
  have untouched (t : ℕ) (ht : t ≤ i.val) :
      (shuffle route t w).1 i = w.1 i ∧
      ∀ k, route i (past i (answers route w)) = some k → (shuffle route t w).2 k = w.2 k := by
    induction t with
    | zero => exact ⟨rfl, fun _ _ => rfl⟩
    | succ t ih =>
      let j : Fin Q := ⟨t, by omega⟩
      obtain ⟨a, b⟩ := ih (by omega)
      have lt : j < i := ht
      change (shuffle route (j.val + 1) w).1 i = _ ∧ _
      rw [atStep]
      cases he : route j (past j (answers route w)) with
      | none => exact ⟨a, b⟩
      | some k =>
        refine ⟨(Function.update_of_ne (Ne.symm lt.ne) _ _).trans a, ?_⟩
        intro l hl
        have ne : l ≠ k := by rintro rfl; exact unused j lt l hl he
        exact (Function.update_of_ne ne _ _).trans (b l hl)
  rw [← stable route w i (i.val + 1) i.isLt (by omega), atStep]
  obtain ⟨a, b⟩ := untouched i.val le_rfl
  cases he : route i (past i (answers route w)) with
  | none => exact a
  | some k => simpa [trade] using b k he

theorem exchange_law {Q : ℕ} {J : Type} [Fintype J] (route : Route Q J) (E : Words Q → Prop) :
    prob (event fun w => E (answers route w)) = prob (event E) := by
  rw [show (fun w => E (answers route w)) = (fun w => E (shuffle route Q w).1) from rfl,
    transport (shuffle route Q) (fun v => E v.1)]
  have h := independent E (fun _ : J → Digest => True)
  simpa [prob, event, Fintype.card_prod] using h

def byteRun (user : User) : (n : ℕ) → Trace → Words n → Trace
  | 0, l, _ => l
  | n + 1, l, w =>
    let k := user n l
    let y := (l.lookup k).getD (w 0)
    byteRun user n ((k, y) :: l) (Fin.tail w)

theorem changeTape {Q : ℕ} {J T : Type} [Fintype J] [Fintype T]
    (user : User) (route : Route Q J) (f : T ≃ Supply Q J) (E : Trace → Prop) :
    prob (event fun w => E (byteRun user Q [] w)) =
      prob (event fun v => E (byteRun user Q [] (answers route (f v)))) := by
  rw [← exchange_law route (fun w => E (byteRun user Q [] w))]
  exact (transport f (fun w => E (byteRun user Q [] (answers route w)))).symm

def pairEquiv (A : Type) (B C : A → Type) :
    ((∀ i, B i) × (∀ i, C i)) ≃ (∀ i, B i × C i) :=
  (Equiv.arrowProdEquivProdArrow A B C).symm

def treeLevels (d : Description) : ℕ := d.shape.n + d.protocol.logBlowup - 2

theorem treeLevels_le_32 {d : Description} (hreg : Registered d) : treeLevels d ≤ 32 := by
  have hb := depth_bound d hreg
  unfold treeLevels; omega

def lineCardEquiv (d : Description) (hreg : Registered d) :
    IOP.Line₁ (Last (depthOf d hreg)) ≃ Fin (2 ^ treeLevels d) := by
  refine finProdFinEquiv.trans (finCongr ?_)
  have hn : 8 ≤ d.shape.n := by
    have hv := hreg.1
    simp only [validOk, shapeOk, Bool.and_eq_true, decide_eq_true_eq] at hv
    omega
  change 2 ^ (d.shape.n + d.protocol.logBlowup - 4) * 4 = 2 ^ treeLevels d
  unfold treeLevels
  rw [show (4 : ℕ) = 2 ^ 2 by rfl, ← pow_add]
  congr 1
  omega

theorem line_index (d : Description) (reg : Registered d) (u : First (depthOf d reg)) :
    (lineCardEquiv d reg u).val = idx u := Nat.add_comm _ _

def genWordEquiv (d : Description) (hreg : Registered d) :
    (IOP.Line₁ (Last (depthOf d hreg)) × Fin (2 ^ (32 - treeLevels d))) ≃ Fin (2 ^ 32) := by
  have hmul : 2 ^ treeLevels d * 2 ^ (32 - treeLevels d) = 2 ^ 32 := by
    rw [← pow_add, Nat.add_sub_of_le (treeLevels_le_32 hreg)]
  exact ((Equiv.prodCongr (lineCardEquiv d hreg) (Equiv.refl _)).trans
    ((Equiv.prodComm _ _).trans finProdFinEquiv)).trans
    (finCongr (by rw [mul_comm, hmul]))

def genScanWords (d : Description) (hreg : Registered d) :
    ((Fin (8 * d.protocol.queryBlocks) → IOP.Line₁ (Last (depthOf d hreg))) ×
      (Fin (8 * d.protocol.queryBlocks) → Fin (2 ^ (32 - treeLevels d)))) ≃
      (Fin d.protocol.queryBlocks → Digest) :=
  let hrad : (2 ^ 32) ^ 8 = radix := by unfold radix; norm_num
  (pairEquiv _ _ _).trans <| (Equiv.piCongrRight (fun _ => genWordEquiv d hreg)).trans <|
    (Equiv.arrowCongr (byteOffset d.protocol.queryBlocks).symm
      (Equiv.refl _)).trans <|
      (Equiv.curry _ _ _).trans (Equiv.piCongrRight (fun _ =>
        (finFunctionFinEquiv (m := 2 ^ 32) (n := 8)).trans (finCongr hrad)))

def genWidth (d : Description) : Test → ℕ
  | .queries => d.protocol.queryBlocks
  | .ood => d.protocol.oodMaxAttempts
  | _ => 1

def genSpare (d : Description) (i : Test) : ℕ :=
  if i = .queries then 2 ^ (32 - treeLevels d) else 1

instance (d : Description) (i : Test) : NeZero (genSpare d i) := by
  unfold genSpare; split <;> infer_instance

abbrev GenExtra (d : Description) (i : Test) :=
  Fin (8 * d.protocol.queryBlocks) → Fin (genSpare d i)

abbrev GenSlot (d : Description) (hreg : Registered d) (e : Fin orderF ≃ F) :=
  Σ i, Fin (genSchedule d hreg e i).count × Fin (genWidth d i)

abbrev GenPad (d : Description) (hreg : Registered d) (e : Fin orderF ≃ F) :=
  ∀ i, Fin (genSchedule d hreg e i).count → GenExtra d i

def genExpand (d : Description) (hreg : Registered d) (e : Fin orderF ≃ F) (i : Test) :
    ((genSchedule d hreg e i).X × GenExtra d i) ≃ (Fin (genWidth d i) → Digest) := by
  cases i
  all_goals dsimp only [genSchedule, genFieldStream, genCircleStream, genQueryStream,
    GenExtra, genSpare, genWidth, ite_true, ite_false]
  all_goals first
    | exact genScanWords d hreg
    | exact (Equiv.prodUnique _ (Fin (8 * d.protocol.queryBlocks) → Fin 1))
    | exact (Equiv.prodUnique _ (Fin (8 * d.protocol.queryBlocks) → Fin 1)).trans
        (Equiv.funUnique (Fin 1) Digest).symm

def genBundle (d : Description) (hreg : Registered d) (e : Fin orderF ≃ F) :
    (GenRaw (genSchedule d hreg e) × GenPad d hreg e) ≃ (GenSlot d hreg e → Digest) :=
  (pairEquiv _ _ _).trans <| (Equiv.piCongrRight fun i =>
    (pairEquiv _ _ _).trans <| (Equiv.piCongrRight fun _ => genExpand d hreg e i).trans
      (Equiv.curry _ _ _).symm).trans (Equiv.piCurry (fun _ _ => Digest)).symm

abbrev GenReservoir (d : Description) (hreg : Registered d) (e : Fin orderF ≃ F) (Q : ℕ) :=
  Fin Q × GenSlot d hreg e

def genSupply (d : Description) (hreg : Registered d) (e : Fin orderF ≃ F) (Q : ℕ) :
    ((Fin Q → Answer (GenRaw (genSchedule d hreg e))) × (Fin Q → GenPad d hreg e)) ≃
      Supply Q (GenReservoir d hreg e Q) :=
  ((Equiv.prodCongr (pairEquiv _ _ _).symm (Equiv.refl _)).trans
    (Equiv.prodAssoc _ _ _)).trans <| Equiv.prodCongr (Equiv.refl _)
      ((pairEquiv _ _ _).trans <| (Equiv.piCongrRight fun _ => genBundle d hreg e).trans
        (Equiv.curry _ _ _).symm)

def genTranscript (d : Description) (hreg : Registered d) (e : Fin orderF ≃ F) (Q : ℕ)
    (user : User) (route : Route Q (GenReservoir d hreg e Q))
    (v : (Fin Q → Answer (GenRaw (genSchedule d hreg e))) × (Fin Q → GenPad d hreg e)) :=
  byteRun user Q [] (answers route (genSupply d hreg e Q v))

theorem genBytes (d : Description) (hreg : Registered d) (e : Fin orderF ≃ F) (Q : ℕ)
    (user : User) (route : Route Q (GenReservoir d hreg e Q)) (E : Trace → Prop) :
    prob (event fun w => E (byteRun user Q [] w)) =
      prob (event fun v => E (genTranscript d hreg e Q user route v)) :=
  changeTape user route (genSupply d hreg e Q) E

/-! ## 4. Causal log (`P5/Causal.lean`) and predecessor routing (`P5/Reserve.lean`) -/

def Causal {P X : Type} {Q : ℕ} (f : Tape X Q → Fin Q → Key P) :=
  ∀ i x y, (∀ j, j < i → x j = y j) → f x i = f y i

def logAt {P X : Type} {Q : ℕ} (f : Tape X Q → Fin Q → Key P) (w : Tape X Q) : ℕ → Log P X
  | 0 => []
  | n + 1 => if h : n < Q then next (logAt f w n) (f w ⟨n, h⟩) (w ⟨n, h⟩) else logAt f w n

theorem logAt_prior {P X : Type} {Q : ℕ} (f : Tape X Q → Fin Q → Key P)
    (ok : Causal f) (w v : Tape X Q) (t : ℕ)
    (same : ∀ j : Fin Q, j.val < t → w j = v j) : logAt f w t = logAt f v t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [logAt, logAt, ih (fun j hj => same j (by omega))]
    split
    · rename_i ht
      rw [ok ⟨t, ht⟩ w v (fun j hj => same j (Nat.lt_succ_of_lt hj)),
        same ⟨t, ht⟩ (Nat.lt_succ_self _)]
    · rfl

theorem logAt_size {P X : Type} {Q : ℕ} (f : Tape X Q → Fin Q → Key P) (w : Tape X Q) (t : ℕ) :
    (logAt f w t).length ≤ t := by
  induction t with
  | zero => exact le_rfl
  | succ t ih =>
    rw [logAt]
    split
    · unfold next; split
      · omega
      · exact Nat.succ_le_succ ih
    · omega

/-- Earliest non-squeeze producer of digest `dig` in a byte trace. -/
def genProducer (l : Trace) (dig : Digest) : Option (ℕ × Bytes) :=
  match l with
  | [] => none
  | (x, y) :: xs => genProducer xs dig <|>
      if y = dig ∧ ¬(33 ≤ x.length ∧ x.length ≤ 35 ∧ x[32]? = some 1)
      then some (xs.length, x) else none

def genBack (d : Description) (fmt : SeedFormat) (l : Trace) (start : ℕ) :
    ℕ → ℕ → Bytes → Option ℕ
  | 0, i, x => do
    if ¬semFramed d x start then none
    else if start = 0 then
      let (j, y) ← genProducer l (digest x 0)
      match parse d fmt y with
      | .ask .copy 0 _ _ _ => some j
      | _ => none
    else some i
  | n + 1, _, x => do
    if ¬semFramed d x (start + n + 1) then none
    else
      let (_, a) ← genProducer l (digest x 0)
      if a.drop 32 ≠ [2] then none
      else
        let (j, y) ← genProducer l (digest a 0)
        genBack d fmt l start n j y

/-- Follow advances backward to the producer frame, distinguishing semantic rows
(`false`) from opening rows (`true`). -/
def genLocate (d : Description) (fmt : SeedFormat) (l : Trace) (dig : Digest) (n : ℕ) :
    ℕ → Option (ℕ × Bool × ℕ × ℕ)
  | 0 => none
  | fuel + 1 => do
    let (i, x) ← genProducer l dig
    if x.drop 32 = [2] then genLocate d fmt l (digest x 0) (n + 1) fuel
    else
      let r := row x
      if semFramed d x r then
        if n ≠ 0 then none
        else if r ≤ 3 then return (← genBack d fmt l 0 r i x, false, r, 0)
        else if 6 ≤ r ∧ r ≤ d.shape.n + 4 then
          return (← genBack d fmt l 5 (r - 5) i x, false, r, 0)
        else some (i, false, r, 0)
      else if openFramed d x r then
        if n ≠ 0 ∧ r ≠ 34 then none
        else some (i, true, r, n)
      else none

def genSlotAt (d : Description) (hreg : Registered d) (e : Fin orderF ≃ F)
    (isOpening : Bool) (r : ℕ) (suffix : Bytes) (scan : ℕ) : Option (GenSlot d hreg e) := do
  let (i, j) ← position d isOpening r suffix scan
  let t := if isOpening then (openStage r).1 else (semStage d r).1
  if h : i < (genSchedule d hreg e t).count ∧ j < genWidth d t then
    some ⟨t, ⟨i, h.1⟩, ⟨j, h.2⟩⟩
  else none

def genHistory {Q : ℕ} (u : User) (i : Fin Q) (w : Words i.val) : Trace :=
  byteRun (fun n => u (Q - i.val + n)) i.val [] w

def genRequest {Q : ℕ} (u : User) (i : Fin Q) (w : Words i.val) : Bytes :=
  u (Q - i.val - 1) (genHistory u i w)

def genProposed (d : Description) (hreg : Registered d) (fmt : SeedFormat)
    (e : Fin orderF ≃ F) {Q : ℕ} (u : User) : Route Q (GenReservoir d hreg e Q) := fun i w => do
  let x := genRequest u i w
  let (j, isOpening, r, n) ← genLocate d fmt (genHistory u i w) (digest x 0) 0 (d.protocol.queryBlocks + 1)
  let k ← genSlotAt d hreg e isOpening r (x.drop 32) n
  if hj : j < i.val then some (⟨j, hj.trans i.isLt⟩, k) else none

def genShort {Q : ℕ} (i j : Fin Q) (h : j < i) (w : Words i.val) : Words j.val :=
  fun k => w ⟨k.val, lt_trans k.isLt h⟩

def genOnce {Q : ℕ} {J : Type} (g : Route Q J) : Route Q J := fun i w =>
  if ∃ j, ∃ h : j < i, g j (genShort i j h w) = g i w then none else g i w

theorem genOrigin {Q : ℕ} {J : Type} (g : Route Q J) (i : Fin Q) (w : Words i.val) {k : J}
    (he : genOnce g i w = some k) : g i w = some k := by
  unfold genOnce at he
  split at he
  · contradiction
  · exact he

theorem genUnused {Q : ℕ} {J : Type} (g : Route Q J) (w : Words Q) (i j : Fin Q) (lt : j < i)
    (k : J) (hi : genOnce g i (past i w) = some k) : genOnce g j (past j w) ≠ some k := by
  intro hj
  have eq := (genOrigin g j _ hj).trans (genOrigin g i _ hi).symm
  unfold genOnce at hi
  rw [ite_eq_left ⟨j, lt, eq⟩] at hi
  contradiction

theorem genPrevious {d : Description} {hreg : Registered d} {fmt : SeedFormat}
    {e : Fin orderF ≃ F} {Q : ℕ} {u : User} {i : Fin Q} {w : Words i.val}
    {j : GenReservoir d hreg e Q}
    (hj : genOnce (genProposed d hreg fmt e u) i w = some j) : j.1 < i := by
  have h := genOrigin _ i w hj
  unfold genProposed at h
  dsimp only [bind, Option.bind] at h
  split at h <;> try contradiction
  dsimp only at h
  split at h <;> try contradiction
  dsimp only at h
  split at h <;> try contradiction
  cases h
  assumption

abbrev GenGroup (d : Description) (hreg : Registered d) (e : Fin orderF ≃ F) (Q : ℕ) :=
  Tape (GenRaw (genSchedule d hreg e)) Q
abbrev GenNoise (d : Description) (hreg : Registered d) (e : Fin orderF ≃ F) (Q : ℕ) :=
  Fin Q → GenPad d hreg e

def genExposed (d : Description) (hreg : Registered d) (fmt : SeedFormat)
    (e : Fin orderF ≃ F) {Q : ℕ} (u : User)
    (pad : GenNoise d hreg e Q) (w : GenGroup d hreg e Q) :=
  answers (genOnce (genProposed d hreg fmt e u)) (genSupply d hreg e Q (w, pad))

theorem genOracleOffer (d : Description) (hreg : Registered d) (fmt : SeedFormat)
    (e : Fin orderF ≃ F) {Q : ℕ} (u : User)
    (pad : GenNoise d hreg e Q) (w : GenGroup d hreg e Q) (i : Fin Q) :
    genExposed d hreg fmt e u pad w i =
      (genOnce (genProposed d hreg fmt e u) i (past i (genExposed d hreg fmt e u pad w))).elim
        (w i).1 (fun j => genBundle d hreg e ((w j.1).2, pad j.1) j.2) :=
  reveal _ _ i (genUnused _ _ i)

def genReads (d : Description) (hreg : Registered d) (fmt : SeedFormat)
    (e : Fin orderF ≃ F) {Q : ℕ} (u : User)
    (pad : GenNoise d hreg e Q) (w : GenGroup d hreg e Q) (i : Fin Q) :=
  parse d fmt (genRequest u i (past i (genExposed d hreg fmt e u pad w)))

theorem genCausal (d : Description) (hreg : Registered d) (fmt : SeedFormat)
    (e : Fin orderF ≃ F) {Q : ℕ} (u : User) (pad : GenNoise d hreg e Q) :
    Causal (genReads d hreg fmt e u pad) := by
  intro i x y he
  have early (j : Fin Q) (lt : j < i) :
      genExposed d hreg fmt e u pad x j = genExposed d hreg fmt e u pad y j := by
    induction j using WellFoundedLT.induction with
    | ind j ih =>
      have hp : past j (genExposed d hreg fmt e u pad x) =
          past j (genExposed d hreg fmt e u pad y) :=
        funext fun l => ih ⟨l.val, l.isLt.trans j.isLt⟩ l.isLt (Nat.lt_trans l.isLt lt)
      rw [genOracleOffer, genOracleOffer d hreg fmt e u pad y, hp, he j lt]
      cases h : genOnce (genProposed d hreg fmt e u) j (past j (genExposed d hreg fmt e u pad y)) with
      | none => rfl
      | some k =>
        simp only [Option.elim_some, he k.1 ((genPrevious h).trans lt)]
  have eq : past i (genExposed d hreg fmt e u pad x) = past i (genExposed d hreg fmt e u pad y) :=
    funext fun l => early ⟨l.val, l.isLt.trans i.isLt⟩ l.isLt
  rw [genReads, genReads, eq]

structure GenLift (d : Description) (hreg : Registered d) (fmt : SeedFormat)
    (e : Fin orderF ≃ F) (u : User) (L : ℕ)
    (trace : Trace) (l : Log Bytes (GenRaw (genSchedule d hreg e))) where
  offers : Words L
  calls : GenGroup d hreg e L
  noise : GenNoise d hreg e L
  byteLog : byteRun u L [] offers = trace
  groupedLog : logAt (fun _ i => parse d fmt (genRequest u i (past i offers))) calls L = l
  link : ∀ i, offers i = (genOnce (genProposed d hreg fmt e u) i (past i offers)).elim
    (calls i).1 (fun j => genBundle d hreg e ((calls j.1).2, noise j.1) j.2)

def genLiftLog (d : Description) (hreg : Registered d) (fmt : SeedFormat)
    (e : Fin orderF ≃ F) {L : ℕ} (u : User)
    (pad : GenNoise d hreg e L) (w : GenGroup d hreg e L) :=
  logAt (genReads d hreg fmt e u pad) w L

theorem genRealisation (d : Description) (hreg : Registered d) (fmt : SeedFormat)
    (e : Fin orderF ≃ F) {L : ℕ} (u : User)
    (pad : GenNoise d hreg e L) (w : GenGroup d hreg e L) :
    Nonempty (GenLift d hreg fmt e u L
      (genTranscript d hreg e L u (genOnce (genProposed d hreg fmt e u)) (w, pad))
      (genLiftLog d hreg fmt e u pad w)) := by
  refine ⟨⟨genExposed d hreg fmt e u pad w, w, pad, rfl, ?_,
    genOracleOffer d hreg fmt e u pad w⟩⟩
  have ext (t : ℕ) :
      logAt (fun _ i => parse d fmt (genRequest u i (past i (genExposed d hreg fmt e u pad w)))) w t =
        logAt (genReads d hreg fmt e u pad) w t := by
    induction t with
    | zero => rfl
    | succ t ih => rw [logAt, logAt, ih]; rfl
  exact ext L

/-! ## 5. Generalised per-read, per-submission, and campaign error quantities -/

/-- Transcript hash calls in one verifier execution of `d` (seed, semantic frames,
opening init, opening frames, squeezes and advances). Payment: `245`. -/
def transcriptCalls (d : Description) : ℕ :=
  9 * d.shape.n + 2 * d.shape.nCols +
    d.protocol.oodPoints * d.protocol.oodMaxAttempts +
    2 * d.protocol.queryBlocks + 31

/-- Maximum Merkle hash calls in one verifier execution of `d`: `3q` leaves plus
at most `slotNodes.1 + slotNodes.2.1 + slotNodes.2.2 + 3(q - 1)` binary parents.
Payment (`slotNodes = (347, 347, 307)`, `q = 21`): `1124`. -/
def merkleCalls (d : Description) : ℕ :=
  d.slotNodes.1 + d.slotNodes.2.1 + d.slotNodes.2.2 + 3 * d.protocol.queries +
    3 * (d.protocol.queries - 1)

/-- Maximum total random-oracle calls in one verifier execution of `d`.
For payment: `245 + 1124 = 1369`. -/
def verifierCalls (d : Description) : ℕ :=
  transcriptCalls d + merkleCalls d

/-- Per-key field error price (`cfg.rowCost i` on `.ask i`, zero on Merkle and other keys). -/
def genPrice (cfg : Config) : Key Bytes → ℚ
  | .ask i _ _ _ _ => cfg.rowCost i
  | _ => 0

/-- Maximum per-read field error across all fifteen stages of `cfg`. -/
def genReadLimit (cfg : Config) : ℚ :=
  tests.sup' ⟨.copy, all_tests .copy⟩ cfg.rowCost

theorem genReadLimit_ge (cfg : Config) (i : Test) : cfg.rowCost i ≤ genReadLimit cfg :=
  Finset.le_sup' cfg.rowCost (all_tests i)

theorem genReadLimit_nonneg {cfg : Config} (wf : cfg.WF) : 0 ≤ genReadLimit cfg :=
  (rowCost_nonneg wf .copy).trans (genReadLimit_ge cfg .copy)

theorem genReadLimit_le_errorBound {cfg : Config} (wf : cfg.WF) :
    genReadLimit cfg ≤ ErrorBound cfg := by
  unfold genReadLimit ErrorBound
  apply Finset.sup'_le
  intro i hi
  exact Finset.single_le_sum (fun j _ => rowCost_nonneg wf j) hi

theorem genReadLimit_le_pow128 {d : Description} (hreg : Registered d) :
    genReadLimit (cfgOf d) ≤ 1 / 2 ^ 128 := by
  obtain ⟨wf, hbound⟩ := Config.ok128_sound hreg.2.2
  exact (genReadLimit_le_errorBound wf).trans hbound

/-- Staged single-submission field error allowance of `d`, generalising `submissionNK`:
each stage once (`ErrorBound`), `(n - 1)` extra equality and masked rounds, `(f - 1)`
extra final rounds, and `verifierCalls d` copy-key allowances. -/
def genSubmission (d : Description) : ℚ :=
  let c := cfgOf d
  ErrorBound c +
    ((c.n - 1 : ℕ) : ℚ) * (c.rowCost .equality + c.rowCost .masked) +
    ((c.f - 1 : ℕ) : ℚ) * c.rowCost .finalRounds +
    (verifierCalls d : ℚ) * c.rowCost .copy

theorem genSubmission_nonneg {d : Description} (hreg : Registered d) : 0 ≤ genSubmission d := by
  have wf := (Config.ok128_sound hreg.2.2).1
  unfold genSubmission
  have h1 := errorBound_nonneg wf
  have h2 := rowCost_nonneg wf .equality
  have h3 := rowCost_nonneg wf .masked
  have h4 := rowCost_nonneg wf .finalRounds
  have h5 := rowCost_nonneg wf .copy
  positivity

def genAllowance (d : Description) (Q k : ℕ) : ℚ :=
  (Q : ℚ) * genReadLimit (cfgOf d) + (k : ℚ) * genSubmission d

/-- Combined non-interactive soundness error bound for `Q` prior queries, `k` submissions,
and total log length `L`. -/
def genError (d : Description) (Q k L : ℕ) : ℚ :=
  genFactor d * genAllowance d Q k + J L

/-- Deterministic byte-schedule condition matching `V2Model.NK.Stages.ScheduleFitsNK`:
total log length at most `Q + verifierCalls d * k` and total parsed stage prices at most
`genAllowance d Q k`. -/
def ScheduleFits (d : Description) (fmt : SeedFormat) (u : User) (L Q k : ℕ) : Prop :=
  L ≤ Q + verifierCalls d * k ∧
  ∀ y : Words L,
    ∑ i : Fin L, genPrice (cfgOf d) (parse d fmt (genRequest u i (past i y))) ≤ genAllowance d Q k

theorem all_reads {d : Description} (hreg : Registered d) (fmt : SeedFormat)
    (u : User) (L k : ℕ) : ScheduleFits d fmt u L L k := by
  have wf := (Config.ok128_sound hreg.2.2).1
  refine ⟨Nat.le_add_right _ _, fun y => ?_⟩
  have cap (b : Key Bytes) : genPrice (cfgOf d) b ≤ genReadLimit (cfgOf d) := by
    cases b with
    | ask i _ _ _ _ => exact genReadLimit_ge (cfgOf d) i
    | _ => exact genReadLimit_nonneg wf
  refine (Finset.sum_le_sum (fun i _ => cap _)).trans ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  exact le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) (genSubmission_nonneg hreg))

#print axioms line_index
#print axioms genGrouped_density
#print axioms genEncodable
#print axioms genLimits
#print axioms genBytes
#print axioms genCausal
#print axioms genRealisation
#print axioms genReadLimit_le_pow128
#print axioms all_reads

end StarkGen.FiatShamir
