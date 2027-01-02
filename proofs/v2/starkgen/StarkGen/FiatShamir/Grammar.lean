import StarkGen.Bytecode.Registered
import P4.Oracle

/-!
# Generalised byte grammar and parser separation for registered descriptions

Instantiates the V2 payment parser (`P5/Grammar.lean`) for every description `d`
satisfying `Registered d ∧ Scope d` (including rule `s12`) and both registered
transcript formats: AIR-bound (`AirBinding::Hash(airId)`) and unbound
(`AirBinding::None`).

Because semantic framed rows have odd lengths (`39 + even`) and opening framed
rows have even lengths (`38 + even`), semantic rows `30..47` (present when
`n ≥ 12`) never collide with opening rows `30..35`. Canonical Merkle leaves have
byte 33 `< 128` (high byte of M31 word 7), whereas framed rows have byte 33
`= 160 + r ≥ 160`. Rule `s12` separates both transcript initialisations from
short requests (`33..37`), framed rows, Merkle parents, Merkle leaves, and each
other. Short stream requests (`[1]`, `[2]`, `[1, j]`, `[1, i, j]`, `[2, c₀..]`)
share the common key `.ask .copy 6` and are routed by predecessor rows in
`Reserve.lean`.
-/

open V2.Sound V2.Sound.RO
open StarkGen.Bytecode
open scoped Classical

noncomputable section
namespace StarkGen.FiatShamir

abbrev Bytes := List UInt8

/-- Registered transcript seed format: AIR-bound (`[1] ++ airId`) or unbound (`[0]`). -/
inductive SeedFormat where
  | bound (airId : Digest)
  | unbound

def le32 (n : ℕ) : Bytes :=
  [n.toUInt8, (n / 256).toUInt8, (n / 65536).toUInt8, (n / 16777216).toUInt8]

def digest (x : Bytes) (i : ℕ) : Digest :=
  finFunctionFinEquiv (m := 256) (n := 32) (fun j =>
    ⟨(x[i + j.val]?.getD 0).toNat, UInt8.toNat_lt _⟩)

def octets (d : Digest) : Bytes :=
  List.ofFn fun i : Fin 32 => ((finFunctionFinEquiv (m := 256) (n := 32)).symm d i).val.toUInt8

def branch (l r : Digest) : Bytes := [0x52, 2] ++ octets l ++ octets r

theorem octets_length (d : Digest) : (octets d).length = 32 := by
  simp [octets]

theorem branch_length (l r : Digest) : (branch l r).length = 66 := by
  simp [branch, octets_length]

theorem branch_take2 (l r : Digest) : (branch l r).take 2 = [0x52, 2] := by
  simp [branch]

private theorem octets_get (d : Digest) (j : Fin 32) :
    (octets d)[j.val]? = some ((finFunctionFinEquiv (m := 256) (n := 32)).symm d j).val.toUInt8 := by
  rw [octets, List.getElem?_ofFn, dite_eq_left j.isLt]

private theorem digest_branch_left (l r : Digest) : digest (branch l r) 2 = l := by
  unfold digest
  apply (finFunctionFinEquiv (m := 256) (n := 32)).symm.injective
  rw [Equiv.symm_apply_apply]
  funext j
  have hget : (branch l r)[2 + j.val]? = (octets l)[j.val]? := by
    unfold branch
    rw [List.append_assoc, List.getElem?_append_right (by simp), List.length_cons, List.length_singleton]
    simp only [show 2 + j.val - 2 = j.val by omega]
    rw [List.getElem?_append_left (by rw [octets_length]; exact j.isLt)]
  apply Fin.ext
  change ((branch l r)[2 + j.val]?.getD 0).toNat = _
  rw [hget, octets_get]
  simp only [Option.getD_some, Nat.toUInt8]
  exact Nat.mod_eq_of_lt ((finFunctionFinEquiv (m := 256) (n := 32)).symm l j).isLt

private theorem digest_branch_right (l r : Digest) : digest (branch l r) 34 = r := by
  unfold digest
  apply (finFunctionFinEquiv (m := 256) (n := 32)).symm.injective
  rw [Equiv.symm_apply_apply]
  funext j
  have hlen : ([0x52, 2] ++ octets l).length = 34 := by
    simp [octets_length]
  have hget : (branch l r)[34 + j.val]? = (octets r)[j.val]? := by
    unfold branch
    rw [List.getElem?_append_right (by omega), hlen, show 34 + j.val - 34 = j.val by omega]
  apply Fin.ext
  change ((branch l r)[34 + j.val]?.getD 0).toNat = _
  rw [hget, octets_get]
  simp only [Option.getD_some, Nat.toUInt8]
  exact Nat.mod_eq_of_lt ((finFunctionFinEquiv (m := 256) (n := 32)).symm r j).isLt

theorem branch_self (l r : Digest) :
    branch l r = branch (digest (branch l r) 2) (digest (branch l r) 34) := by
  rw [digest_branch_left, digest_branch_right]

def seedPrefix (d : Description) : SeedFormat → Bytes
  | .bound airId => d.domains.seed.map Nat.toUInt8 ++ [1] ++ octets airId ++ le32 (publicBytes d)
  | .unbound => d.domains.seed.map Nat.toUInt8 ++ [0] ++ le32 (publicBytes d)

def seedLenOf (d : Description) : SeedFormat → ℕ
  | .bound _ => boundSeedSize d
  | .unbound => unboundSeedSize d

def seedTag (d : Description) : SeedFormat → List ℕ
  | .bound _ => d.domains.seed ++ [1]
  | .unbound => d.domains.seed ++ [0]

def openingPrefix (d : Description) : Bytes :=
  d.domains.opening.map Nat.toUInt8 ++ [d.domains.variant.toUInt8]

/-- Canonical Merkle leaves of the three trees (C1, C2, folded). Every verifier-accepted
leaf has canonical M31 fibre words at offsets `2 + 4k`, so byte 33 (MSB of word 7) is `< 128`. -/
def leaf (d : Description) (x : Bytes) : Prop :=
  (x.length = 34 + 16 * d.shape.nBase + 80 * d.shape.nC1 ∧
    x.take 2 = [0x10, 0x71] ∧ (x[33]?.getD 255).toNat < 128) ∨
  (x.length = 34 + 80 * d.shape.nC2 ∧
    x.take 2 = [0x10, 0xf1] ∧ (x[33]?.getD 255).toNat < 128) ∨
  (x.length = 194 ∧
    x.take 2 = [0x10, 0x72] ∧ (x[33]?.getD 255).toNat < 128)

/-- Semantic row `(tag, payloadBytes)` under S1 (`zk = 1`) and S3 (`pre_c2 = 4`, `n_ch = n + 7`). -/
def semShape (d : Description) (r : ℕ) : Option (UInt8 × ℕ) :=
  let n := d.shape.n
  if r ≤ 3 ∨ (5 ≤ r ∧ r ≤ n + 5) then some (0, 0)
  else if r = 4 then some (1, 32)
  else if r = n + 6 then some (2, 20)
  else if n + 7 ≤ r ∧ r ≤ 2 * n + 6 then some (2, 20 * d.protocol.sumcheckDegree)
  else if r = 2 * n + 7 then some (3, 20 * (d.shape.nOpen + 1) * d.shape.nCols)
  else none

/-- Opening row `payloadBytes` under S1 (`zk = 1`). -/
def openShape (d : Description) (r : ℕ) : Option ℕ :=
  if 50 ≤ r ∧ r < 50 + (d.shape.n - 4) then some 80
  else match r with
    | 30 => some (20 * d.protocol.oodPoints * d.shape.nCols)
    | 31 => some 40
    | 32 => some 240
    | 33 => some 272
    | 34 => some (40 * 2 ^ (d.shape.n - 4))
    | 35 => some 0
    | 49 => some 80
    | _ => none

def semFramed (d : Description) (x : Bytes) (r : ℕ) : Prop :=
  ∃ tag m, semShape d r = some (tag, m) ∧
    x.length = 39 + m ∧
    (x.drop 32).take 7 = [0, (160 + r).toUInt8, tag] ++ le32 m

def openFramed (d : Description) (x : Bytes) (r : ℕ) : Prop :=
  ∃ m, openShape d r = some m ∧
    x.length = 38 + m ∧
    (x.drop 32).take 6 = [0, (160 + r).toUInt8] ++ le32 m

def semStage (d : Description) (r : ℕ) : Test × ℕ :=
  let n := d.shape.n
  if r ≤ 3 then (.copy, 1 + r)
  else if r = 4 then (.theta, 0)
  else if 5 ≤ r ∧ r ≤ n + 4 then (.equality, r - 5)
  else if r = n + 5 then (.mu, 0)
  else if r = n + 6 then (.eta, 0)
  else if n + 7 ≤ r ∧ r ≤ 2 * n + 6 then (.masked, r - (n + 7))
  else (.ood, 0)

def openStage (r : ℕ) : Test × ℕ :=
  if 50 ≤ r then (.finalRounds, r - 50)
  else match r with
    | 30 => (.affineBatch, 0)
    | 31 => (.kappa, 0)
    | 32 => (.fold₀, 0)
    | 33 => (.fold₁, 0)
    | 34 => (.queries, 0)
    | 35 => (.residual, 0)
    | _ => (.finalBatch, 0)

def row (x : Bytes) : ℕ := (x[33]?.getD 0).toNat - 160

def isSeed (d : Description) (fmt : SeedFormat) (x : Bytes) : Prop :=
  x.length = seedLenOf d fmt ∧ x.take (seedPrefix d fmt).length = seedPrefix d fmt

def isOpening (d : Description) (x : Bytes) : Prop :=
  x.length = openingSize d ∧ x.take (openingPrefix d).length = openingPrefix d

def isShort (x : Bytes) : Prop :=
  33 ≤ x.length ∧ x.length ≤ 37 ∧ (x[32]? = some 1 ∨ x[32]? = some 2)

/-- Generalised byte-to-key parser matching the V2 payment parser structure:
Merkle parents and leaves, transcript seed, opening initialisation, framed
semantic and opening rows (disjoint by length parity), and common short stream
keys routed by predecessor rows. -/
def parse (d : Description) (fmt : SeedFormat) (x : Bytes) : Key Bytes :=
  if x = branch (digest x 2) (digest x 34) then .parent (digest x 2) (digest x 34)
  else if leaf d x then .leaf x
  else if isSeed d fmt x then
    .ask .copy 0 x 0 (digest x (seedLenOf d fmt - 32))
  else if isOpening d x then
    .ask .copy 5 x (digest x (d.domains.opening.length + 1)) 0
  else if semFramed d x (row x) then
    let i := semStage d (row x)
    .ask i.1 i.2 x (digest x 0) (if row x = 4 then digest x 39 else 0)
  else if openFramed d x (row x) then
    let i := openStage (row x)
    .ask i.1 i.2 x (digest x 0) (if row x = 33 then digest x 38 else 0)
  else if isShort x then
    .ask .copy 6 x (digest x 0) 0
  else .other x

def serial : Key Bytes → Bytes
  | .parent l r => branch l r
  | .ask _ _ x _ _ | .leaf x | .other x => x

theorem roundtrip (d : Description) (fmt : SeedFormat) (x : Bytes) :
    serial (parse d fmt x) = x := by
  unfold parse
  split
  · exact Eq.symm (by assumption)
  · split_ifs <;> rfl

theorem distinct (d : Description) (fmt : SeedFormat) : Function.Injective (parse d fmt) :=
  Function.LeftInverse.injective (roundtrip d fmt)

/-! ## Helper lemmas extracting shape/domain facts from `Registered d ∧ Scope d` -/

private theorem shape_facts {d : Description} (hreg : Registered d) :
    8 ≤ d.shape.n ∧ d.shape.n ≤ 20 ∧ 1 ≤ d.shape.nBase ∧ 1 ≤ d.shape.nC2 ∧
    1 ≤ d.shape.nOpen ∧ 1 ≤ d.protocol.oodPoints ∧ 1 ≤ d.seedLen := by
  have hv := hreg.1
  simp only [validOk, formatOk, shapeOk, protocolOk, Bool.and_eq_true, decide_eq_true_eq,
    beq_iff_eq] at hv
  omega

private theorem scope_c1 {d : Description} (hreg : Registered d) : d.shape.nC1 = 1 := by
  have hs := hreg.2.1
  simp only [scopeOk, Bool.and_eq_true, beq_iff_eq] at hs
  tauto

private theorem s12_facts {d : Description} (scope : Scope d) :
    d.domains.seed.all (· < 256) = true ∧
    d.domains.opening.all (· < 256) = true ∧
    (boundSeedSize d ≠ openingSize d ∨ (d.domains.seed ++ [1]).take 2 ≠ d.domains.opening.take 2) ∧
    (unboundSeedSize d ≠ openingSize d ∨ (d.domains.seed ++ [0]).take 2 ≠ d.domains.opening.take 2) ∧
    separateInit d (boundSeedSize d) (d.domains.seed ++ [1]) = true ∧
    separateInit d (unboundSeedSize d) (d.domains.seed ++ [0]) = true ∧
    separateInit d (openingSize d) d.domains.opening = true := by
  have h := scope.2.2.2.2
  simp only [s12, Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne] at h
  exact ⟨h.1.1.1.1.1.1.2, h.1.1.1.1.1.2, h.1.1.1.1.2, h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩

private theorem separateInit_elim {d : Description} {n : ℕ} {tag : List ℕ}
    (h : separateInit d n tag = true) :
    37 < n ∧ n ∉ frameLengths d ∧
    ∀ r ∈ reserved d, n ≠ r.1 ∨ tag.take 2 ≠ r.2 := by
  simp only [separateInit, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
    List.all_eq_true, Bool.or_eq_true, bne_iff_ne] at h
  refine ⟨h.1.1, fun hmem => ?_, h.2⟩
  have hc : (frameLengths d).contains n = true := List.contains_iff_mem.mpr hmem
  rw [h.1.2] at hc
  contradiction

private theorem map_toUInt8_take2_eq {u v : List ℕ}
    (hu : ∀ y ∈ u, y < 256) (hv : ∀ y ∈ v, y < 256)
    (heq : u.map Nat.toUInt8 = v.map Nat.toUInt8) : u = v := by
  induction u generalizing v with
  | nil =>
    cases v with
    | nil => rfl
    | cons _ _ => simp at heq
  | cons a us ih =>
    cases v with
    | nil => simp at heq
    | cons b vs =>
      simp only [List.map_cons, List.cons.injEq] at heq
      have hab : a = b := by
        have h1 : a % 256 = b % 256 := congrArg UInt8.toNat heq.1
        rw [Nat.mod_eq_of_lt (hu a List.mem_cons_self),
          Nat.mod_eq_of_lt (hv b List.mem_cons_self)] at h1
        exact h1
      rw [hab, ih (fun y hy => hu y (List.mem_cons_of_mem _ hy))
        (fun y hy => hv y (List.mem_cons_of_mem _ hy)) heq.2]

private theorem take2_of_prefix {x p : Bytes} (hp : 2 ≤ p.length)
    (h : x.take p.length = p) : x.take 2 = p.take 2 := by
  have := congrArg (List.take 2) h
  rw [List.take_take, min_eq_left hp] at this
  exact this

private theorem seed_take2 {d : Description} (hreg : Registered d) (fmt : SeedFormat)
    {x : Bytes} (hs : isSeed d fmt x) :
    x.take 2 = ((seedTag d fmt).take 2).map Nat.toUInt8 := by
  have hlen : 1 ≤ d.domains.seed.length := (shape_facts hreg).2.2.2.2.2.2
  cases fmt with
  | bound airId =>
    have hp : 2 ≤ (seedPrefix d (.bound airId)).length := by
      simp [seedPrefix, octets_length, le32]
    rw [take2_of_prefix hp hs.2]
    simp only [seedPrefix, seedTag]
    rw [List.append_assoc (d.domains.seed.map Nat.toUInt8 ++ [1]),
      List.take_append_of_le_length (by simp; omega)]
    rw [show [(1 : UInt8)] = [1].map Nat.toUInt8 from rfl, ← List.map_append, List.map_take]
  | unbound =>
    have hp : 2 ≤ (seedPrefix d .unbound).length := by
      simp [seedPrefix, le32]
    rw [take2_of_prefix hp hs.2]
    simp only [seedPrefix, seedTag]
    rw [List.take_append_of_le_length (by simp; omega)]
    rw [show [(0 : UInt8)] = [0].map Nat.toUInt8 from rfl, ← List.map_append, List.map_take]

private theorem opening_take2 {d : Description} (scope : Scope d)
    {x : Bytes} (ho : isOpening d x) :
    x.take 2 = (d.domains.opening.take 2).map Nat.toUInt8 := by
  have hsep := separateInit_elim (s12_facts scope).2.2.2.2.2.2
  have hlen : 5 ≤ d.domains.opening.length := by unfold openingSize at hsep; omega
  have hp : 2 ≤ (openingPrefix d).length := by simp [openingPrefix]; omega
  rw [take2_of_prefix hp ho.2]
  unfold openingPrefix
  rw [List.take_append_of_le_length (by simp; omega), List.map_take]

private theorem seed_tag_lt256 {d : Description} (scope : Scope d) (fmt : SeedFormat) :
    ∀ y ∈ (seedTag d fmt).take 2, y < 256 := by
  intro y hy
  have hmem := List.mem_of_mem_take hy
  have hall := List.all_eq_true.mp (s12_facts scope).1
  cases fmt <;> simp only [seedTag, List.mem_append, List.mem_singleton] at hmem
  · rcases hmem with h | rfl
    · exact decide_eq_true_eq.mp (hall y h)
    · omega
  · rcases hmem with h | rfl
    · exact decide_eq_true_eq.mp (hall y h)
    · omega

private theorem opening_tag_lt256 {d : Description} (scope : Scope d) :
    ∀ y ∈ d.domains.opening.take 2, y < 256 := by
  intro y hy
  exact decide_eq_true_eq.mp (List.all_eq_true.mp (s12_facts scope).2.1 y (List.mem_of_mem_take hy))

private theorem semFramed_props {d : Description} (hreg : Registered d) {x : Bytes} {r : ℕ}
    (hf : semFramed d x r) :
    x.length ∈ frameLengths d ∧ x.length % 2 = 1 ∧ 39 ≤ x.length ∧
    row x = r ∧ 160 ≤ (x[33]?.getD 255).toNat := by
  obtain ⟨tag, m, hsh, hlen, hhdr⟩ := hf
  have hn := (shape_facts hreg).2.1
  have h33 : x[33]? = some (160 + r).toUInt8 := by
    have h1 := congrArg (fun l => l[1]?) hhdr
    simp only [List.getElem?_take_of_lt (by omega : 1 < 7), List.getElem?_drop] at h1
    simpa using h1
  have hcases : r ≤ 2 * d.shape.n + 7 ∧ x.length ∈ frameLengths d ∧ x.length % 2 = 1 := by
    unfold semShape at hsh
    dsimp only at hsh
    split at hsh
    · cases hsh; rw [hlen]; exact ⟨by omega, by simp [frameLengths], by omega⟩
    · split at hsh
      · cases hsh; rw [hlen]; exact ⟨by omega, by simp [frameLengths], by omega⟩
      · split at hsh
        · cases hsh; rw [hlen]; exact ⟨by omega, by simp [frameLengths], by omega⟩
        · split at hsh
          · cases hsh; rw [hlen]; exact ⟨by omega, by simp [frameLengths], by omega⟩
          · split at hsh
            · cases hsh; rw [hlen]
              exact ⟨by omega, by simp [frameLengths], by rw [mul_assoc]; omega⟩
            · contradiction
  have hr_bound := hcases.1
  have htoNat : (160 + r).toUInt8.toNat = 160 + r := by
    change (160 + r) % 256 = 160 + r
    exact Nat.mod_eq_of_lt (by omega)
  have hrow : row x = r := by
    unfold row; rw [h33]; simp only [Option.getD_some, htoNat]; omega
  have hge : 160 ≤ (x[33]?.getD 255).toNat := by
    rw [h33]; simp only [Option.getD_some, htoNat]; omega
  exact ⟨hcases.2.1, hcases.2.2, by omega, hrow, hge⟩

private theorem openFramed_props {d : Description} (hreg : Registered d) {x : Bytes} {r : ℕ}
    (hf : openFramed d x r) :
    x.length ∈ frameLengths d ∧ x.length % 2 = 0 ∧ 38 ≤ x.length ∧ x.length ≠ 66 ∧
    row x = r ∧ 160 ≤ (x[33]?.getD 255).toNat := by
  obtain ⟨m, hsh, hlen, hhdr⟩ := hf
  obtain ⟨hn8, hn20, hb, hc2, _, hk, _⟩ := shape_facts hreg
  have hc1 := scope_c1 hreg
  have hcols : 3 ≤ d.shape.nCols := by unfold Shape.nCols; omega
  have h33 : x[33]? = some (160 + r).toUInt8 := by
    have h1 := congrArg (fun l => l[1]?) hhdr
    simp only [List.getElem?_take_of_lt (by omega : 1 < 6), List.getElem?_drop] at h1
    simpa using h1
  have hpow : 16 ≤ 2 ^ (d.shape.n - 4) := by
    have h4 : 4 ≤ d.shape.n - 4 := by omega
    exact le_trans (by decide : 16 ≤ 2 ^ 4) (Nat.pow_le_pow_right (by omega) h4)
  have hcases : (r < 50 + (d.shape.n - 4) ∨ r ≤ 49) ∧
      x.length ∈ frameLengths d ∧ x.length % 2 = 0 ∧ x.length ≠ 66 := by
    unfold openShape at hsh
    split at hsh
    · rename_i h
      cases hsh; rw [hlen]
      exact ⟨Or.inl h.2, by simp [frameLengths], by omega, by omega⟩
    · split at hsh
      · cases hsh; rw [hlen]
        have hmul : 3 ≤ d.protocol.oodPoints * d.shape.nCols := by nlinarith
        exact ⟨Or.inr (by omega), by simp [frameLengths], by rw [mul_assoc]; omega, by rw [mul_assoc]; omega⟩
      · cases hsh; rw [hlen]
        exact ⟨Or.inr (by omega), by simp [frameLengths], by omega, by omega⟩
      · cases hsh; rw [hlen]
        exact ⟨Or.inr (by omega), by simp [frameLengths], by omega, by omega⟩
      · cases hsh; rw [hlen]
        exact ⟨Or.inr (by omega), by simp [frameLengths], by omega, by omega⟩
      · cases hsh; rw [hlen]
        exact ⟨Or.inr (by omega), by simp [frameLengths], by omega, by omega⟩
      · cases hsh; rw [hlen]
        exact ⟨Or.inr (by omega), by simp [frameLengths], by omega, by omega⟩
      · cases hsh; rw [hlen]
        exact ⟨Or.inr (by omega), by simp [frameLengths], by omega, by omega⟩
      · contradiction
  have hr_bound := hcases.1
  have htoNat : (160 + r).toUInt8.toNat = 160 + r := by
    change (160 + r) % 256 = 160 + r
    exact Nat.mod_eq_of_lt (by omega)
  have hrow : row x = r := by
    unfold row; rw [h33]; simp only [Option.getD_some, htoNat]; omega
  have hge : 160 ≤ (x[33]?.getD 255).toNat := by
    rw [h33]; simp only [Option.getD_some, htoNat]; omega
  exact ⟨hcases.2.1, hcases.2.2.1, by omega, hcases.2.2.2, hrow, hge⟩

private theorem leaf_not_parent {d : Description} {x : Bytes} (hl : leaf d x) :
    x ≠ branch (digest x 2) (digest x 34) := by
  intro h
  have ht := congrArg (List.take 2) h
  rw [branch_take2] at ht
  rcases hl with ⟨_, h2, _⟩ | ⟨_, h2, _⟩ | ⟨_, h2, _⟩ <;> (rw [h2] at ht; contradiction)

private theorem seed_not_parent {d : Description} (hreg : Registered d) (scope : Scope d)
    (fmt : SeedFormat) {x : Bytes} (hs : isSeed d fmt x) :
    x ≠ branch (digest x 2) (digest x 34) := by
  intro h
  have hlen : seedLenOf d fmt = 66 := hs.1.symm.trans (by rw [h, branch_length])
  have htake : ((seedTag d fmt).take 2).map Nat.toUInt8 = [82, 2].map Nat.toUInt8 := by
    rw [← seed_take2 hreg fmt hs, h, branch_take2]; rfl
  have htag := map_toUInt8_take2_eq (seed_tag_lt256 scope fmt) (by simp) htake
  have hsep : separateInit d (seedLenOf d fmt) (seedTag d fmt) = true := by
    cases fmt
    · exact (s12_facts scope).2.2.2.2.1
    · exact (s12_facts scope).2.2.2.2.2.1
  rcases (separateInit_elim hsep).2.2 (66, [82, 2]) (by simp [reserved]) with hne | hne
  · exact hne hlen
  · exact hne htag

private theorem seed_not_leaf {d : Description} (hreg : Registered d) (scope : Scope d)
    (fmt : SeedFormat) {x : Bytes} (hs : isSeed d fmt x) : ¬leaf d x := by
  intro hl
  have hsep : separateInit d (seedLenOf d fmt) (seedTag d fmt) = true := by
    cases fmt
    · exact (s12_facts scope).2.2.2.2.1
    · exact (s12_facts scope).2.2.2.2.2.1
  have hres := (separateInit_elim hsep).2.2
  have check (n : ℕ) (t : List ℕ) (ht : ∀ y ∈ t, y < 256) (hmem : (n, t) ∈ reserved d)
      (hlen : x.length = n) (h2 : x.take 2 = t.map Nat.toUInt8) : False := by
    have htag := map_toUInt8_take2_eq (seed_tag_lt256 scope fmt) ht
      ((seed_take2 hreg fmt hs).symm.trans h2)
    rcases hres (n, t) hmem with hne | hne
    · exact hne (hs.1.symm.trans hlen)
    · exact hne htag
  rcases hl with ⟨hlen, h2, _⟩ | ⟨hlen, h2, _⟩ | ⟨hlen, h2, _⟩
  · exact check _ [16, 113] (by simp) (by simp [reserved]) hlen h2
  · exact check _ [16, 241] (by simp) (by simp [reserved]) hlen h2
  · exact check _ [16, 114] (by simp) (by simp [reserved]) hlen h2

private theorem opening_not_parent {d : Description} (scope : Scope d)
    {x : Bytes} (ho : isOpening d x) :
    x ≠ branch (digest x 2) (digest x 34) := by
  intro h
  have hlen : openingSize d = 66 := ho.1.symm.trans (by rw [h, branch_length])
  have htake : (d.domains.opening.take 2).map Nat.toUInt8 = [82, 2].map Nat.toUInt8 := by
    rw [← opening_take2 scope ho, h, branch_take2]; rfl
  have htag := map_toUInt8_take2_eq (opening_tag_lt256 scope) (by simp) htake
  rcases (separateInit_elim (s12_facts scope).2.2.2.2.2.2).2.2 (66, [82, 2]) (by simp [reserved]) with hne | hne
  · exact hne hlen
  · exact hne htag

private theorem opening_not_leaf {d : Description} (scope : Scope d)
    {x : Bytes} (ho : isOpening d x) : ¬leaf d x := by
  intro hl
  have hres := (separateInit_elim (s12_facts scope).2.2.2.2.2.2).2.2
  have check (n : ℕ) (t : List ℕ) (ht : ∀ y ∈ t, y < 256) (hmem : (n, t) ∈ reserved d)
      (hlen : x.length = n) (h2 : x.take 2 = t.map Nat.toUInt8) : False := by
    have htag := map_toUInt8_take2_eq (opening_tag_lt256 scope) ht
      ((opening_take2 scope ho).symm.trans h2)
    rcases hres (n, t) hmem with hne | hne
    · exact hne (ho.1.symm.trans hlen)
    · exact hne htag
  rcases hl with ⟨hlen, h2, _⟩ | ⟨hlen, h2, _⟩ | ⟨hlen, h2, _⟩
  · exact check _ [16, 113] (by simp) (by simp [reserved]) hlen h2
  · exact check _ [16, 241] (by simp) (by simp [reserved]) hlen h2
  · exact check _ [16, 114] (by simp) (by simp [reserved]) hlen h2

private theorem opening_not_seed {d : Description} (hreg : Registered d) (scope : Scope d)
    (fmt : SeedFormat) {x : Bytes} (ho : isOpening d x) : ¬isSeed d fmt x := by
  intro hs
  have hlen : seedLenOf d fmt = openingSize d := hs.1.symm.trans ho.1
  have htag := map_toUInt8_take2_eq (seed_tag_lt256 scope fmt) (opening_tag_lt256 scope)
    ((seed_take2 hreg fmt hs).symm.trans (opening_take2 scope ho))
  cases fmt with
  | bound _ =>
    rcases (s12_facts scope).2.2.1 with hne | hne
    · exact hne hlen
    · exact hne htag
  | unbound =>
    rcases (s12_facts scope).2.2.2.1 with hne | hne
    · exact hne hlen
    · exact hne htag

/-! ## The seven classification laws for every registered scoped description -/

theorem parse_parent (d : Description) (fmt : SeedFormat) (l r : Digest) :
    parse d fmt (branch l r) = .parent l r := by
  unfold parse
  rw [ite_eq_left (branch_self l r), digest_branch_left, digest_branch_right]

theorem parse_leaf (d : Description) (fmt : SeedFormat) {x : Bytes} (hl : leaf d x) :
    parse d fmt x = .leaf x := by
  unfold parse
  rw [ite_eq_right (leaf_not_parent hl), ite_eq_left hl]

theorem parse_seed {d : Description} (hreg : Registered d) (scope : Scope d)
    (fmt : SeedFormat) {x : Bytes} (hs : isSeed d fmt x) :
    parse d fmt x = .ask .copy 0 x 0 (digest x (seedLenOf d fmt - 32)) := by
  unfold parse
  rw [ite_eq_right (seed_not_parent hreg scope fmt hs),
    ite_eq_right (seed_not_leaf hreg scope fmt hs), ite_eq_left hs]

theorem parse_opening {d : Description} (hreg : Registered d) (scope : Scope d)
    (fmt : SeedFormat) {x : Bytes} (ho : isOpening d x) :
    parse d fmt x = .ask .copy 5 x (digest x (d.domains.opening.length + 1)) 0 := by
  unfold parse
  rw [ite_eq_right (opening_not_parent scope ho), ite_eq_right (opening_not_leaf scope ho),
    ite_eq_right (opening_not_seed hreg scope fmt ho), ite_eq_left ho]

theorem parse_semFramed {d : Description} (hreg : Registered d) (scope : Scope d)
    (fmt : SeedFormat) {x : Bytes} {r : ℕ} (hf : semFramed d x r) :
    parse d fmt x =
      .ask (semStage d r).1 (semStage d r).2 x (digest x 0) (if r = 4 then digest x 39 else 0) := by
  obtain ⟨hmem, hodd, _, hrow, hge⟩ := semFramed_props hreg hf
  have hnp : x ≠ branch (digest x 2) (digest x 34) := by
    intro h; have := congrArg List.length h; rw [branch_length] at this; omega
  have hnl : ¬leaf d x := by
    rintro (⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩) <;> omega
  have hns : ¬isSeed d fmt x := by
    intro hs
    have hsep : separateInit d (seedLenOf d fmt) (seedTag d fmt) = true := by
      cases fmt
      · exact (s12_facts scope).2.2.2.2.1
      · exact (s12_facts scope).2.2.2.2.2.1
    exact (separateInit_elim hsep).2.1 (hs.1 ▸ hmem)
  have hno : ¬isOpening d x := by
    intro ho
    exact (separateInit_elim (s12_facts scope).2.2.2.2.2.2).2.1 (ho.1 ▸ hmem)
  unfold parse
  rw [ite_eq_right hnp, ite_eq_right hnl, ite_eq_right hns, ite_eq_right hno, hrow, ite_eq_left hf]

theorem parse_openFramed {d : Description} (hreg : Registered d) (scope : Scope d)
    (fmt : SeedFormat) {x : Bytes} {r : ℕ} (hf : openFramed d x r) :
    parse d fmt x =
      .ask (openStage r).1 (openStage r).2 x (digest x 0) (if r = 33 then digest x 38 else 0) := by
  obtain ⟨hmem, heven, _, hne66, hrow, hge⟩ := openFramed_props hreg hf
  have hnp : x ≠ branch (digest x 2) (digest x 34) := by
    intro h; have := congrArg List.length h; rw [branch_length] at this; omega
  have hnl : ¬leaf d x := by
    rintro (⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩) <;> omega
  have hns : ¬isSeed d fmt x := by
    intro hs
    have hsep : separateInit d (seedLenOf d fmt) (seedTag d fmt) = true := by
      cases fmt
      · exact (s12_facts scope).2.2.2.2.1
      · exact (s12_facts scope).2.2.2.2.2.1
    exact (separateInit_elim hsep).2.1 (hs.1 ▸ hmem)
  have hno : ¬isOpening d x := by
    intro ho
    exact (separateInit_elim (s12_facts scope).2.2.2.2.2.2).2.1 (ho.1 ▸ hmem)
  have hnsf : ¬semFramed d x (row x) := by
    intro hs
    have hodd := (semFramed_props hreg hs).2.1
    omega
  unfold parse
  rw [ite_eq_right hnp, ite_eq_right hnl, ite_eq_right hns, ite_eq_right hno,
    ite_eq_right hnsf, hrow, ite_eq_left hf]

theorem parse_short {d : Description} (hreg : Registered d) (scope : Scope d)
    (fmt : SeedFormat) {x : Bytes} (hs : isShort x) :
    parse d fmt x = .ask .copy 6 x (digest x 0) 0 := by
  have hlo : 33 ≤ x.length := hs.1
  have hhi : x.length ≤ 37 := hs.2.1
  have hnp : x ≠ branch (digest x 2) (digest x 34) := by
    intro h; have := congrArg List.length h; rw [branch_length] at this; omega
  have hnl : ¬leaf d x := by
    obtain ⟨_, _, hb, hc2, _, _, _⟩ := shape_facts hreg
    have hc1 := scope_c1 hreg
    rintro (⟨hl, _, _⟩ | ⟨hl, _, _⟩ | ⟨hl, _, _⟩) <;> omega
  have hns : ¬isSeed d fmt x := by
    intro h
    have hsep : separateInit d (seedLenOf d fmt) (seedTag d fmt) = true := by
      cases fmt
      · exact (s12_facts scope).2.2.2.2.1
      · exact (s12_facts scope).2.2.2.2.2.1
    have hgt := (separateInit_elim hsep).1
    have hlen := h.1
    omega
  have hno : ¬isOpening d x := by
    intro h
    have hgt := (separateInit_elim (s12_facts scope).2.2.2.2.2.2).1
    have hlen := h.1
    omega
  have hnsf : ¬semFramed d x (row x) := by
    intro hf; have := (semFramed_props hreg hf).2.2.1; omega
  have hnof : ¬openFramed d x (row x) := by
    intro hf; have := (openFramed_props hreg hf).2.2.1; omega
  unfold parse
  rw [ite_eq_right hnp, ite_eq_right hnl, ite_eq_right hns, ite_eq_right hno,
    ite_eq_right hnsf, ite_eq_right hnof, ite_eq_left hs]

/-- Predecessor-based slot address for short stream squeezes. Semantic frames
(`isOpening = false`) and opening frames (`isOpening = true`) are distinguished
by length parity, so `[1, j, k]` routes to OOD at semantic row `2n + 7` and to
affine batching at opening row `30`. -/
def position (d : Description) (isOpening : Bool) (r : ℕ) (suffix : Bytes) (scan : ℕ) :
    Option (ℕ × ℕ) :=
  let n := d.shape.n
  if !isOpening then
    match suffix with
    | [1] =>
      if r ≤ 3 then some (r, 0)
      else if 5 ≤ r ∧ r ≤ n + 4 then some (r - 5, 0)
      else if n + 7 ≤ r ∧ r ≤ 2 * n + 6 then some (r - (n + 7), 0)
      else if r = 4 ∨ r = n + 5 ∨ r = n + 6 then some (0, 0)
      else none
    | [1, j, k] => if r = 2 * n + 7 then some (j.toNat, k.toNat) else none
    | _ => none
  else
    match suffix with
    | [1] =>
      if r = 34 then some (0, scan)
      else if 50 ≤ r ∧ r < 50 + (n - 4) then some (r - 50, 0)
      else if r = 31 ∨ r = 35 ∨ r = 49 then some (0, 0)
      else none
    | [1, j] => if r = 32 ∨ r = 33 then some (j.toNat, 0) else none
    | [1, j, k] =>
      if r = 30 ∧ 1 ≤ j.toNat ∧ k.toNat < 2 then some (2 * (j.toNat - 1) + k.toNat, 0)
      else none
    | _ => none

#print axioms roundtrip
#print axioms distinct
#print axioms parse_parent
#print axioms parse_leaf
#print axioms parse_seed
#print axioms parse_opening
#print axioms parse_semFramed
#print axioms parse_openFramed
#print axioms parse_short

end StarkGen.FiatShamir
