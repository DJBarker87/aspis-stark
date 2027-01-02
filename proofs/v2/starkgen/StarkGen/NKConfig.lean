import StarkGen.Config

/-!
# The configuration of the current payment verifier (139 copy links)

`StarkGen.nk` is the configuration of the payment circuit that the Rust
verifier checks from V2-PIN-8 (split nullifier key) onward, through V2-PIN-9
and the FOLDPIN overlay (FOLDPIN changes field arithmetic only). It differs
from `StarkGen.v2` in one field: `links = 139` (the 139-entry table
`COPY_LINKS_24`) in place of the 133 links of the original `lean436` layout.
Every other field is the same number as in `v2`.

Sources of each field. Rust paths are under `crates/`, Lean paths under
`proofs/v2/`; `fmt` is `aspis-r1-cost-probe/src/f5w24_format.rs`.

| field | value | source |
|---|---:|---|
| `n` | 10 | `aspis-statement/src/pool_v1/f5w24_trace.rs:25` `TRACE_ROWS_24 = 1024`; `fmt:21-26`, ten sumcheck rounds |
| `dR` | 27 | `fmt:18` `SEM_ROUND_COEFFS = 27` (trimmed round polynomials of degree 27); `lean436/Sound/Charges.lean:27` `270 = 10·27` |
| `L` | 469 | analysis parameter, Johnson list bound of the circle code; `lean436/Sound/Charges.lean:24-38`, `Config.WF.list₀` |
| `cols` | 30 | `fmt:6` `COLS = 30` |
| `base` | 27 | `fmt:7` `BASE_COLS = 27` (`EXT_COLS = 3`, `fmt:8`) |
| `lanes` | 33 | `aspis-statement/src/pool_v1/f5w24_terminal.rs:34` `THETA_LANES_W24 = 33`; `lean436/Sound/Decision.lean:77` |
| `helpers` | 4 | `lean436/Sound/Decision.lean:78` `sums : Trace E → Fin 4 → E`; solmath-stark-air `AIR-FORMAT.md` answer A5 (the four helper sums of the payment AIR) |
| `links` | **139** | `aspis-statement/src/pool_v1/f5w24_copy.rs:15` `COPY_LINKS_24_COUNT = 139`; `nkmodel/Base.lean:33` `LinkNK = Fin 139` |
| `dLink` | 24 | `nkmodel/CostNK.lean:40` `edgeNK_widths_ok` (every link width ≤ 24); solmath-stark-air `AIR-FORMAT.md` line 119 (`link_degree = 24`) |
| `openings` | 4 | `fmt:22,26` row-27 claims `4 · COLS` elements; `lean436/Sound/Decision.lean:72` |
| `k` | 3 | `fmt:9` `OOD_POINTS = 3` |
| `dO` | 1024 | `2^n`, `TRACE_ROWS_24 = 1024` |
| `N₀` | 2^23 | `fmt:15` `TREE_LEVELS = 21` leaves of four circle points (`fmt:37` `C1_LEAF_BYTES = 4 · C1_POINT_BYTES`) |
| `N₁` | 2^21 | the 2^21 leaves (first fold is four-to-one) |
| `N₂` | 2^19 | `fmt:40` `FOLDED_LEAF_BYTES = 4 · G_BYTES` (second fold four-to-one); `lean436/Sound/Query.lean:86` `Line₂ = Fin 524288` |
| `d₁` | 255 | `dO/4 - 1` |
| `d₂` | 63 | `fmt:34` `FINAL_BYTES = 64 · G_BYTES` (64 final coefficients) |
| `T₀, T₁, T₂` | 101951, 25488, 6372 | analysis parameters; `lean436/Sound/Query.lean:11` (`H` uses `25487 = T₁ - 1`) |
| `K₀, K₁, K₂` | `k0, k1, k2` | `lean436/Sound/Query.lean:33-35` |
| `dF` | 6 | `fmt:19` `FOLD_ROUND_COEFFS = 6` |
| `q` | 21 | `fmt:12` `QUERIES = 21` |
| `f` | 6 | `fmt:47` `CERTIFICATE_BYTES = 6 · 2 · G_BYTES` (six final rounds of degree two) |
| `a, b, c` | `atom`, `atom²`, `accepted` | `fmt:10-11` `F_BYTES = 20`, `G_BYTES = 40` (degree-5 and degree-10 extensions of M31); `lean436/Sound/Numbers.lean:56-57` |

The analysis parameters (`L`, the thresholds and the caps) are functions of
the code geometry (`n`, `N₀`) alone, which is the same as V2's; they are not
read from the Rust sources.
-/

open Finset
open V2.Sound

namespace StarkGen

/-- The current payment verifier: V2 with 139 copy links of degree 24. -/
def nk : Config where
  n := 10
  dR := 27
  L := 469
  cols := 30
  base := 27
  lanes := 33
  helpers := 4
  links := 139
  dLink := 24
  openings := 4
  k := 3
  dO := 1024
  N₀ := 8388608
  N₁ := 2097152
  N₂ := 524288
  d₁ := 255
  d₂ := 63
  T₀ := 101951
  T₁ := 25488
  T₂ := 6372
  K₀ := k0
  K₁ := k1
  K₂ := k2
  dF := 6
  q := 21
  f := 6
  a := atom
  b := atom^2
  c := accepted

/-- `nk` is `v2` with `links := 139` (a definitional identity; no numeral is
evaluated). -/
theorem nk_eq : nk = { v2 with links := 139 } := rfl

/-! ## Changing the link count -/

/-- Changing only `links` leaves every charge except the copy charge. -/
theorem rowCost_links (cfg : Config) (l : ℕ) {i : Test} (h : i ≠ .copy) :
    ({ cfg with links := l } : Config).rowCost i = cfg.rowCost i := by
  cases i
  · exact absurd rfl h
  all_goals rfl

/-- Changing only `links` preserves well-formedness (no condition of
`Config.WF` mentions `links`). -/
theorem wf_links {cfg : Config} (h : cfg.WF) (l : ℕ) : ({ cfg with links := l } : Config).WF := by
  obtain ⟨a, b, c, la, co, q, r, f0, f1, t, j0, j1, j2, sh, degree, rounds, l0⟩ := h
  exact ⟨a, b, c, la, co, q, r, f0, f1, t, j0, j1, j2, sh, degree, rounds, l0⟩

/-- The error bound changes only by the copy charge. -/
theorem errorBound_links (cfg : Config) (l : ℕ) :
    ErrorBound ({ cfg with links := l } : Config) =
      ErrorBound cfg - cfg.rowCost .copy + ({ cfg with links := l } : Config).rowCost .copy := by
  have key : ∀ i ∈ tests,
      ({ cfg with links := l } : Config).rowCost i - cfg.rowCost i =
        if i = .copy then ({ cfg with links := l } : Config).rowCost .copy - cfg.rowCost .copy
        else 0 := by
    intro i _
    split
    · subst_vars; rfl
    · rename_i h; rw [rowCost_links cfg l h, sub_self]
  have hs := sum_congr rfl key
  rw [sum_sub_distrib] at hs
  simp only [sum_ite_eq', all_tests, ite_true] at hs
  unfold ErrorBound
  linarith only [hs]

/-! ## The `nk` configuration -/

theorem nk_wf : nk.WF := by
  rw [nk_eq]; exact wf_links v2_wf 139

theorem nk_copyDeg : nk.copyDeg = 3892 := by
  norm_num [Config.copyDeg, nk]

theorem v2_copyDeg : v2.copyDeg = 3724 := by
  norm_num [Config.copyDeg, v2]

/-- The copy charge of `nk`: `469 · (3892 · atom)²`, with
`3892 = 139 · 24 + 4 · 139`. -/
theorem nk_rowCost_copy : nk.rowCost .copy = 469 * (3892 * atom)^2 := by
  norm_num [Config.rowCost, Config.copyDeg, nk]

theorem v2_rowCost_copy : v2.rowCost .copy = 469 * (3724 * atom)^2 := by
  norm_num [Config.rowCost, Config.copyDeg, v2]

theorem nk_rowCost_eq {i : Test} (h : i ≠ .copy) : nk.rowCost i = v2.rowCost i := by
  rw [nk_eq]; exact rowCost_links v2 139 h

/-- Each `nk` charge other than the copy charge is the V2 charge of
`Sound/Charges.lean`. -/
theorem nk_rowCost_cost {i : Test} (h : i ≠ .copy) : nk.rowCost i = cost i :=
  (nk_rowCost_eq h).trans (v2_rowCost i)

/-- Exact relation of the two error bounds. -/
theorem errorBound_nk :
    ErrorBound nk = ErrorBound v2 - v2.rowCost .copy + nk.rowCost .copy := by
  rw [nk_eq]; exact errorBound_links v2 139

/-- The same relation in closed form: `ErrorBound nk = R + 469·(3892² − 3724²)·atom²`. -/
theorem errorBound_nk_eq_R :
    ErrorBound nk = R + 469 * (3892^2 - 3724^2) * atom^2 := by
  rw [errorBound_nk, v2_errorBound, nk_rowCost_copy, v2_rowCost_copy]
  ring

theorem v2_copy_le_nk_copy : v2.rowCost .copy ≤ nk.rowCost .copy := by
  rw [nk_rowCost_copy, v2_rowCost_copy]
  have ha := atom_nonneg
  have h := pow_le_pow_left₀ (mul_nonneg (by norm_num) ha)
    (mul_le_mul_of_nonneg_right (by norm_num : (3724 : ℚ) ≤ 3892) ha) 2
  exact mul_le_mul_of_nonneg_left h (by norm_num)

theorem v2_le_nk : ErrorBound v2 ≤ ErrorBound nk := by
  rw [errorBound_nk]
  linarith only [v2_copy_le_nk_copy]

#print axioms nk_eq
#print axioms rowCost_links
#print axioms wf_links
#print axioms errorBound_links
#print axioms nk_wf
#print axioms nk_rowCost_copy
#print axioms nk_rowCost_eq
#print axioms nk_rowCost_cost
#print axioms errorBound_nk
#print axioms errorBound_nk_eq_R
#print axioms v2_le_nk

end StarkGen
