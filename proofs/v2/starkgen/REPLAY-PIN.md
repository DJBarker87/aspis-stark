# Lean Replay Record

Clean replay of the merged `proofs/v2/starkgen` Lean tree in an empty workspace object directory on `BUILD_HOST`.

## 1. Source Revision and Toolchain

- Base pin: revision `7898c12bd83`
- Merged revisions (in order, zero merge conflicts, zero changes outside `proofs/`):
  1. `3b620a98fab` -> merge commit `a3b7c7b2085`
  2. `ba13c03516e` -> merge commit `fd92b188a45`
  3. `a8fc04689e6` -> merge commit `1a5c5de36a0`
- Replayed source commit: `1a5c5de36a076466d55e932996b9c85372577b65`
- Lean toolchain: `Lean (version 4.36.0-rc2, x86_64-unknown-linux-gnu, commit b35cb10cf2ced51a2fd1880cfdbf75c71ab7a35a, Release)`
- Read-only dependencies (`LEAN_PATH` tail): pinned Aeneas Lean backend (`0d21a9ec7bbb`), Mathlib (`9d581dfff2e4`), and packages under `$AENEAS_LEAN/.lake/packages/*/.lake/build/lib/lean`.
- Workspace `lib/` at replay start: empty (`0` `.olean` files).

## 2. Exact Replay Command and Scope Policy

Per-module compile command executed by the DAG scheduler across up to 4 concurrent scopes (aggregate cap `32 GiB < 40 GiB`; new scopes gated on `MemAvailable >= 20 GiB`, minimum observed `MemAvailable = 52,436,488 KiB`):

```sh
systemd-run --user --scope -q \
  -p MemoryHigh=6G -p MemoryMax=8G -p MemorySwapMax=0 \
  /usr/bin/time -o logs/<module>.time -f "<target>.lean\t%x\t%e\t%M\t%W\t<sha>" \
  timeout 900 lake env lean -j1 -M7000 -DElab.async=false \
  [-DautoImplicit=false for ArkLib/*] \
  -R src -o lib/<target>.olean src/<target>.lean
```

Workspace `src/` layout: `proofs/v2/lean436/` (excluding `Priv/`), `proofs/v2/lean436/Priv/P10/Secret.lean` at `src/P10/Secret.lean`, `proofs/v2/bchlink/vendor/{ArkLib,CompPoly}`, `proofs/v2/starkgen/StarkGen/`, and `proofs/v2/starkgen/translate/{SolmathStarkAirHeader,SolmathStarkOk128}`. `proofs/v2/starkgen/workspace.sh` assembles this layout (without the since-removed `SolmathStarkOk128`) from an aspisZK checkout.

## 3. Counts, Timings, and Memory

| Scope | Modules | Exit 0 | Failed | Wall time (s) | Summed module wall (s) | Peak RSS (KiB) | Peak RSS module | Swaps |
|---|---:|---:|---:|---:|---:|---:|---|---:|
| Complete `StarkGen` model closure (30 non-Translate roots) | 817 | 817 | 0 | — | 2,878.56 | 5,835,504 | `StarkGen/Bytecode/SeededClock.lean` | 0 |
| Model closure + `SolmathStarkAirHeader`, `SolmathStarkOk128`, `HeaderRefinement` | 822 | 822 | 0 | — | 2,903.43 | 5,835,504 | `StarkGen/Bytecode/SeededClock.lean` | 0 |
| Full directory closure (all 491 files under `proofs/v2/starkgen`) | 823 | 822 | 1 | 797.12 | 2,949.76 | 5,835,504 | `StarkGen/Bytecode/SeededClock.lean` | 0 |
| One-file axioms check (`PinAxiomsAudit.lean`, 42 declarations) | 1 | 1 | 0 | 1.37 | 1.37 | 3,827,340 | `PinAxiomsAudit.lean` | 0 |

Breakdown of the 822 passing modules: 485 `StarkGen` model modules, 150 `lean436` modules, 1 `lean436/Priv` module (`P10/Secret.lean`), 181 `bchlink/vendor` (`ArkLib` and `CompPoly`) modules, 4 Aeneas-translated slice modules (`SolmathStarkAirHeader.{Types,Funs}`, `SolmathStarkOk128.{Types,Funs}`), and 1 translation refinement module (`StarkGen/Translate/HeaderRefinement.lean`).

Slowest passing modules: `StarkGen/Bytecode/SeededMiddle.lean` (`128.37 s`, `4,038,304 KiB`), `StarkGen/Bytecode/Differential.lean` (`112.49 s`, `3,133,656 KiB`), `StarkGen/FiatShamir/Discharge/FixtureRangeCheck.lean` (`103.41 s`, `3,519,112 KiB`), `StarkGen/FiatShamir/Discharge/FixtureClaim.lean` (`90.68 s`, `5,224,116 KiB`), and `StarkGen/Bytecode/PaymentRegistered.lean` (`72.32 s`, `5,110,584 KiB`).

### Standalone Failed Module

`StarkGen/Translate/Ok128Refinement.lean` (SHA-256 `3fb6ff52a76c36d30b0879298d260b330bec51420e6bf46cdee2cec37d0d3d0d`, inherited from revision `7898c12bd83` via `56b339c497a`, not imported by any other module) exited `1` in `46.33 s` (`4,041,536 KiB` peak RSS, `0` swaps). First error verbatim:

```text
src/StarkGen/Translate/Ok128Refinement.lean:1211:8: error: unsolved goals
case pos
a : ok128.Big
s : U32
q : UScalar UScalarTy.U32
hq : s / 64#u32 = ok q
hqv : ↑q = ↑s / ↑64#u32
r : UScalar UScalarTy.U32
hr : s % 64#u32 = ok r
hrv : ↑r = ↑s % ↑64#u32
w : Usize := UScalar.cast UScalarTy.Usize q
hwv : ↑w = ↑s / 64
hr64 : ↑r < 64
hs_eq : ↑s = 64 * ↑w + ↑r
hge : ¬UScalar.cast UScalarTy.Usize q ≥ ok128.LIMBS
hw48 : ↑w < 48
start : Usize := ok128.LIMBS.wrapping_sub w
hstart : ↑start = 48 - ↑w
hloop1 : ok128.shl_assign_loop1 a true (ok128.LIMBS.wrapping_sub (UScalar.cast UScalarTy.Usize q)) = ok (a, true)
hok1 : true = true → true = true ∧ ∀ (k : ℕ), ↑start ≤ k → k < 48 → limb a k = 0
htop_zero : ∀ (k : ℕ), 48 - ↑w ≤ k → limb a k = 0
hva_pref : bigVal a = bigValPrefix a (48 - ↑w)
hrne : (r != 0#u32) = true
hrpos : 0 < ↑r
top_idx : Usize := start.wrapping_sub 1#usize
htop_idx : ↑top_idx = 48 - ↑w - 1
top_limb : U64 := (↑a)[↑top_idx]
hidx_top :
  Array.index_usize a ((ok128.LIMBS.wrapping_sub (UScalar.cast UScalarTy.Usize q)).wrapping_sub 1#usize) = ok top_limb
sh : U32 := U32.wrapping_sub 64#u32 r
hi_bits : U64 := top_limb.wrapping_shr sh
hhi_val : ↑hi_bits = limb a (48 - ↑w - 1) / 2 ^ (64 - ↑r)
hhi_ne : (top_limb.wrapping_shr (U32.wrapping_sub 64#u32 r) != 0#u64) = true
⊢ (let (a1, ok1) := (a, true)
    if ok1 = true then do
      let i4 ← Array.index_usize a1 ((ok128.LIMBS.wrapping_sub (UScalar.cast UScalarTy.Usize q)).wrapping_sub 1#usize)
      if (i4.wrapping_shr (U32.wrapping_sub 64#u32 r) != 0#u64) = true then ok (false, a1)
        else do
          let out ← ok128.shl_assign_loop2 a1 (UScalar.cast UScalarTy.Usize q) r ok128.Big.ZERO ok128.LIMBS
          ok (true, out)
    else ok (false, a1)) =
    ok (false, a)
```

Subsequent errors in the same file: unsolved goal at line 1225, deterministic heartbeat timeouts (`200000`) at lines 1601, 1729, 2263, and 2266, and `Unknown identifier 'wf_spec'` at line 2347.

- **2027-01-02:** `StarkGen/Translate/Ok128Refinement.lean` was removed after the replay; the 822 replayed passing modules are unaffected because none imports it (leaving 822 of 822 modules passing).
- **2027-01-02:** After regenerating the committed slices from the pinned source (`PIN-TRANSLATION.md`), the stale `SolmathStarkOk128.{Types,Funs}` slice (2 unimported modules) and both obsolete overlays were removed, and `SolmathStarkAirHeader.{Types,Funs}` were replaced with the pinned-source regeneration (`a214162e...`, `41638054...`). Focused compiles of `SolmathStarkAirHeader.{Types,Funs}` (`0.93 s` / `1,473,012 KiB`, `1.39 s` / `1,496,524 KiB`) and unchanged `StarkGen/Translate/HeaderRefinement.lean` (`17.25 s` / `3,799,496 KiB`, `0` swaps, standard axioms only) all exited `0`. The active tree count is therefore **820 of 820** passing modules (817 model-closure + 2 `SolmathStarkAirHeader` + 1 `HeaderRefinement`).

## 4. Consistency and Executable Checks

- `fits128-vectors.tsv`: byte-identical between `crates/solmath-stark-air/tests/data/fits128-vectors.tsv` and `proofs/v2/starkgen/StarkGen/FiatShamir/Discharge/fits128-vectors.tsv` (SHA-256 `3ed44e5bc2c630d72884a0aa2228f7d05f018a476b4d5eb10a5caf69afe92e8a`).
- `fits128_ref.py`: byte-identical between `crates/solmath-stark-air/tests/data/fits128_ref.py` and `proofs/v2/starkgen/StarkGen/FiatShamir/Discharge/fits128_ref.py` (SHA-256 `bf7a0353322a304d987a69121ab681eaf74715e21e4513e19d4f29d16dc99253`).
- `s12_domains.tsv`: byte-identical between `crates/solmath-stark-air/tests/vectors/s12_domains.tsv` and `proofs/v2/starkgen/StarkGen/FiatShamir/Discharge/fixtures/s12_domains.tsv` (SHA-256 `eac9ab1cda65dbf146ab8159bc8653d7c89dd8ae92bf515545b9bbe7f80d6db9`).
- `StarkGen/Bytecode/Differential.lean` (`#eval write`, `#eval writeActive` during replay) generated:
  - `agreement.tsv`: SHA-256 `a344c9fda3a708b39a134026e10bbb5e58af675e378b1c6b7dff92ed424c0d10` (matches committed `StarkGen/Bytecode/vectors/agreement.tsv` and `crates/solmath-stark-air/LEAN-AGREEMENT.md`).
  - `active.tsv`: SHA-256 `837ae597ca1f9e125a0e3665762cfb1243e59d8cd176ddeb50996419177f7709` (matches committed `StarkGen/Bytecode/vectors/active.tsv` and `crates/solmath-stark-air/LEAN-AGREEMENT.md`).
  - `payment.v1` (`1c386467c2b5096496652074dffb083c70db93e5f9b1784d5a6c9cb599bb5e64`) and `payment.v2` (`b87c089acef7d705451c9f1ce277fcbf8742c351832ccaddc7b7d9d436fe2e08`) match `crates/solmath-stark-air/LEAN-AGREEMENT.md`.
- `StarkGen/FiatShamir/Discharge/FitsVectors.lean` exited `0` (`360 matching prices and decisions`).
- `StarkGen/FiatShamir/Discharge/TestCases.lean` exited `0`: all 18 verdicts matched (3 valid proofs `true` across ordinary Fibonacci, declared-compact Payment V2, and built-in masked Fibonacci; 15 single-bit proof mutations `false`).
- Static scan across all 823 files in the local closure found `0` occurrences of `sorry`, `axiom`, `native_decide`, or `implemented_by`.

## 5. Axioms Table

Executed in one file (`PinAxiomsAudit.lean`, exit `0`, `1.37 s` wall, `3,827,340 KiB` peak RSS, `0` swaps) against the freshly replayed `lib/` directory. Every listed declaration depends exclusively on `[propext, Classical.choice, Quot.sound]`. Zero non-standard axioms appear.

| Group | Declaration | Source file | Axioms |
|---|---|---|---|
| Soundness | `StarkGen.FiatShamir.Discharge.registered_proof_bound` | `StarkGen/FiatShamir/Discharge/Headline.lean` | `propext`, `Classical.choice`, `Quot.sound` |
| Soundness | `StarkGen.FiatShamir.Discharge.registered_work_bound` | `StarkGen/FiatShamir/Discharge/Headline.lean` | `propext`, `Classical.choice`, `Quot.sound` |
| Soundness | `StarkGen.FiatShamir.Discharge.Certified.per_proof` | `StarkGen/FiatShamir/Discharge/Certified.lean` | `propext`, `Classical.choice`, `Quot.sound` |
| Soundness | `StarkGen.FiatShamir.Discharge.Rust.ordinary_bound` | `StarkGen/FiatShamir/Discharge/ByteBound.lean` | `propext`, `Classical.choice`, `Quot.sound` |
| Soundness | `StarkGen.FiatShamir.Discharge.Rust.builtin_bound` | `StarkGen/FiatShamir/Discharge/Modes.lean` | `propext`, `Classical.choice`, `Quot.sound` |
| Soundness | `StarkGen.FiatShamir.Discharge.Rust.declared_bound` | `StarkGen/FiatShamir/Discharge/Modes.lean` | `propext`, `Classical.choice`, `Quot.sound` |
| Registration | `StarkGen.FiatShamir.Discharge.Registered128.registered` | `StarkGen/FiatShamir/Discharge/Registered128.lean` | `propext`, `Classical.choice`, `Quot.sound` |
| Registration | `StarkGen.FiatShamir.Discharge.Registered128.single` | `StarkGen/FiatShamir/Discharge/Registered128.lean` | `propext`, `Classical.choice`, `Quot.sound` |
| Registration | `StarkGen.FiatShamir.Discharge.Registered128.capacity` | `StarkGen/FiatShamir/Discharge/Registered128.lean` | `propext`, `Classical.choice`, `Quot.sound` |
| Registration | `StarkGen.FiatShamir.Discharge.registered128_iff` | `StarkGen/FiatShamir/Discharge/Registered128.lean` | `propext`, `Classical.choice`, `Quot.sound` |
| Instance 1 | `StarkGen.FiatShamir.Discharge.fibonacci128` | `StarkGen/FiatShamir/Discharge/Certified.lean` | `propext`, `Classical.choice`, `Quot.sound` |
| Instance 2 | `StarkGen.FiatShamir.Discharge.payment128_v1` | `StarkGen/FiatShamir/Discharge/Certified.lean` | `propext`, `Classical.choice`, `Quot.sound` |
| Instance 3 | `StarkGen.FiatShamir.Discharge.payment128_v2` | `StarkGen/FiatShamir/Discharge/Certified.lean` | `propext`, `Classical.choice`, `Quot.sound` |
| Instance 4 | `StarkGen.FiatShamir.Discharge.Fixtures.Chain.certified128` | `StarkGen/FiatShamir/Discharge/Shipped.lean` | `propext`, `Classical.choice`, `Quot.sound` |
| Instance 5 | `StarkGen.FiatShamir.Discharge.Fixtures.Preimage.certified128` | `StarkGen/FiatShamir/Discharge/Shipped.lean` | `propext`, `Classical.choice`, `Quot.sound` |
| Instance 6 | `StarkGen.FiatShamir.Discharge.Fixtures.RangeCheck.certified128` | `StarkGen/FiatShamir/Discharge/Shipped.lean` | `propext`, `Classical.choice`, `Quot.sound` |
| Instance 7 | `StarkGen.FiatShamir.Discharge.Fixtures.Claim.certified128` | `StarkGen/FiatShamir/Discharge/Shipped.lean` | `propext`, `Classical.choice`, `Quot.sound` |
| Instance 8 | `StarkGen.FiatShamir.Discharge.Fixtures.Allowlist.certified128` | `StarkGen/FiatShamir/Discharge/Shipped.lean` | `propext`, `Classical.choice`, `Quot.sound` |
| Instance bounds | `Rust.fibonacci_bound`, `Rust.payment_bound`, and `{Chain,Preimage,RangeCheck,Claim,Allowlist}.{per_proof,work}` (12 declarations) | `ByteBound.lean`, `Modes.lean`, `*Bounds.lean` | `propext`, `Classical.choice`, `Quot.sound` |
| Hiding (built-in) | `StarkGen.Zk.Prefix.Seeded.SourceModel.Variable.Requests.model` | `StarkGen/Bytecode/SeededModel.lean` | `propext`, `Classical.choice`, `Quot.sound` |
| Hiding (built-in) | `StarkGen.Zk.Prefix.Seeded.SourceModel.Variable.fixed_request` | `StarkGen/Bytecode/SeededFixedRequest.lean` | `propext`, `Classical.choice`, `Quot.sound` |
| Hiding (built-in) | `StarkGen.Zk.Prefix.Seeded.SourceModel.Variable.fresh_campaign` | `StarkGen/Bytecode/SeededWrapper.lean` | `propext`, `Classical.choice`, `Quot.sound` |
| Declared mask | `StarkGen.Bytecode.DeclaredZk.compact_zk` | `StarkGen/Bytecode/DeclaredZk/Weights.lean` | `propext`, `Classical.choice`, `Quot.sound` |
| Declared mask | `StarkGen.Bytecode.DeclaredZk.compact_air` | `StarkGen/Bytecode/DeclaredZk/Weights.lean` | `propext`, `Classical.choice`, `Quot.sound` |
| Declared mask | `StarkGen.Bytecode.DeclaredZk.compact_relation` | `StarkGen/Bytecode/DeclaredZk/Weights.lean` | `propext`, `Classical.choice`, `Quot.sound` |
| Declared mask | `StarkGen.Bytecode.DeclaredZk.compact_payment_bound` | `StarkGen/Bytecode/DeclaredZk/Weights.lean` | `propext`, `Classical.choice`, `Quot.sound` |
| Proximity | `StarkGen.prox_of_johnson` | `StarkGen/ProxProof.lean` | `propext`, `Classical.choice`, `Quot.sound` |
| Proximity | `StarkGen.prox_circle`, `prox_first`, `prox_second`, `v2_bch` | `StarkGen/ProxProof.lean` | `propext`, `Classical.choice`, `Quot.sound` |

(Also verified in its own compile log: `StarkGen.Translate.Header.{valid_v2_flags_spec, formatOk_flags_agree, view_header_refines_directory, view_header_of_decodes_registered}` each depend only on `propext`, `Classical.choice`, `Quot.sound`.)

## 6. Headline Statements Verbatim and Hypothesis Classification

### 6.1 Per-Proof Soundness (`StarkGen/FiatShamir/Discharge/Headline.lean:9-14`)

```lean
theorem registered_proof_bound (d : Description) (reg : Registered128 d) (scope : Scope d)
    (fmt : SeedFormat) (suffix : Option Declared.Layout) (valid : ModeValid d suffix)
    (magic : Bytes) (u : User) (fits : ScheduleFits d fmt u (verifierCalls d) 0 1) :
    prob (event fun y : Words (verifierCalls d) =>
      modeFailure d reg.registered fmt suffix magic (byteRun u (verifierCalls d) [] y)) ≤
      1 / 2^128
```

| Hypothesis | Classification | Meaning |
|---|---|---|
| `d : Description`, `fmt : SeedFormat`, `suffix : Option Declared.Layout`, `magic : Bytes` | Model parameter | Circuit description, seed format (bound or unbound), built-in or declared mask layout, proof magic bytes. |
| `reg : Registered128 d`, `scope : Scope d`, `valid : ModeValid d suffix` | Model parameter | Decidable/arithmetic Lean registration predicates (`validOk`, `scopeOk`, `s8`–`s12`, `WFc`, `fits128Int = true`, and declared layout validity when `suffix = some a`). |
| `u : User`, `fits : ScheduleFits d fmt u (verifierCalls d) 0 1` | Other (adversary & budget) | Arbitrary deterministic adaptive prover constrained to at most `verifierCalls d` oracle calls and one verification's priced stage allowance (`Q = 0, k = 1`). |
| `byteRun u (verifierCalls d) [] y` over uniform `y : Words (verifierCalls d)` | Random-oracle assumption | Lazily sampled uniform 256-bit random oracle on byte strings (modelling SHA-256). |
| Named cryptographic assumptions | None | No external cryptographic hardness axiom is assumed beyond the random-oracle model. |

### 6.2 Work-Normalised Soundness (`StarkGen/FiatShamir/Discharge/Headline.lean:20-25`)

```lean
theorem registered_work_bound (d : Description) (reg : Registered128 d) (scope : Scope d)
    (fmt : SeedFormat) (suffix : Option Declared.Layout) (valid : ModeValid d suffix)
    (magic : Bytes) (u : User) (L : ℕ) :
    prob (event fun y : Words L =>
      modeFailure d reg.registered fmt suffix magic (byteRun u L [] y)) ≤
      (1 + 1 / (2:ℚ)^92) * L / 2^128 + J L
```

| Hypothesis | Classification | Meaning |
|---|---|---|
| `d : Description`, `fmt : SeedFormat`, `suffix : Option Declared.Layout`, `magic : Bytes` | Model parameter | Circuit description, seed format, mask mode, and proof magic bytes. |
| `reg : Registered128 d`, `scope : Scope d`, `valid : ModeValid d suffix` | Model parameter | Decidable/arithmetic Lean registration predicates and mode validity. |
| `u : User`, `L : ℕ` | Other (adversary & budget) | Arbitrary deterministic adaptive prover making `L` total oracle queries (verifier queries included). |
| `byteRun u L [] y` over uniform `y : Words L` | Random-oracle assumption | Lazily sampled uniform 256-bit random oracle on byte strings (modelling SHA-256). |
| Named cryptographic assumptions | None | No external cryptographic hardness axiom is assumed beyond the random-oracle model. |

### 6.3 Built-In Masking Hiding (`StarkGen/Bytecode/SeededModel.lean:49-60`)

Section variables: `{d : Description}`, `{I K S H : Type} [Field K] [Fintype H] [Fintype S] {a : ℕ}`, `(c : Context d I K)`, `(h : Lazy.History Bytes radix a)`, `(r : H → Caller S H)`, `(q : ℕ)`.

```lean
theorem model (extra : Finset Bytes) :
    ∃ A : Finset Bytes, extra ⊆ A ∧ (∀ j, h.prior j ∈ A) ∧
      covered A (batch s₀).toProgram ∧
      ∀ (w : H → IOP.Witness cfg M)
        (_ : ∀ j, IOP.Valid cfg (relOf d c.input c.bit c.ξ c.D (verifierZk d)) (w j))
        (reject : H → X d → Bool),
        (∀ j, covered A (run c (w j))) ∧ (∀ j y u, (session (requestSystem c w h r q reject j) y).ask u ∈ A) ∧
        ∀ Q i,
          Close (independentLaw c w h r q reject A Q i) (simulate c h r q A Q i)
            (bound d (m d) (m d) a q (8*Q)) ∧
          Close (checkedLaw c w h r q reject A Q i) (simulate c h r q A Q i)
            (Q * (28 / (radix : ℝ)) + bound d (m d) (m d) a q (8*Q))
```

| Hypothesis | Classification | Meaning |
|---|---|---|
| `d`, `I`, `K`, `[Field K]`, `c : Context d I K` (`reg`, `sc`, `hm : d.masked = true`, `input`, `bit`, `ξ`, `D`, `header`) | Model parameter | Registered, scoped masked circuit description, field/domain geometry, public inputs, and transcript header binding. |
| `S`, `H`, `[Fintype H]`, `[Fintype S]`, `r : H → Caller S H`, `q : ℕ`, `extra : Finset Bytes` | Other (adversary & caller) | Finite caller state/observation spaces, adaptive caller issuing `Q` proof requests with up to `q` additional oracle queries per step, and any finite set `extra` of extra queried byte strings. |
| `w`, `IOP.Valid ... (w j)`, `reject` | Model parameter | Valid base-column witnesses for every caller state and arbitrary active-pole rejection predicate on the pre-C2 draws. |
| `h : Lazy.History Bytes radix a` and uniform `t : Table A` (`uniformOfFintype (Table A)`) | Random-oracle assumption | Single shared classical random oracle on byte strings with `a` prior pinned answers (`h.prior`, including the AIR digest) and independent uniform 256-bit seeds per attempt. |
| Named cryptographic assumptions | None | No external cryptographic hardness axiom is assumed beyond the random-oracle model. |

#### Declared Payment Mask Weights (`StarkGen/Bytecode/DeclaredZk/Weights.lean:181-182`)

Section variables: `{E K : Type} [Field E] [Field K]`.

```lean
theorem compact_zk (reg : Registered paymentV2) :
    declaredZk (E := E) (K := K) (placement reg compact) = paymentZk
```

| Hypothesis | Classification | Meaning |
|---|---|---|
| `E`, `K`, `[Field E]`, `[Field K]` | Model parameter | Extension field types for the weight table. |
| `reg : Registered paymentV2` | Model parameter | Registration proof for the frozen payment V2 description (discharged by `Payment.registered_v2`). |
| Random-oracle / cryptographic assumptions | None | Pure algebraic and combinatorial equality of weight tables. |

Note from `StarkGen/Bytecode/DECLARED-ZK.md`: `compact_zk` equates the declared compact layout's verifier weights to `paymentZk` (so `airOf` and `relOf` coincide). The payment's own hiding theorem (`V2.ZK.Campaign.Seeded.Online.Wire.Joint.campaignPrivacy` in `proofs/v2/lean436/Priv/P14/Measure.lean`) targets the V2 unbound seed (binding byte 0); `StarkGen` contains no hiding theorem for `paymentZk` or the AIR-bound general seed.

### 6.4 Proximity Gap Entry Point (`StarkGen/ProxProof.lean:84-86`)

Credit: ArkLib's formalisation of BCH+25 Theorem 4.6 (vendored under `proofs/v2/bchlink/vendor/ArkLib`).

```lean
theorem prox_of_johnson (K : Type) [Field K] [Fintype K] {n d T D cap : ℕ}
    (hd : 1 ≤ d) (hdn : d ≤ n - 2) (hquad : 121 * d * n ≤ 100 * T ^ 2)
    (hcap3 : 1331 * D * n ^ 2 ≤ 3 * d * cap) : Prox K n d T D cap
```

| Hypothesis | Classification | Meaning |
|---|---|---|
| `K : Type`, `[Field K]`, `[Fintype K]` | Model parameter | Arbitrary finite field. |
| `n d T D cap : ℕ`, `hd`, `hdn`, `hquad`, `hcap3` | Model parameter | Reed-Solomon code length `n`, degree bound `d`, Johnson agreement threshold `T`, curve degree `D`, and exception count cap `cap` satisfying the Johnson side conditions. |
| Random-oracle / cryptographic assumptions | None | Unconditional coding-theory theorem over any finite field. |

## 7. Replay of the Renamed Tree (2027-01-02)

- Source: the Lean files of revision `3b45826` (`StarkGen/`, `translate/SolmathStarkAirHeader/`), with `proofs/v2/lean436` (tree `daf10d638d4d`) and `proofs/v2/bchlink/vendor` (tree `827eef3f9595`) of aspisZK `3a0cde9497b`, assembled as by `workspace.sh` (888 Lean files). Workspace `lib/` at start: empty (`0` `.olean` files).
- Command: `bytecode-check.sh` over all 488 `.lean` files under `StarkGen/` and `translate/SolmathStarkAirHeader/`, one module at a time in its own scope (`MemoryHigh=6G`, `MemoryMax=8G`, `MemorySwapMax=0`, `timeout 900`, `-j1`), on the toolchain and dependencies of section 1.
- The run has two segments. Segment 1 (driver wall `2,615.67 s`) compiled 790 modules with exit `0` and stopped at `StarkGen/FiatShamir/Discharge/FitsVectors.lean` (exit `1`, `1.26 s`): `error: no such file or directory (error code: 2) file: fits-input.txt`. The working directory lacked `fits-input.txt` and the `StarkGen/FiatShamir/Discharge/fixtures/` files read by `FitsVectors.lean`, `TestCases.lean` and `FixtureHints.lean`; `workspace.sh` now supplies them. Segment 2 (driver wall `2,851.13 s` in total, `235.46 s` for this segment) continued with the same `src/` and `lib/` after adding those inputs and compiled the remaining 30 modules with exit `0`.
- Result: **820 of 820** modules exit `0` (486 `StarkGen` including `Translate/HeaderRefinement`, 2 `SolmathStarkAirHeader`, 150 `lean436`, 1 `P10/Secret`, 181 `ArkLib`/`CompPoly`), the same count and breakdown as section 3 after the 2027-01-02 removals. Summed module wall `2,797.02 s`; peak RSS `5,836,212 KiB` (`StarkGen/Bytecode/SeededClock.lean`); `0` swaps. No log contains `sorryAx`, an error, or native reduction.
- Executable checks: `Differential.lean` wrote `agreement.tsv` (`a344c9fd…0c10`) and `active.tsv` (`837ae597…7709`), equal to the committed vectors; `FitsVectors.lean` printed `360 matching prices and decisions`; `TestCases.lean` gave 18 verdicts (3 `true`, 15 `false`) as expected.
- Axioms: the 42 `#print axioms` queries of section 5 (`receipts/renamed-audit.txt`; exit `0`, `1.43 s`, `3,828,248 KiB`, `0` swaps) and the four `StarkGen.Translate.Header` theorems each depend on exactly `[propext, Classical.choice, Quot.sound]`.
- Receipts: `receipts/renamed-runs.tsv` (every compile, including the failed segment-1 row) and `receipts/renamed-axioms.tsv`.
