# Bytecode AIR descriptions in the parametric model

> This file is the first-pass record: findings F1 to F4 and the derivation of registration rules S8 to S11. The premises listed in section 4 have since been proved; the current theorem statements are in [`StarkGen/Bytecode/NOTES.md`](StarkGen/Bytecode/NOTES.md).

This file records the census of the per-AIR premises of the parametric soundness theorem (`StarkGen.IOP.guarantee` and its closed and `ok128` forms), the registration rules those premises need, and the Lean semantics of the AIR description format of `crates/solmath-stark-air/AIR-FORMAT.md` under `StarkGen/Bytecode/`. Paths are relative to `proofs/v2` unless stated otherwise; `lean436/...` is the V2 soundness library and `starkgen/...` this project.

## Requests to the existing `StarkGen/` files

The files under `starkgen/StarkGen/` that exist on 1 January 2027 belong to the payment instantiation. The Bytecode files only import them. Three changes would remove workarounds in `StarkGen/Bytecode/`:

- **Q1. A relation lane map instead of a prefix.** `Relation.le : width ≤ cfg.lanes` and `RowLayout.rows` read the relation lanes as the first `width` AIR lanes (`Fin.castLE R.le j`). A bytecode program emits its lanes in program order, and the lanes that the witness relation can contain (those that read base columns only and no challenge) need not form a prefix. Replacing `le` by an injection `lane : Fin width ↪ Fin cfg.lanes` and `Fin.castLE R.le j` by `R.lane j` in `RowLayout.rows` changes no proof of `StarkGen` (the field is used only in `extract_solution`, through `air.rows`). Until then the Bytecode relation has width equal to the longest prefix of such lanes, and the proposed rule S8 below (LogUp lanes last) makes that prefix contain every such lane.
- **Q2. The protocol part of `Identities` as a theorem.** `Identities` mixes facts about the accounting strategy (the recorded polynomials of twelve stages), which hold for every AIR once the strategy is built, with facts about the AIR. V2 builds the strategy in `lean436/P7/Tables.lean` (`fixedStrategy`, `tables`), `lean436/P8/Adaptive.lean` (`adaptiveStrategy`, `adaptiveTables`) and `lean436/Sound/Registered.lean` (`register`, `assemble`), all at V2 sizes. A parametric port, stated for any `A : Air cfg I₂ E K` that satisfies the AIR laws listed below, would turn `laws` into a consequence of those laws. Until then these fields are part of the premise `Remaining` of `registered_sound` (`StarkGen/Bytecode/Sound.lean`, section 4).
- **Q3. Nothing else.** `Air`, `Config`, `Codes`, `Identities` and `guarantee_ok128` are used as they are.

## 1. Census of the per-AIR premises

`guarantee_ok128` (`starkgen/StarkGen/IOPClosed.lean`) has, besides the configuration and the field sizes, the premises

```lean
(ok : cfg.withM31.ok128 = true)
(C : Codes cfg.withM31 D) (rows : RowLayout cfg.withM31 D A perm R)
(laws : ∀ r, Identities cfg.withM31 D A m (run cfg.withM31 D m P r) r p bits layout slots)
(len : Fintype.card I₂ = cfg.N₂)
```

for a geometry `D`, an AIR `A`, a strategy `p`, a prover `P`, a scan, a row permutation `perm`, a relation `R`, a bit order `bits : Bits cfg ≃ Row cfg`, a copy layout `layout : BaseTrace cfg E → Links cfg E` and LogUp slots `slots`. The strategy `p` is chosen by whoever applies the theorem; `Identities` must hold for that one strategy at every tape. For each field the table gives (a) the statement, (b) whether it depends on the AIR, (c) for the AIR-dependent ones the exact property of the AIR's functions it needs, and (d) how the V2 payment proof obtains it. "Protocol" means that the field holds for every `A` once the strategy is defined as in V2 (Q2); "geometry" means that it depends only on `D`, `cfg` and the AIR fields that are fixed by the geometry (`weight` at the out-of-domain slots, `inactive`, `finalEval`, `queryWeight`).

### 1.1 `Codes cfg D` (`starkgen/StarkGen/IOPRecon.lean`)

```lean
structure Codes (D : Geometry cfg I₂ B E K) : Prop where
  coord : ∀ i, D.nodes.x i = D.e (D.b (D.t i))
  first : Layer D.nodes.y D.nodes.x cfg.d₁ cfg.dO D.line D.circle D.inv₀
  second : Layer D.nodes.z D.nodes.y cfg.d₂ cfg.d₁ D.last D.line D.inv₁
  readBase : ∀ p i, D.read (p.map D.b) i = D.b (D.baseRead p i)
  parityZero : ∀ c, D.parity (D.circle.poly c) = 0
  inverse : ∀ p : E[X], p.natDegree ≤ cfg.dO → D.parity (p.map D.e) = 0 →
    D.circle.poly (fun i => D.e (D.read p i)) = p.map D.e
  four : (4 : K) ≠ 0
```

| Field | Statement | AIR? | V2 source |
|---|---|---|---|
| `coord` | the circle nodes are the embedded evaluation points | geometry | `lean436/Geom/Codes.lean` `v2Codes` |
| `first`, `second` | each fold is a four-to-one layer: the fibre transform and the line basis of degree `d₁` (resp. `d₂`) agree with the circle (resp. line) basis of degree `dO` (resp. `d₁`) | geometry | same |
| `readBase` | reading a base-field polynomial gives base-field values | geometry | same |
| `parityZero`, `inverse` | the parity functional vanishes exactly on the circle code | geometry | same |
| `four` | `4 ≠ 0` in `K` | field | same |

`Codes` does not mention `A`. V2 proves it for the one concrete geometry of `n = 10`, blowup `2^13` (`v2Codes : Codes v2Geometry`), and `lean436/P8/Interactive.lean` still takes `C₀ : Codes D` as a premise of `interactive`. A parametric `Codes` for the circle geometry of any `n`, `log_blowup` is a port of `lean436/Geom/` and is independent of the description; `registered_sound` keeps `C : Codes cfg D` as a premise, quantified over no AIR.

### 1.2 `RowLayout cfg D A perm R` (`starkgen/StarkGen/IOPExtraction.lean`)

```lean
structure RowLayout : Prop where
  rows : ∀ z (t : Trace cfg E) (a : Witness cfg B),
    (∀ j i, baseOf cfg t j i = D.b (a j i)) →
    ∀ i j, R.lanes (unpermute cfg perm a) i j = A.rows z t (perm i) (Fin.castLE R.le j)
  copies : ∀ a, R.copies (unpermute cfg perm a) = A.link (liftTrace cfg D a)
```

| Field | Statement | AIR? | Property of `A` needed | V2 source |
|---|---|---|---|---|
| `rows` | the first `width` lanes of `A.rows` at row `perm i`, for any copy coins `z` and any trace whose base columns are `a`, equal the relation lanes of the unpermuted witness | AIR | the first `width` lanes of `A.rows z t r` do not depend on `z` nor on the helper and mask columns of `t` | `lean436/P6/Payment.lean` `layout`: `R.lanes := lanes s (ordered D a)` and `rows` returns `lanes s (base t) (perm.symm i)` for `j < 31`, so the proof is by unfolding |
| `copies` | the relation's copy differences are `A.link` of the lifted witness | AIR | none beyond choosing `R.copies a := A.link (liftTrace a)` | same, `relation.copies := difference s (ordered D a)` |

For a bytecode description both fields hold by the definition of the relation from `airOf`, once the program has the dependency property of `rows`: every lane in the relation prefix must be computed without `LDCH`, without `LDCOL` of a non-base column and without `LOGUP`. That is a property of the program proved by induction over the instruction list (`StarkGen/Bytecode/Layout.lean`). `perm` can be the identity: the row order of the description is fixed by `bits`.

### 1.3 `Identities cfg D A m T w p bits layout slots` (`starkgen/StarkGen/IOPCore.lean`)

```lean
structure Identities : Prop where
  oracles : Oracles cfg D m T w p
  final : FinalTests cfg D A m T w p
  opening : OpeningTests cfg D A m T w p
  endpoint : ∀ v, listed cfg D T v → InCode cfg D v → EndpointLaw cfg D A m w v
  semantic : ∀ v, listed cfg D T v → InCode cfg D v → SemanticTests cfg D A m T w p bits v
  copy : CopyTests cfg D A m T w p layout slots
```

#### `oracles : Oracles` (`IOPSupport.lean`)

`set`, `first`, `second`, `slope`, `value`: the strategy's messages at `queries`, `fold₀`, `fold₁` and `affineBatch` are the actual support, the actual fold channels and the actual column lines of the received word. **Protocol**, no `A`. V2: `actual_oracles D m w C P p` in `lean436/Sound/Registered.lean`, for the strategy `register D m C P p` of `lean436/Sound/Prefixes.lean` that overwrites these four stages.

#### `final : FinalTests` (`IOPFinal.lean`)

```lean
structure FinalTests : Prop where
  evaluation : ∀ v i, (D.last.poly v).eval (D.nodes.z i) = dot v (A.queryWeight i)
  residuals : Recorded (msg .residual) (residual (left ..)) ∧ Recorded (msg .residual) (residual (right ..))
  pair : Recorded (msg .finalBatch) (lastError cfg D A m T w)
  partialSums : ∃ t : Fin cfg.f → K[X],
    ChainN t (lastPoint ..) (dot T.final (lastWeight ..))
      (A.finalEval T.final (lastPoint ..) * A.finalEval (lastWeight ..) (lastPoint ..)) ∧
    ∀ i, Recorded ((msg .finalRounds) i (prefixAt i ..)) ((T.certificate i).val - t i)
```

`evaluation` is **geometry**: it holds when `A.queryWeight i := basisWeight D.last (D.nodes.z i)` (V2 `basisDot`, `lean436/P7/Air.lean`). `partialSums` needs `A.finalEval = Cube.evaluate cfg.f` (`lean436/P7/Quadratic.lean`, already parametric in the number of rounds) so that the quadratic rounds `Cube.steps` form the chain (`Cube.chain`). `residuals`, `pair` and the recorded rounds are **protocol**. V2: `finalTests` in `lean436/P7/Final.lean`, with `completeAir.finalEval := Cube.evaluate 6` and `completeAir.queryWeight i := basisWeight D.last (D.nodes.z i)`. For a description these two fields are set from the geometry by `airOf`; the program never enters them.

#### `opening : OpeningTests` (`IOPBinding.lean`)

`parity`, `values`, `kappa`, `first`, `second`, `list`: the affine-batch direction tests of the parity and claim discrepancies, the κ, fold₀ and fold₁ discrepancy polynomials, and the out-of-domain candidate list are recorded by the strategy. They mention `A` only through `A.weight` and `A.inactive` inside `discrepancy`, `truePoly`, `firstError`, `secondError`, whose degree bounds (`≤ cfg.dF` for the fold products, `productBound` in `lean436/P7/Direction.lean`) do not depend on the weights. **Protocol.** V2: `directions`, `candidates`, `kappaTests`, `firstTests`, `secondTests` in `lean436/P7/Direction.lean`, assembled in `lean436/P7/Tables.lean` `tables`.

#### `endpoint : EndpointLaw` (`IOPExtraction`/`IOPCore.lean`)

```lean
def EndpointLaw (v : Tuple cfg E) :=
  ∀ j (i : Fin cfg.k), (v j).eval (points cfg D m w i) =
    (1 + points cfg D m w i ^ 2) ^ (cfg.dO / 2) * trueAnswers cfg D A m w v (slot cfg i) j
```

**Geometry.** It holds when the out-of-domain slots of `A.weight` are the circle-basis evaluation weights divided by the rational-parametrisation factor, `A.weight x pts (slot i) r := basisWeight D.circle (D.e (pts i)) r / D.e ((1 + pts i ^ 2) ^ (dO/2))`, and `(1 + t²)^(dO/2) ≠ 0` in `E` (true when `−1` is not a square in `E`, as for `|E| = p^5`, `p ≡ 3 mod 4`). V2: `endpoint`, `clearedEndpoint`, `denominator` in `lean436/P7/Air.lean` (with the exponent 512). The proof is the same for every `n`; `airOf` sets these slots from `D`.

#### `semantic : SemanticTests bits v` (`IOPSemantic.lean`)

```lean
structure SemanticTests (bits : Bits cfg ≃ Row cfg) (v : Tuple cfg E) : Prop where
  row : ChecksRow (msg .theta) (rowPoly cfg D A m w v)
  eq : ∀ i, ChecksRow ((msg .equality) i (prefixAt i ..)) (erasePoly (w .equality) (table .. bits v) i)
  sums : Recorded (msg .mu) (helperPoly cfg D A m w bits v)
  total : Recorded (msg .eta) (totalError cfg D A m T w bits v)
  sent : ∀ i, (msg .masked).sent i (prefixAt i ..) = T.semantic i
  partialSums : ∃ j, ChainN (fun i => ((msg .masked).truth i j (prefixAt i ..)).val) (w .masked)
      (trueTotal cfg D A m w bits v) (terminal cfg D A m w (trueAnswers cfg D A m w v))
```

`row`, `eq`, `sums`, `total`, `sent` are **protocol**: the strategy records `rowPoly` (degree `lanes − 1` in θ by `ofFn`), the erased equality polynomials (linear), `helperPoly` (degree `helpers` in μ by `ofFn`) and the η error (linear) of the listed candidates. V2: `selectedTest`, `erasePrefix` in `lean436/P7/Tables.lean`.

`partialSums` is the **AIR** field, and the one whose truth for a given description is least obvious. The strategy's `truth` polynomials are the partial sums of one function `f : (Fin n → E) → E` (V2 `partialPoly`, `partialChain` in `lean436/P8/Partial.lean`, which need only `2 ≠ 0` and the per-variable degree of `f`). The chain exists exactly when there is, for every trace `t = data v` and coins `z θ ζ μ η`, a function `f` with

1. **(terminal)** `f α = A.terminal z θ ζ μ η α (fun o c => trueAnswers … o c)` for every `α`, where the opening slots of `A.weight` make `trueAnswers` the value at `α` of the multilinear extension of column `c` composed with the opening map `π_o` (and the mask slot the ZK mask weight);
2. **(Boolean total)** `∑ b : Bits, f (bitPoint b) = A.maskTotal t + (helperPoly …).eval μ * η`, where `helperPoly = ofFn (helpers+1) (Fin.cons (contract ζ table n) (A.sums t))` and `table b = (ofFn lanes (A.rows z t (bits b))).eval θ`;
3. **(degree)** for every point `r` and variable `i`, `x ↦ f (update r i x)` is a polynomial function of degree at most `dR` (V2 `Individual`, degree 27).

For a description, `f α` is the verifier's value `mask(α) + η · result(α)` with `result = eq(ζ, α) Σ_i θ^i C_i(α) + Σ_t S_t(α)` (format section 2) evaluated at the true claims. Item 1 then holds by the definition of `airOf.terminal` and of the opening weights. Item 2 splits into three sums over the cube: `Σ_b mask(b) = maskTotal` (a property of the ZK weight table), `Σ_b eq(ζ, b) Σ_i θ^i C_i(b) = contract ζ table n` (V2 `interpolation`, `lean436/P8/Interp.lean`) which needs **`C_i` at a Boolean point to equal `A.rows z t (bits b) i` with `A.rows` independent of θ, ζ, μ, η**, and `Σ_b Σ_t S_t(b) = Σ_j μ^{j+1} A.sums t j`, which needs **the sum terms to be a polynomial in μ without constant term, of degree at most `helpers`, whose other inputs are trace values, and `A.sums t j` the cube sum of its `μ^{j+1}` coefficient**. Item 3 needs **the static degree bound of format section 6 to bound the per-variable degree of each `C_i` and `S_t` as a function of `α` (with the claims as functions of `α`)**, together with the mask's per-variable degree `≤ dR`. V2: `answersAt` (`lean436/P8/Opening.lean`), `booleanTotal`, `rowSum`, `helperSum` (`lean436/P8/Total.lean`), `maskSum` (`lean436/P8/Mask.lean`), and the degree lemmas `individual` (`P8/Opening.lean`), `terminalD`, `laneD`, `helperD` (`P8/TerminalDegree.lean`), `roundD` (`P8/RoundDegree.lean`) and `paymentD` (`P8/PaymentDegree.lean`), all written for the one payment `terminalAt`.

#### `copy : CopyTests layout slots` (`IOPSemantic.lean`)

```lean
structure CopyTests (layout : BaseTrace cfg E → Links cfg E) (slots : LogUpSlots cfg) : Prop where
  char : ∀ n : ℕ, 0 < n → n ≤ cfg.links → (n : E) ≠ 0
  links : ∀ t i, A.link t i = if i ∈ (layout t).enabled then (layout t).src i - (layout t).dst i else 0
  tests : ∀ u, projectedList cfg D T u → let L := layout (fun j => D.read (u j))
    (∃ i, L.broken i) → ∃ i, L.broken i ∧ ∃ j, let pair := (msg .copy) j; L.Trial i pair.1 ∧ L.Trial i pair.2
  equations : ∀ v, listed cfg D T v → InCode cfg D v →
    let z : Challenges E := w .copy; let L := layout (trace cfg D v)
    LogUp cfg D A m w L z.1 slots.lane₁ slots.a₁ slots.b₁ v ∧ LogUp cfg D A m w L z.2 slots.lane₂ slots.a₂ slots.b₂ v
```

| Field | AIR? | Property needed | V2 source |
|---|---|---|---|
| `char` | field and AIR count | `links < char E`; with `char E = p` this is S7 | `characteristic` (`lean436/P6/Payment.lean`) |
| `links` | AIR, definitional | `A.link` is defined from `layout` | `copy_identity` (`P6/Payment.lean`) |
| `tests` | protocol, with one AIR degree fact | the strategy records `compare` and `guard · numerator` of the first broken link; their degrees `≤ links·dLink` and `≤ 4·links` need **every fingerprint polynomial `src i`, `dst i` of `layout t` to have degree `≤ dLink`** | `copies`, `captures` (`P6/CopyList.lean`), `link_degree` (`P6/Payment.lean`) |
| `equations` | AIR | **`LogUp`**: if LogUp lane `slots.lane` vanishes on every row and the guard does not vanish at the copy challenge, then `numerator = reduced · (A.sums t a − A.sums t b)` at that challenge | `logUp` (`P6/Copy.lean`), `quotient`, `residues` (`P6/Residues.lean`), `activeSum` |

`LogUp` for a description unfolds as follows. At a Boolean row `r` with `act(r) ≠ 0` and no vanishing `δ`, the vanishing of `d[j]` gives `h_j(r) = Σ_{σ<n_p} w_σ(r)/δ_σ(r) − Σ_{consumer σ} w_σ(r)/δ_σ(r)` (format 4.8). With `ρ(e)` the indicator of the entry's row (needs `hi`, `lo` to be the two `SELPROD` blocks of the table's split) and at most one entry per side and row (format rule: entries strictly increasing in `(side, lo, block)`), the sum over rows of `act(r) h_j(r)` is `Σ_{enabled pairs} (1/(χ − src(λ)) − 1/(χ − dst(λ)))`, provided **`act(r) = 1` at every row that carries an entry**; it equals `numerator/reduced` (V2 `quotient`). And `A.sums t a − A.sums t b = Σ_r h_j(r) − Σ_r (1 − act(r)) h_j(r) = Σ_r act(r) h_j(r)` needs **the two helper sums of repetition `j` to be the cube sums of `h_j` and `(1 − act) h_j`**, which is the shape of the sum term above.

### 1.4 Summary

| Premise | Depends on the description through | Route for `airOf d` |
|---|---|---|
| `Codes` | nothing | premise of `registered_sound` (geometry; V2 `v2Codes` for one geometry) |
| `RowLayout` | lane dependencies | from the program by induction (a full relation needs S8 or Q1) |
| `oracles`, `opening`, the recorded parts of `final`, `semantic`, `copy.tests` | nothing (strategy) | premise `Remaining` until Q2 |
| `final.evaluation`, `final` chain, `endpoint` | geometry fields set by `airOf` | from the definitions of `airOf` |
| `semantic.partialSums` items 1–3 | terminal, lanes, sum terms, degrees | from the program under S8, S9, S11 |
| `copy.char` | `links` | S7 |
| `copy.links` | link layout | definitional |
| `copy.tests` degree fact | windows | window length `≤ n_lanes = link_degree` |
| `copy.equations` | `LOGUP` operands, sum terms | from the program under S9, S10 |

Section 4 records which of these routes are compiled and what remains.

## 2. Registration rules that the premises need (findings)

S1 to S7 (`AIR-FORMAT.md` 5.1, `crates/solmath-stark-air/src/register.rs` `scope`) do not imply the AIR-dependent premises. Each item below gives a description that `register` accepts and for which a premise fails, and the smallest rule that restores it. The descriptions are variants of the base description of `crates/solmath-stark-air/tests/register.rs` (three base columns, two helper columns, a mask column, `n = 10`, one table with two pairs, `LOGUP` with `k = 2`, challenges as in S3). A scratch program linked against `solmath-stark-air` at this branch's merge base `181db88d892` ran `validate` and `register` on each variant on 1 January 2027; all five variants register (`register` returned `Ok`, with the static degree bound 10, 10, 10, 255, 10).

- **F1. Lanes may read θ, ζ, μ or η.** Variant 2 appends `t = LDCH 4` (θ), `c = LDCOL 0 0`, `y = c − 1`, and emits `−θ·y` and then `y`. Its θ-combination contains `θ^i(−θ y) + θ^{i+1} y = 0` for every trace, so the lane `y = 0` (column 0 equals 1) is never checked, while any reading of the program as row constraints contains it. In the model, `A.rows` receives only the copy coins, so no `airOf` makes item 2 of `semantic.partialSums` hold. *Rule S8:* a value that reaches an `EMIT` depends on no challenge row `≥ 4` (θ, ζ, μ, η), and on rows `0..3` only as the λ and χ operands of `LOGUP`; the two `LOGUP` outputs are the last two `EMIT`s. (The second clause makes the relation prefix of Q1 contain every lane that reads base columns only.)
- **F2. The sum terms are unconstrained.** The base description of `tests/register.rs` emits `EMITSUM h₁` and `EMITSUM h₂` (variant 0), and variant 4 has no `EMITSUM`; both register. Without a μ-separated sum term of the helper totals the LogUp balance is not checked: in variant 4 the lanes force `h_j(r)` row by row and nothing forces `Σ_r h_j(r) = 0`, so the copy links are not enforced. Item 2 of `semantic.partialSums` and `copy.equations` fail. `AIR-FORMAT.md` 5.2 (A5) states that `register` does not check the shape of `EMITSUM` terms. *Rule S9:* the sum terms add up to `Σ_{j<2} (μ^{2j+1} h_j + μ^{2j+2} (1 − act) h_j)` with μ the challenge row `n + 5`, and `h_j`, `act` the `LOGUP` operands; without a table there is no `EMITSUM`. Two ways to implement it: (i) `register` accepts only the fixed instruction sequence that computes this term (the one the payment AIR uses), or (ii) in the proved scope the interpreter appends this term itself from the `LOGUP` operands and `EMITSUM` is not used. Either way `helpers = 4`.
- **F3. The `LOGUP` selectors and activity are unconstrained.** Variant 1 passes register 0 (the constant 0) as `act`; both `LOGUP` outputs are identically zero, the helper columns are free, and the copy check is void. Likewise `hi` and `lo` may be any registers, so that `ρ(e)` is not the entry's row indicator. `copy.equations` fails. *Rule S10:* `hi` and `lo` were last written by `SELPROD hi 0 (n − nl)` and `SELPROD lo (n − nl) nl` for the table's `nl`; `act` is register 1, or was last written by `SELSUM` of a row set (with the same `hi`, `lo`) that contains the row of every table entry.
- **F4. The degree bound saturates at 255.** `validate` keeps degrees in `u8` with saturating addition and multiplication (`dadd`, `dscale` in `src/validate.rs`) and compares `max(1 + cdeg, sdeg)` with `sumcheck_degree ≤ 255`. Variant 3 emits the sum term `x^{256}` (`LDCOL` and eight `SQR`); its computed bound is 255 and it registers with `sumcheck_degree = 255`, while the true round polynomials have degree 256. Item 3 of `semantic.partialSums` fails. (Lane degrees do not saturate harmfully: `1 + 255 = 256` is computed in `u32` and rejected.) *Rule S11:* reject when any computed degree reaches 255, or compute degrees without saturation and keep rule 11.

S8 to S11 are registration rules, not format changes: every description in the proved scope that the repository contains (the payment AIR) is expected to satisfy them; the Rust `scope` function would need the corresponding checks. In Lean, `Registered d` is the conjunction of the rules that `register` checks today, and `Scope d` is S8 to S11. Each theorem assumes only the rules its proof uses: `registered_sound` (section 4) assumes `Registered d` and S8; S9 to S11 are the rules that the proofs of the fields still in `Remaining` will need.

## 3. Lean files

Under `starkgen/StarkGen/Bytecode/` (new files only):

| File | Content |
|---|---|
| `Syntax.lean` | abstract syntax of a decoded description (format sections 3.2 to 3.9, instruction set of section 4) |
| `Eval.lean` | the interpreter as a fold over the instruction list, over any commutative ring (`eval.rs`, `logup.rs`, `poseidon.rs`) |
| `Checks.lean` | `validOk` (rules 2, 4 to 11, 13, `validate`), `scopeOk` (S1 to S7, `scope`), `configOf` (`model_params`, `ok128::derive`), and S8 to S11 (`s8`, `s9`, `s10`, `s11`, `Scope`) |
| `Registered.lean` | `Registered d := validOk d ∧ scopeOk d ∧ (configOf d).withM31.ok128` |
| `AirOf.lean` | `airOf`, the copy layout `layoutOf` over the declared table entries, the relation `relOf` |
| `Layout.lean` | non-interference of clean lanes (`run_clean`) and `rowLayout` |
| `Sound.lean` | `Remaining`, `identities_of`, the three discharged `Identities` fields, `registered_sound` |
| `Instances.lean` | Fibonacci and Poseidon2-chain checks; the payment bridge statement |

Each instruction is one constructor of `Instr` with one case in `step`, `reads`, `writes`, `outDeg`, `walkGood` and in the non-interference lemma `step_agree`; a new instruction (format version 2) adds one case to each. The copy semantics (`layoutOf`) is stated over the declared table entries, so a compiled link schedule is a refinement of it.

The model of the validator and interpreter is a Lean definition written to follow the Rust functions named in `Checks.lean`; a proof that the Rust code computes these definitions is a separate refinement job.

## 4. What compiles (1 January 2027)

`registered_sound` (`StarkGen/Bytecode/Sound.lean`), as it compiles:

```lean
theorem registered_sound (d : Description) (hreg : Registered d) (h8 : s8 d = true)
    [Fintype E] [Fintype K] (pub : ℕ → E) (bit : ℕ → Bool) (ξ : E) [Fintype I₂]
    (D : IOP.Geometry (cfgOf d) I₂ B E K) (zk : ZkWeights (cfgOf d) E K)
    (m : Finset E) [Nonempty (Outside m)] [Nonempty (StarkGen.Sample (cfgOf d) I₂)]
    (p : Strategy (IOP.Game (cfgOf d) D m)) (scan : IOP.Scan I₂)
    (P : IOP.Prover (cfgOf d) D m) {bits : IOP.Bits (cfgOf d) ≃ IOP.Row (cfgOf d)}
    {slots : IOP.LogUpSlots (cfgOf d)}
    (C : IOP.Codes (cfgOf d) D)
    (rest : ∀ r, IOP.Remaining (cfgOf d) D (airOf d pub bit ξ D zk) m (IOP.run (cfgOf d) D m P r) r p
      bits (layoutOf d bit) slots)
    (len : Fintype.card I₂ = (configOf d).N₂)
    (hf : Nat.card E = (2 ^ 31 - 1) ^ 5) (hg : Nat.card K = (2 ^ 31 - 1) ^ 10)
    (hm : m.card = 2 ^ 31 - 1) :
    prob (event fun r : IOP.Coins (cfgOf d) D m =>
      IOP.Unexplained (cfgOf d) D (airOf d pub bit ξ D zk) m (IOP.run (cfgOf d) D m P r) r scan
        (Equiv.refl _) (relOf d pub bit ξ D zk)) ≤ 1 / 2 ^ 128
```

with `cfgOf d = (configOf d).withM31`; `#print axioms`: `propext`, `Classical.choice`, `Quot.sound`. It is `guarantee_ok128` at `airOf d`, with these premises discharged:

| Premise of `guarantee_ok128` | Discharged by | From |
|---|---|---|
| `ok` | `hreg.2.2` | rule 14 |
| `RowLayout` | `rowLayout` (`Layout.lean`) | `validOk` (operands, row sets) and S8, by induction over the program (`run_clean`) |
| `Identities.final.evaluation` | `evaluation_of` | `airOf.queryWeight` is the basis weight of `D.last` |
| `Identities.copy.char` | `char_of` | S7 (`links < p`) and `|E| = p^5` (`V2.Sound.prime_p`) |
| `Identities.copy.links` | `links_of` | definition of `airOf.link` |

The other fields of `Identities` are the premise `rest : Remaining …` (same statements, collected by `identities_of`):

| Field in `Remaining` | Kind | What its proof for `airOf d` needs |
|---|---|---|
| `oracles`, `residuals`, `pair`, `opening`, the recorded rounds in `partialSums`, `semantic` items `row`, `eq`, `sums`, `total`, `sent` | protocol | the parametric strategy of Q2 (V2: `lean436/P7/Tables.lean`, `P8/Adaptive.lean`, `Sound/Registered.lean`); independent of the description |
| the chain in `final.partialSums` | geometry | `airOf.finalEval = Cube.evaluate cfg.f` holds by definition; `Cube.chain` gives the chain, inside the same strategy port |
| `endpoint` | geometry | V2 `endpoint`, `clearedEndpoint`, `denominator` (`lean436/P7/Air.lean`) with exponent `dO/2`, and `(1 + t²)^(dO/2) ≠ 0` in `E` |
| `semantic.partialSums` | AIR | items 1 to 3 of section 1.3: terminal (definitional), Boolean total (S8 for θ-independence, S9 for the sum term, V2 `interpolation`), per-variable degree (S11, and a degree lemma per instruction proved by induction over the program, including `POS2` and `LOGUP`) |
| `tests` | protocol, one AIR fact | the strategy port, and `natDegree (fingerprint) ≤ dLink` (window length at most `n_lanes`, rule 13) |
| `equations` | AIR | S9 and S10, and V2 `quotient`, `residues`, `activeSum` (`lean436/P6`) restated for `logupOut` |
| `Codes` (separate premise) | geometry | one proof per geometry (V2 `v2Codes`, `lean436/Geom/Codes.lean`) |

Two parameters of `airOf` are not in a version-1 description: the zero-knowledge weight table `zk : ZkWeights` (format section 2, "supplied with the verifier build"), and the geometry `D`. Neither enters `RowLayout` or the three discharged fields.

The instances (`Instances.lean`): `fib_lanes` and `fib_rows` give the five Fibonacci lanes of `tests/fib.rs`; `chain_lanes` gives the first seven lanes of the Poseidon2 chain of `tests/poseidon_chain.rs` as `pos2Out` on the claims. The payment bridge, equality of `airOf payment_description` with the payment `Air` (rows, helper sums, links and terminal), is stated in the closing comment of `Instances.lean` with what its proof needs.

The compile runs are rows of `runs.tsv` (file, exit status, seconds, peak RSS in KiB, swap, key); each ran alone in a systemd scope with `MemoryHigh=6G`, `MemoryMax=8G`, `MemorySwapMax=0`, against the pinned Aeneas Lean backend and its compiled Mathlib, in a workspace of its own.
