# Questions on the solmath-stark interface files

Questions raised by the prover (`crates/solmath-stark-prover`) about `crates/solmath-stark/INTERFACE.md` (core) and `crates/solmath-stark-air/AIR-FORMAT.md` (AIR). Each entry states the question, the reading the prover uses until it is answered, and the revision of the interface file it refers to.

## Q1 (resolved by INTERFACE.md v4, core 60c1aa4e069) (core, INTERFACE.md v1 at 33d9391a69b): batching exponent of the claim sets without ZK

`verify::batch_claim` computes `claim = boundary + kappa * sum_j g_j h_j` with `h_j = sum_k kappa^k V_{k+1,j}`, so claim set `p` carries `kappa^(1+p)` and OOD point `k` carries `kappa^(1+claim_sets+k)` whether or not `cfg.zk` is set. `weights::PointWeights::at_table_g` uses `kpow[zk_off + p]` and `kpow[zk_off + claim_sets + k]` with `zk_off = 0` when `cfg.zk` is `None`, that is `kappa^p` and `kappa^(claim_sets+k)`. With ZK both give `1 + p`. Without ZK the final relation check compares against weights that are `1/kappa` times the weights whose inner product with the committed coefficients equals the batched claim, so no honest proof passes (`Error::Relation`).

Question: which side is meant to change? The prover uses the `batch_claim` convention (claim set `p` at `kappa^(1+p)`, OOD point `k` at `kappa^(1+claim_sets+k)`, boundary at `kappa^0`) in both modes; `zk: None` proofs are accepted once `at_table_g` uses an offset of 1 in both modes, or the prover changes one constant if `batch_claim` drops the factor instead.

## Q2 (answered by AIR-FORMAT.md v2 at 4c9ba25a114): mapping an AIR description to a `Config`

Raised against AIR-FORMAT.md v1, which did not say how `c2_ext_cols`, `c1_ext_cols`, `pre_c2_challenges`, `post_c2_challenges`, `tau`, the sampler limits, `slot_nodes`, `magic`, `variant` and the domains follow from a description. Version 2 stores every one of them in the Shape and Protocol sections and `interface::config_params` reads them; the prover builds its `Config` with that function (`air::config_from_air`).

## Q3 (resolved by INTERFACE.md v4: semantic-row cap 64) (INTERFACE.md v1): `MAX_SEMANTIC_ROWS = 30` and the zerocheck point

With `zc + n <= n_ch` the zerocheck point takes `n` challenges, so `semantic_rows = n_ch + n + 1 >= 2n + 2`, which caps `n` at 14 for an AIR whose zerocheck point uses independent challenges (the payment shares its challenges and needs 17 for `n = 10`). With a mask column (`zk`, one more challenge) the cap is `n <= 12`, since `n` is even. Is `n <= 14` intended for bytecode AIRs, or should the zerocheck point be derived from fewer challenges (for example powers of one challenge)? The prover follows the file as written. AIR-FORMAT.md v2 states the rule `n_ch + n + 1 <= 30` explicitly, so the cap is intended.

## Q4 (resolved by INTERFACE.md v4: solmath-fields `=0.1.0` from crates.io in every crate; the prover's path shim is gone) (both crates): two paths to solmath-fields

`crates/solmath-stark/Cargo.toml` names solmath-fields as `../solmath-fields` (a local link to the checkout), `crates/solmath-stark-air/Cargo.toml` by a relative path that leaves the repository. Cargo treats them as two packages with the same name and version and refuses to put both into one lockfile, so no crate can depend on both (the prover and the phase-1d verifier program need both). The prover builds the unmodified air sources through `crates/aspis-stark-prover/air-src/Cargo.toml` (`[lib] path` pointing at `../../aspis-stark-air/src/lib.rs`, solmath-fields at the core's path). Question: can both manifests use the same path (the relative link `../solmath-fields`, or `solmath-fields = "=0.1.0"` once published)?

## Q5 (resolved by INTERFACE.md v4: `log_rows + log_blowup <= 28`; `tests/large.rs` proves and verifies (12,13), (14,10), (16,8)) (core `Config::validate`, INTERFACE.md v3): sizes of the scoping study's capacity table

`validate` requires `log_rows + log_blowup <= 23`. The capacity table of the scoping study (`docs/ASPIS-STARK-SCOPE.md` of the source repository, section "Capacity") lists `(n, b)` = (12, 13), (14, 10), (16, 8), (18, 10) and (20, 8), whose domains have `2^24` to `2^28` points; only (10, 13) is admitted. With Q3, a description with a mask column also needs `n <= 12`. Question: is the limit 23 final for the on-chain verifier (the table then reads as a cost model only), or will the core admit larger domains? The prover has no such limit of its own; `prove::prove_timed_beyond_limits` and `examples/bench_prove.rs` measure it at the table's sizes without producing verifiable proofs.

## Q6 (resolved: the core owns `aspis-stark-payment-tests`, the air tests moved to `aspis-stark-air-payment-tests`; the prover's conformance crate is `aspis-stark-prover-payment-tests`; all three are source-repository crates not included here) (core 54f51936227 and air 0a2372414a5): two versions of `aspis-stark-payment-tests`

Both branches add `aspis-stark-payment-tests` with different `Cargo.toml`, `Cargo.lock`, `.gitignore` and `src/lib.rs` (the core moves configuration 1 there as a library; the air branch has a test-only crate with an empty library), so merging both into one branch stops at an add/add conflict. The prover branch has merged air ca050347091 and core 33d9391a69b, and its payment conformance crate (`payment-conformance/`) uses configuration 1 at its earlier path `crates/aspis-stark/payment`. Question: which manifest and library does the reconciled crate keep? The conformance crate changes its path to `aspis-stark-payment` once the two branches agree.
