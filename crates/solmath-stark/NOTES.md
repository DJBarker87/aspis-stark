# Prefix masking measurements

[ZK-DESIGN.md](ZK-DESIGN.md) states the fixed-tape claim and gives the
cost table. [MASKING.md](../solmath-stark-prover/MASKING.md) describes
the seeded and explicit modes. The Rust API adds `masked: bool` to
`Desc`. Use false for existing descriptions. The wire flag shares the
version 2 header introduced with the run encoding and LANES.

## Sources and binaries

The comparison base is `03841e48055`. Design `df2289c844d` precedes the
merge of AIR `fb11a4d0d66`. Implementation `5b2261c9281` supplies the
production verifier. Tests and CLI validation are in `e9310b6ba2f`.
The full workspace run preceded the additional CLI validation, prefix
degree test and isolated payment cost test. Focused runs covered those
changes. Documentation and Rust comments followed.

LiteSVM 0.16.0, signed v1 transactions, 256 KiB heap, 1,400,000 CU limit,
sBPF v3, platform tools v1.57. The largest verifier frame was 4,032 bytes.

| Program | Bytes | ELF SHA-256 |
|---|---:|---|
| Verifier | 832184 | af1827284b46596fd38b857399c950b69fc7894e6030323fb656c6753d61a2b9 |
| Example caller | 26520 | b5e8dad65f77cc4e8434ea0d272dbaacef46fc983febb1d4a406eb75af03b62c |
| Upload | 22040 | 5f0829cb2fb8061f344734b614df163c20c457cc82d6d5a62a698fc8ac49507c |

## Reproduction and outcomes

Use the release workspace with two build jobs and one test thread.
The workspace run (source repository) enabled `aspis-stark-air-payment-tests/fixture-proofs`
and `aspis-stark-program/payment-conformance` (crates not included here) and used
`--no-fail-fast`. It passed 98 tests, including the large domain
cases and the signed matrix with all 53 negative cases. All four
ignored tests passed separately.

* Follow `INTEGRATION.md` of the source repository's `aspis-stark-program` (not included here) for the
  three ELFs, staged inputs and register trace. For `profile` use
  `STARK_PROFILE=masked-fib,masked-chain` and the CLI examples in
  [CLI.md](../solmath-stark-prover/CLI.md). Fresh proofs measured 604,762
  and 954,481 CU for direct verification and 102,063 and 365,978 CU for
  registration. The design table uses the deterministic test seeds in
  `masked::masked_examples`. Each example rejected 14 edited proofs and
  a changed public input. The native verifier rejected zero weights too.
* `masked::reject_invalid_declarations` compares the signed registration
  error to the native one and checks rollback. In the initial matrix,
  a version 1 Fibonacci description changed to version 2 was accepted.
  Version 2 permits the same empty table section. The invalid-version
  input now uses 3. The error and rollback checks are unchanged.
* Run `payment_air::payment_in_masked_prefix` with `STARK_PREFIX_PAYMENT`
  set to the `masked-payment` directory under `STARK_INPUTS`. Then run
  the ignored `masked::payment_registration_cost`. A real transfer
  fixture with both LogUp helpers passes the native numeric check and
  verification. A copy endpoint at row 2,048 fails validation. The AIR
  has 8,968 bytes. Its estimated verify ceiling exceeds the 1,390,000 CU
  maximum. Signed registration exhausted 1,400,000 CU before freezing
  an account. A separate VM with a native-validated account fixture
  also exhausted 1,400,000 CU in the caller transaction, with 1,396,290
  CU consumed inside the verifier. Neither figure measures completion.
* The ignored `diff_v2` tests used the bound prover and V2 fixtures.
  Four bound proofs passed and 2,064 mutations failed. Four unbound
  proofs passed. All 4,139 rejected mutations matched the reference
  error variant.
* For `zk = None`, use the `write_core_vectors` seed and shapes, change
  the final `fib_air` parameter to false and use `validate` because S1
  requires mask slots. The base and current prover emitted byte-identical
  descriptions, public inputs and proofs. Proof SHA-256 values follow.

| n,b,q | SHA-256 |
|---|---|
| 10,13,21 | 147766ddfd23d36f58fac47af4569faa818c22daef48d9fb29efe02c118e9f30 |
| 10,14,19 | 5b33681f3f71328d1a301045807dc06aeb4c7c776b5c595d566e161874eb5603 |

The unchanged `write_core_vectors` also reproduced all three files of
each committed core vector exactly.

## Statistical evidence only

`prefix_tests.rs` uses a 256-row, four-query circuit outside rule 14.
A private Boolean column can be constant zero or one with the same
public Fibonacci statement. Exact elimination gave M31 rank 41 on
padding and 0 after removing it. Over the quintic field the spare rank
was 20, round and direct rank 101, joint U,V and fold rank 112, and
conditional fold rank 70. Dependent multipliers and an all-zero alpha
failed the guard. The prover refused a non-Boolean active value.

For 64 proofs per witness the four bins were (11,20,16,17) and
(15,15,14,20). One bit hashes the complete proof and replayed opening
state. The other combines bytes from a claim, round, OOD, query and
final message. These projections can catch a constant output. They
provide no statistical distance bound for the adaptive view.

## Build and test records

Wall time in seconds and peak RSS in KiB from timed commands. All runs
reported zero swaps. The scopes used 6 GiB high, 8 GiB maximum and zero
swap. The upload build initially lacked two workspace library inputs.
Restoring the source inputs allowed the unchanged upload program to build.

| Target | Exit | Wall | RSS |
|---|---:|---:|---:|
| Initial core and AIR tests | 0 | 7.05 | 183336 |
| Payment harness compilation | 0 | 182.80 | 643896 |
| Workspace release compilation | 0 | 47.04 | 279840 |
| Initial verifier build | 0 | 32.24 | 412020 |
| Caller build | 0 | 0.55 | 167316 |
| Upload missing inputs | 1 | 0.06 | 70048 |
| Upload build | 0 | 28.07 | 411300 |
| Verifier after configuration comparison | 0 | 5.34 | 200356 |
| Verifier after digit check | 0 | 3.84 | 187172 |
| Unflagged input generation | 0 | 8.01 | 495504 |
| Unflagged instruction profile | 0 | 4.38 | 138192 |
| CLI prefix proofs and profiles | 0 | 25.58 | 494716 |
| Rank and sample tests | 0 | 13.57 | 238400 |
| Initial matrix with version 2 negative input | 101 | 11.98 | 514704 |
| Native prefix payment | 0 | 58.31 | 503632 |
| Payment registration cost | 0 | 4.80 | 293772 |
| Full release workspace | 0 | 293.71 | 1981080 |
| Bound prover and both differential tests | 0 | 166.31 | 548092 |
| CLI validation and signed prefix tests | 0 | 15.54 | 514180 |
| Payment registration and isolated CPI | 0 | 7.95 | 290488 |
| Base comparison and core vector reproduction | 0 | 25.89 | 985680 |

## Fixed-tape and one-attempt checks

At `fa7322ad6d6`, the standalone Python 3.12 test
`crates/solmath-stark-prover/tests/test_fixed_tape.py` passed the joint
comparison and all four controls. The command in
[the finite example](ZK-DESIGN.md#exhaustive-finite-example) ran at
nice level 10 on macOS, exit 0, 8.80 s wall time, 1,151,500,288 bytes
peak RSS and zero swaps.

At `841da342aac`, the prefix entry point maps sampler, transcript and
guard rejection to a terminal error. The change affects the error seen
by callers and leaves the proof bytes and verifier unchanged. A fresh
three-crate workspace containing core, AIR and prover used the release
profile and lockfile from the STARK workspace. The focused command was

```sh
timeout 900 nice -n 10 cargo +1.94.1 test --offline --release -j2   -p solmath-stark-prover --lib prefix::tests:: -- --test-threads=1
```

All three tests passed, including `prefix_abort_is_terminal`. Exit 0,
16.08 s wall time including compilation, 241,456 KiB peak RSS, zero
swaps. The Linux scope used 6 GiB high, 8 GiB maximum and zero swap.

At `00692f1ebc6`, [the Lean model](../../proofs/v2/starkgen/StarkGen/Zk/README.md)
covers the fixed-tape joint law and the conditional replay implication.
[Single-file receipts](../../proofs/v2/starkgen/StarkGen/Zk/runs.tsv)
identify the sources, timings and memory. [The design](ZK-DESIGN.md)
separates those statements from the obligations for the seeded prover.
