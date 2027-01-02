# solmath-stark-cpi

`no_std` CPI helper for calling the `solmath-stark` Circle STARK verifier from a Solana program.

## Devnet program IDs

- Verifier (`solmath_stark_cpi::ID`): `JYaNbM9tdQzw4bqKbfzGwu943L3FWRNGmGjhduCLn1x`
- Example caller (`solmath_stark_cpi::EXAMPLE_CALLER_ID`): `5K3Gd8LNFLbBA2jEDhUB79utZPdwXkimE2Sa8375jEK`
- Staging / upload (`solmath_stark_cpi::UPLOAD_ID`): `6PYiup2nQ8CoYtRSYwzev4YX2t1n9ZY3wXEC7VYZx7Kk`

## Verify a proof from your program

Fix the AIR ID your program accepts (a constant or a field in your configuration account), build the public input from your own state, and call `invoke_verify`:

```rust
use solmath_stark_cpi::invoke_verify;
use solana_program::{
    account_info::AccountInfo, entrypoint::ProgramResult, program_error::ProgramError,
    pubkey::Pubkey,
};

const MY_AIR_ID: [u8; 32] = [/* SHA-256 of your registered AIR description */ 0; 32];

pub fn verify_and_act(accounts: &[AccountInfo], public_inputs: &[u8]) -> ProgramResult {
    let [verifier, air, proof, ..] = accounts else {
        return Err(ProgramError::NotEnoughAccountKeys);
    };
    // Clears return data, calls VERIFY by CPI, and checks that return data came
    // from solmath_stark_cpi::ID and matches MY_AIR_ID and SHA-256(public_inputs).
    let _public_hash = invoke_verify(verifier, air, proof, &MY_AIR_ID, public_inputs)?;

    // The proof is valid for MY_AIR_ID and public_inputs; apply state changes here.
    Ok(())
}
```

Transactions invoking your instruction must request a 256 KiB heap (`HEAP_BYTES`) and at least `verify_ceiling + caller_cu` compute units (registration caps `verify_ceiling` at `1,390,000`, leaving `CALLER_ALLOWANCE = 10,000` CU within the 1,400,000 CU limit).

## Return-data authentication

On acceptance, the verifier sets 73 bytes of Solana return data:

```text
"ASTKRES1" (8) || air_id (32) || SHA-256(public_inputs) (32) || 0x01 (1)
```

`invoke_verify` performs three steps:

1. Checks `verifier.key == &ID` and `verifier.executable`.
2. Calls `set_return_data(&[])` so stale return data cannot pass for the verifier's result, then invokes `VERIFY` (`tag = 0x02`, accounts `[air (ro), proof (ro)]`, data `[0x02] || public_inputs`).
3. Calls `check_return_data(&expected_air_id, public_inputs)`, which verifies that `get_return_data()` returned `ID` as the returning program and the exact 73-byte acceptance payload.

If you invoke the verifier manually, build the instruction with `verify_instruction(&air_key, &proof_key, public_inputs)`, clear return data before `invoke`, and call `check_return_data(&expected_air_id, public_inputs)` immediately afterwards. Every function has a `*_with_id` counterpart for custom deployments.

## Feature flags

- `program` (default): enables `solana-program` types (`ID`, `verify_instruction`, `check_return_data`, `invoke_verify`, `air_address`).
- `--no-default-features`: zero dependencies, `no_std` byte-level constants (`devnet::VERIFIER`, `RESULT_MAGIC`, `RESULT_BYTES`, `expected_result`, `check_result`, `Error`).
