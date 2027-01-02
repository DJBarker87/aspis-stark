//! Independent LiteSVM security tests for `solmath-stark-verifier`, `aspis-upload`,
//! `solmath-stark-example-caller`, `solmath-stark-cpi`, and `solmath-stark-client`.
//!
//! Uses compiled SBF ELFs from `$STARK_ELF_DIR` deployed at the devnet program IDs.

mod common;

use solmath_stark_air::builder::encode;
use solmath_stark_air::format::{PUB_BASE, PUB_EXT};
use solmath_stark_client::ix::PublicSource;
use solmath_stark_client::rpc::Rpc;
use solmath_stark_client::*;
use solmath_stark_prover::air::{prove_air, AirRandomness};
use solmath_stark_prover::demo::{fib_air, fib_trace, pub_bytes};
use solmath_stark_prover::Sha256 as ProverSha;
use solmath_stark_verifier::layout::{
    self, read_header, GROWTH_PER_INSTRUCTION, OFF_BUMP, OFF_STATE, STATE_ALLOCATING,
    STATE_REGISTERED, StarkProgramError,
};
use common::SvmRpc;
use sha2::{Digest, Sha256};
use solana_account::Account as SvmAccount;
use solana_instruction::{AccountMeta, Instruction};
use solana_message::{v1, VersionedMessage};
use solana_signer::Signer;
use solana_transaction::versioned::VersionedTransaction;
use std::sync::OnceLock;
use std::time::Duration;

struct Case {
    air: Vec<u8>,
    public: Vec<u8>,
    proof: Vec<u8>,
}

fn sha(parts: &[&[u8]]) -> [u8; 32] {
    let mut h = Sha256::new();
    for p in parts {
        h.update(p);
    }
    h.finalize().into()
}

fn prove_case(air: Vec<u8>, base: Vec<Vec<u32>>, public: Vec<u8>, seed: u8) -> Case {
    let (proof, _) =
        prove_air(&air, &[&public], &base, &[], &AirRandomness::Seed([seed; 32]), false, ProverSha)
            .expect("honest proof");
    verify_locally(&air, &public, &proof).expect("accepted locally");
    Case { air, public, proof }
}

fn fib_a() -> &'static Case {
    static C: OnceLock<Case> = OnceLock::new();
    C.get_or_init(|| {
        let (base, pv) = fib_trace(10, 2, 3);
        prove_case(encode(&fib_air(10, 13, 21, true)), base, pub_bytes(&pv), 11)
    })
}

fn fib_b() -> &'static Case {
    static C: OnceLock<Case> = OnceLock::new();
    C.get_or_init(|| {
        let (base, pv) = fib_trace(10, 5, 7);
        prove_case(encode(&fib_air(10, 13, 21, true)), base, pub_bytes(&pv), 12)
    })
}

fn fib_alt_air() -> &'static Case {
    static C: OnceLock<Case> = OnceLock::new();
    C.get_or_init(|| {
        let (base, pv) = fib_trace(10, 2, 3);
        prove_case(encode(&fib_air(10, 14, 19, true)), base, pub_bytes(&pv), 13)
    })
}

fn fib_padded() -> &'static Case {
    static C: OnceLock<Case> = OnceLock::new();
    C.get_or_init(|| {
        let mut d = fib_air(10, 13, 21, true);
        d.consts = (0..3000u32).map(|i| i.wrapping_mul(2_654_435_761) % 0x7fff_ffff).collect();
        let (base, pv) = fib_trace(10, 2, 3);
        prove_case(encode(&d), base, pub_bytes(&pv), 14)
    })
}

fn kp(tag: u8) -> Keypair {
    Keypair::new_from_array([tag; 32])
}

fn fast_client<'a>(rpc: &'a SvmRpc, payer: &'a Keypair) -> Client<'a, SvmRpc> {
    let mut c = Client::new(rpc, payer);
    c.options.poll_interval = Duration::from_millis(1);
    c.options.resend_interval = Duration::from_millis(5);
    c
}

fn fund(rpc: &SvmRpc, addr: Address, lamports: u64) {
    let mut svm = rpc.svm.lock().unwrap();
    svm.set_account(
        addr,
        SvmAccount {
            lamports,
            data: vec![],
            owner: Address::default(),
            executable: false,
            rent_epoch: 0,
        },
    )
    .unwrap();
}

fn send_raw(
    rpc: &SvmRpc,
    fee_payer: &Keypair,
    extra_signers: &[&Keypair],
    ixs: &[Instruction],
    cu_limit: u32,
    heap: Option<u32>,
) -> Result<litesvm::types::TransactionMetadata, litesvm::types::FailedTransactionMetadata> {
    let bh = rpc.get_latest_blockhash().unwrap();
    let mut cfg = v1::TransactionConfig::empty()
        .with_priority_fee(0)
        .with_compute_unit_limit(cu_limit)
        .with_loaded_accounts_data_size_limit(LOADED_DATA_LIMIT);
    if let Some(h) = heap {
        cfg = cfg.with_heap_size(h);
    }
    let msg = VersionedMessage::V1(
        v1::Message::try_compile_with_config(&fee_payer.pubkey(), ixs, bh.hash, cfg).unwrap(),
    );
    let mut signers = vec![fee_payer];
    signers.extend_from_slice(extra_signers);
    let tx = VersionedTransaction::try_new(msg, &signers).unwrap();
    rpc.svm.lock().unwrap().send_transaction(tx)
}

fn system_transfer(from: &Address, to: &Address, lamports: u64) -> Instruction {
    let mut d = Vec::with_capacity(12);
    d.extend_from_slice(&2u32.to_le_bytes());
    d.extend_from_slice(&lamports.to_le_bytes());
    Instruction {
        program_id: ix::SYSTEM_PROGRAM,
        accounts: vec![AccountMeta::new(*from, true), AccountMeta::new(*to, false)],
        data: d,
    }
}

fn custom_err(f: &litesvm::types::FailedTransactionMetadata) -> Option<u32> {
    match &f.err {
        solana_transaction_error::TransactionError::InstructionError(
            _,
            solana_instruction::error::InstructionError::Custom(c),
        ) => Some(*c),
        _ => None,
    }
}

// ============================================================================
// DEFECT REPRODUCERS
// ============================================================================

/// Regression test for B1: `solmath-stark-example-caller` requires an authorized signer on
/// `record`: an unrelated signer (Bob) cannot overwrite Alice's `record`, passing Alice
/// as a non-signer is rejected, Alice can delegate single-use authority to a session key
/// via `DELEGATE`, and the delegation is cleared after one delegated `CHECK`.
#[test]
fn review_b_finding_example_caller_unauthenticated_record_overwrite() {
    let alice = kp(101);
    let bob = kp(102);
    let session = kp(112);
    let rpc = SvmRpc::new(&alice);
    fund(&rpc, bob.pubkey(), 50_000_000_000);
    fund(&rpc, session.pubkey(), 50_000_000_000);
    let ca = fast_client(&rpc, &alice);
    let cb = fast_client(&rpc, &bob);

    let case_a = fib_a();
    let case_b = fib_b();
    let air = ca.register_air(&case_a.air).expect("register fib");
    let proof_a = ca.upload_proof(&case_a.proof).expect("alice upload");
    let verdict_a = ca.verify(&air.id, &proof_a, &case_a.public).expect("alice verify");

    let alice_record = ix::with_seed(&alice.pubkey(), ix::RECORD_SEED, &ca.programs.caller);
    let rec_before = rpc.get_account(&alice_record).unwrap().unwrap();
    assert_eq!(rec_before.data.len(), ix::RECORD_BYTES);
    assert_eq!(&rec_before.data[33..65], &verdict_a.public_hash);
    assert_eq!(u64::from_le_bytes(rec_before.data[65..73].try_into().unwrap()), 1);

    // 1. Bob stages his own valid proof and invokes example-caller targeting Alice's record
    //    with Bob as authority signer: must be rejected and leave Alice's record unchanged.
    let proof_b = cb.upload_proof(&case_b.proof).expect("bob upload");
    let bob_ix = ix::caller_check(
        &cb.programs,
        &air.id,
        &air.address,
        &proof_b.address,
        &alice_record,
        &bob.pubkey(),
        PublicSource::Inline(&case_b.public),
    );
    let res = send_raw(
        &rpc,
        &bob,
        &[],
        &[bob_ix],
        verify_compute_limit(air.verify_ceiling),
        Some(HEAP_BYTES),
    );
    assert!(res.is_err(), "unauthenticated overwrite of Alice's record by Bob must fail");

    // 2. Bob passes Alice as non-signer authority: must also fail.
    let mut non_signer_ix = ix::caller_check(
        &cb.programs,
        &air.id,
        &air.address,
        &proof_b.address,
        &alice_record,
        &alice.pubkey(),
        PublicSource::Inline(&case_b.public),
    );
    non_signer_ix.accounts[4] = AccountMeta::new_readonly(alice.pubkey(), false);
    assert!(
        send_raw(&rpc, &bob, &[], &[non_signer_ix], verify_compute_limit(air.verify_ceiling), Some(HEAP_BYTES)).is_err(),
        "non-signer authority must fail"
    );

    // 3. Bob cannot call DELEGATE on Alice's record.
    let bob_del = ix::caller_delegate(&cb.programs, &alice_record, &bob.pubkey(), &bob.pubkey());
    assert!(
        send_raw(&rpc, &bob, &[], &[bob_del], SMALL_COMPUTE_UNITS, None).is_err(),
        "Bob cannot delegate Alice's record"
    );

    let rec_after = rpc.get_account(&alice_record).unwrap().unwrap();
    assert_eq!(&rec_after.data[33..65], &verdict_a.public_hash, "Alice's record public_hash must be unchanged");
    assert_eq!(
        u64::from_le_bytes(rec_after.data[65..73].try_into().unwrap()),
        1,
        "Alice's record counter must remain 1"
    );

    // 4. Alice delegates single-use write permission to `session`; `session` succeeds once
    //    and delegation is cleared automatically so a second attempt fails.
    let del_ix = ix::caller_delegate(&ca.programs, &alice_record, &alice.pubkey(), &session.pubkey());
    send_raw(&rpc, &alice, &[], &[del_ix], SMALL_COMPUTE_UNITS, None).expect("alice delegate");
    let sess_ix = ix::caller_check(
        &ca.programs,
        &air.id,
        &air.address,
        &proof_b.address,
        &alice_record,
        &session.pubkey(),
        PublicSource::Inline(&case_b.public),
    );
    send_raw(
        &rpc,
        &session,
        &[],
        &[sess_ix.clone()],
        verify_compute_limit(air.verify_ceiling),
        Some(HEAP_BYTES),
    )
    .expect("authorized delegate check must succeed once");
    let rec_del = rpc.get_account(&alice_record).unwrap().unwrap();
    assert_eq!(&rec_del.data[33..65], &sha(&[&case_b.public]));
    assert_eq!(u64::from_le_bytes(rec_del.data[65..73].try_into().unwrap()), 2);
    assert_eq!(&rec_del.data[73..105], &[0u8; 32], "delegation must be cleared after single use");
    assert!(
        send_raw(&rpc, &session, &[], &[sess_ix], verify_compute_limit(air.verify_ceiling), Some(HEAP_BYTES)).is_err(),
        "reused single-use delegate must fail"
    );
}

/// Regression test for B3: `REGISTER_AIR` refuses any description whose public-input buffer
/// exceeds `MAX_PUBLIC_INPUT_BYTES` (10,239 bytes = 10,240 CPI limit - 1 tag byte), accepts
/// one at the boundary (10,236 bytes), and passing a 40,000-byte `SOURCE_ACCOUNT` to
/// `example-caller` fails cleanly with `solmath_stark_cpi::Error::PublicInputTooLarge` instead
/// of exhausting its 32 KiB heap.
#[test]
fn review_b_finding_registered_air_large_public_unverifiable() {
    let payer = kp(103);
    let rpc = SvmRpc::new(&payer);
    let c = fast_client(&rpc, &payer);

    // 1. 3 base inputs (12 B) + 520 unused PUB_EXT inputs (10,400 B) = 10,412 B > 10,239 B.
    let mut d_over = fib_air(10, 13, 21, true);
    d_over.pub_types.extend(std::iter::repeat(PUB_EXT).take(520));
    let desc_over = encode(&d_over);
    assert_eq!(
        solmath_stark_air::register(&desc_over).unwrap_err(),
        solmath_stark_air::Error::PublicTypes
    );

    // On-chain REGISTER_AIR must refuse `desc_over` (even bypassing client precheck).
    let stage_over = c.stage('d', &desc_over).expect("stage over-limit description");
    let over_id = sha(&[&desc_over]);
    let (over_air_addr, _) = ix::air_address(&c.programs.verifier, &over_id);
    let reg_over = ix::register_air(&c.programs, &payer.pubkey(), &over_air_addr, &stage_over.address);
    let reg_err = send_raw(&rpc, &payer, &[], &[reg_over], 1_400_000, Some(HEAP_BYTES))
        .expect_err("REGISTER_AIR must refuse 10,412-byte public-input AIR");
    assert_eq!(
        custom_err(&reg_err),
        Some(layout::ERR_REGISTER_BASE + solmath_stark_air::Error::PublicTypes as u32)
    );
    assert!(rpc.get_account(&over_air_addr).unwrap().is_none(), "no AIR account created on refusal");

    // 2. Boundary: 3 base inputs (12 B) + 511 PUB_EXT (10,220 B) + 1 PUB_BASE? (no: ext must be last).
    //    3 base inputs (12 B) + 511 PUB_EXT = 10,232 B <= 10,239 B;
    //    4 base inputs (16 B) + 511 PUB_EXT = 10,236 B <= 10,239 B (max achievable 4-byte multiple);
    //    5 base inputs (20 B) + 511 PUB_EXT = 10,240 B > 10,239 B (must be refused).
    let mut d_max = fib_air(10, 13, 21, true);
    d_max.pub_types.push(PUB_BASE); // 4 base = 16 B
    d_max.pub_types.extend(std::iter::repeat(PUB_EXT).take(511)); // + 10,220 B = 10,236 B
    assert!(solmath_stark_air::register(&encode(&d_max)).is_ok(), "10,236-byte public buffer must register");

    let mut d_just_over = fib_air(10, 13, 21, true);
    d_just_over.pub_types.extend([PUB_BASE, PUB_BASE]); // 5 base = 20 B
    d_just_over.pub_types.extend(std::iter::repeat(PUB_EXT).take(511)); // + 10,220 B = 10,240 B
    assert_eq!(
        solmath_stark_air::register(&encode(&d_just_over)).unwrap_err(),
        solmath_stark_air::Error::PublicTypes,
        "10,240-byte public buffer must be refused"
    );

    // 3. Passing a 40,000-byte SOURCE_ACCOUNT to example-caller against a registered AIR
    //    must fail cleanly with `solmath_stark_cpi::Error::PublicInputTooLarge` (not OOM).
    let case_a = fib_a();
    let air = c.register_air(&case_a.air).expect("register valid fib");
    let proof_acc = c.upload_proof(&case_a.proof).expect("upload fib proof");
    let record = ix::with_seed(&payer.pubkey(), ix::RECORD_SEED, &c.programs.caller);
    let rec_rent = rpc.get_minimum_balance_for_rent_exemption(ix::RECORD_BYTES).unwrap();
    let create_rec = ix::create_with_seed(
        &payer.pubkey(),
        ix::RECORD_SEED,
        rec_rent,
        ix::RECORD_BYTES as u64,
        &c.programs.caller,
    );
    send_raw(&rpc, &payer, &[], &[create_rec], SMALL_COMPUTE_UNITS, None).unwrap();

    let big_pub = vec![0u8; 40_000];
    let big_pub_addr = Address::new_from_array(sha(&[b"big-pub"]));
    {
        let mut svm = rpc.svm.lock().unwrap();
        let rent = svm.minimum_balance_for_rent_exemption(big_pub.len());
        svm.set_account(
            big_pub_addr,
            SvmAccount {
                lamports: rent,
                data: big_pub,
                owner: c.programs.upload,
                executable: false,
                rent_epoch: 0,
            },
        )
        .unwrap();
    }
    let oom_ix = ix::caller_check(
        &c.programs,
        &air.id,
        &air.address,
        &proof_acc.address,
        &record,
        &payer.pubkey(),
        PublicSource::Account(big_pub_addr),
    );
    let clean_fail = send_raw(
        &rpc,
        &payer,
        &[],
        &[oom_ix],
        verify_compute_limit(air.verify_ceiling),
        Some(HEAP_BYTES),
    )
    .expect_err("40 KB SOURCE_ACCOUNT must fail cleanly in example-caller");
    assert_eq!(
        custom_err(&clean_fail),
        Some(solmath_stark_cpi::Error::PublicInputTooLarge.code()),
        "expected PublicInputTooLarge instead of OOM: err={:?} logs={:?}",
        clean_fail.err,
        clean_fail.meta.logs
    );
}

// ============================================================================
// SOUNDNESS & ACCOUNT-VALIDATION VERIFICATION TESTS
// ============================================================================

/// Verifies account validation, PDA/bump checks, account-type confusion, pre-funded PDA
/// handling, re-initialisation idempotency, and zero-length / no-heap rejection in
/// `solmath-stark-verifier`.
#[test]
fn review_b_verifier_account_validation_and_confusion() {
    let payer = kp(104);
    let rpc = SvmRpc::new(&payer);
    let c = fast_client(&rpc, &payer);
    let p = c.programs;
    let case = fib_a();
    let desc_stage = c.stage('d', &case.air).unwrap();
    let air_id = sha(&[&case.air]);
    let (air_pda, _bump) = ix::air_address(&p.verifier, &air_id);

    // 1. Pre-fund the AIR PDA before registration (griefing/front-run attempt with rent-exempt 0-byte balance < AIR rent).
    let pre_fund = rpc.get_minimum_balance_for_rent_exemption(0).unwrap();
    send_raw(&rpc, &payer, &[], &[system_transfer(&payer.pubkey(), &air_pda, pre_fund)], SMALL_COMPUTE_UNITS, None).unwrap();
    assert_eq!(rpc.balance(&air_pda), pre_fund);

    // 2. Malformed REGISTER_AIR account checks before registration.
    // 2a. Non-writable air account.
    let bad_ro_air = Instruction {
        program_id: p.verifier,
        accounts: vec![
            AccountMeta::new(payer.pubkey(), true),
            AccountMeta::new_readonly(air_pda, false),
            AccountMeta::new_readonly(desc_stage.address, false),
            AccountMeta::new_readonly(ix::SYSTEM_PROGRAM, false),
        ],
        data: vec![layout::TAG_REGISTER_AIR],
    };
    assert!(send_raw(&rpc, &payer, &[], &[bad_ro_air], 200_000, Some(HEAP_BYTES)).is_err());

    // 2b. air == desc (same account in two roles).
    let bad_alias = ix::register_air(&p, &payer.pubkey(), &air_pda, &air_pda);
    assert!(send_raw(&rpc, &payer, &[], &[bad_alias], 200_000, Some(HEAP_BYTES)).is_err());

    // 2c. air == payer.
    let bad_payer_alias = ix::register_air(&p, &payer.pubkey(), &payer.pubkey(), &desc_stage.address);
    assert!(send_raw(&rpc, &payer, &[], &[bad_payer_alias], 200_000, Some(HEAP_BYTES)).is_err());

    // 2d. Wrong system program.
    let bad_sys = Instruction {
        program_id: p.verifier,
        accounts: vec![
            AccountMeta::new(payer.pubkey(), true),
            AccountMeta::new(air_pda, false),
            AccountMeta::new_readonly(desc_stage.address, false),
            AccountMeta::new_readonly(p.upload, false),
        ],
        data: vec![layout::TAG_REGISTER_AIR],
    };
    assert!(send_raw(&rpc, &payer, &[], &[bad_sys], 200_000, Some(HEAP_BYTES)).is_err());

    // 2e. Extra trailing data byte on REGISTER_AIR.
    let mut bad_tag = ix::register_air(&p, &payer.pubkey(), &air_pda, &desc_stage.address);
    bad_tag.data.push(0);
    assert!(send_raw(&rpc, &payer, &[], &[bad_tag], 200_000, Some(HEAP_BYTES)).is_err());

    // 2f. Extra 5th account rejected.
    let mut bad_extra = ix::register_air(&p, &payer.pubkey(), &air_pda, &desc_stage.address);
    bad_extra.accounts.push(AccountMeta::new_readonly(p.upload, false));
    assert!(send_raw(&rpc, &payer, &[], &[bad_extra], 200_000, Some(HEAP_BYTES)).is_err());

    // 3. Legitimate registration succeeds despite the 1-lamport pre-funding.
    let reg_ix = ix::register_air(&p, &payer.pubkey(), &air_pda, &desc_stage.address);
    send_raw(&rpc, &payer, &[], &[reg_ix.clone()], 400_000, Some(HEAP_BYTES))
        .expect("pre-funded PDA registers cleanly");
    let registered_acc = rpc.get_account(&air_pda).unwrap().unwrap();
    assert_eq!(read_header(&registered_acc.data).unwrap().state, STATE_REGISTERED);

    // 4. Re-initialisation / overwrite attempts on REGISTERED account.
    // 4a. Same description: idempotent Ok(()), bytes unchanged.
    send_raw(&rpc, &payer, &[], &[reg_ix], 400_000, Some(HEAP_BYTES)).expect("idempotent re-register");
    assert_eq!(rpc.get_account(&air_pda).unwrap().unwrap().data, registered_acc.data);

    // 4b. Different description of the EXACT same length: rejected with AirAddress (0x12).
    let mut other_desc = case.air.clone();
    *other_desc.last_mut().unwrap() ^= 1;
    let other_stage = c.stage('d', &other_desc).unwrap();
    let overwrite_ix = ix::register_air(&p, &payer.pubkey(), &air_pda, &other_stage.address);
    let err = send_raw(&rpc, &payer, &[], &[overwrite_ix], 400_000, Some(HEAP_BYTES)).unwrap_err();
    assert_eq!(custom_err(&err), Some(StarkProgramError::AirAddress as u32));
    assert_eq!(rpc.get_account(&air_pda).unwrap().unwrap().data, registered_acc.data);

    // 4c. Passing a REGISTERED AIR account as the description account (account-type confusion).
    let (fake_pda, _) = ix::air_address(&p.verifier, &sha(&[&registered_acc.data]));
    let confused_reg = ix::register_air(&p, &payer.pubkey(), &fake_pda, &air_pda);
    let err = send_raw(&rpc, &payer, &[], &[confused_reg], 400_000, Some(HEAP_BYTES)).unwrap_err();
    assert_eq!(custom_err(&err), Some(StarkProgramError::DescriptionLength as u32));

    // 5. VERIFY account validation & type confusion.
    let proof = c.upload_proof(&case.proof).unwrap();

    // 5a. Upload buffer containing exact copy of registered AIR bytes (owner = upload, not verifier).
    let forged_air = c.stage('p', &registered_acc.data).unwrap();
    let err = send_raw(
        &rpc,
        &payer,
        &[],
        &[ix::verify(&p, &forged_air.address, &proof.address, &case.public)],
        700_000,
        Some(HEAP_BYTES),
    )
    .unwrap_err();
    assert_eq!(custom_err(&err), Some(StarkProgramError::AirOwner as u32));

    // 5b. Zero-length proof account -> Parse (0x200).
    let empty_proof = Address::new_from_array(sha(&[b"empty-proof"]));
    fund(&rpc, empty_proof, 1_000_000);
    let err = send_raw(
        &rpc,
        &payer,
        &[],
        &[ix::verify(&p, &air_pda, &empty_proof, &case.public)],
        700_000,
        Some(HEAP_BYTES),
    )
    .unwrap_err();
    assert_eq!(custom_err(&err), Some(layout::ERR_VERIFY_BASE));

    // 5c. Same account in both roles (air == proof) -> rejected (Parse 0x200).
    let err = send_raw(
        &rpc,
        &payer,
        &[],
        &[ix::verify(&p, &air_pda, &air_pda, &case.public)],
        700_000,
        Some(HEAP_BYTES),
    )
    .unwrap_err();
    assert_eq!(custom_err(&err), Some(layout::ERR_VERIFY_BASE));

    // 5d. Extra 3rd account on VERIFY -> rejected.
    let mut bad_verify_accts = ix::verify(&p, &air_pda, &proof.address, &case.public);
    bad_verify_accts.accounts.push(AccountMeta::new_readonly(p.upload, false));
    assert!(send_raw(&rpc, &payer, &[], &[bad_verify_accts], 700_000, Some(HEAP_BYTES)).is_err());

    // 5e. VERIFY without 256 KiB heap request fails cleanly (AccessViolation).
    assert!(send_raw(
        &rpc,
        &payer,
        &[],
        &[ix::verify(&p, &air_pda, &proof.address, &case.public)],
        700_000,
        None,
    )
    .is_err());

    // 5f. Multi-instruction registration interrupted at ALLOCATING cannot be verified,
    //     and a full 2-instruction registration batch still finishes it cleanly.
    let pad = fib_padded();
    let pad_desc = c.stage('d', &pad.air).unwrap();
    let pad_id = sha(&[&pad.air]);
    let (pad_pda, _) = ix::air_address(&p.verifier, &pad_id);
    let pad_ix = ix::register_air(&p, &payer.pubkey(), &pad_pda, &pad_desc.address);
    send_raw(&rpc, &payer, &[], &[pad_ix.clone()], 400_000, Some(HEAP_BYTES)).expect("step 1 allocating");
    let alloc_acc = rpc.get_account(&pad_pda).unwrap().unwrap();
    assert_eq!(read_header(&alloc_acc.data).unwrap().state, STATE_ALLOCATING);
    assert_eq!(alloc_acc.data.len(), GROWTH_PER_INSTRUCTION);
    let pad_proof = c.upload_proof(&pad.proof).unwrap();
    let err = send_raw(
        &rpc,
        &payer,
        &[],
        &[ix::verify(&p, &pad_pda, &pad_proof.address, &pad.public)],
        700_000,
        Some(HEAP_BYTES),
    )
    .unwrap_err();
    assert_eq!(custom_err(&err), Some(StarkProgramError::NotRegistered as u32));

    // A full 2-instruction batch sent after front-run step 1 still succeeds (step 2 finalises, step 3 is idempotent).
    send_raw(&rpc, &payer, &[], &[pad_ix.clone(), pad_ix], 600_000, Some(HEAP_BYTES))
        .expect("full batch finishes partially allocated AIR");
    assert_eq!(read_header(&rpc.get_account(&pad_pda).unwrap().unwrap().data).unwrap().state, STATE_REGISTERED);

    // 5g. Non-canonical bump / wrong address owned by verifier rejected with AirAddress (0x12).
    let wrong_addr = Address::new_from_array(sha(&[b"non-pda-verifier-owned"]));
    let mut forged_bytes = registered_acc.data.clone();
    forged_bytes[OFF_BUMP] = forged_bytes[OFF_BUMP].wrapping_sub(1);
    {
        let mut svm = rpc.svm.lock().unwrap();
        let rent = svm.minimum_balance_for_rent_exemption(forged_bytes.len());
        svm.set_account(
            wrong_addr,
            SvmAccount {
                lamports: rent,
                data: forged_bytes,
                owner: p.verifier,
                executable: false,
                rent_epoch: 0,
            },
        )
        .unwrap();
    }
    let err = send_raw(
        &rpc,
        &payer,
        &[],
        &[ix::verify(&p, &wrong_addr, &proof.address, &case.public)],
        700_000,
        Some(HEAP_BYTES),
    )
    .unwrap_err();
    assert_eq!(custom_err(&err), Some(StarkProgramError::AirAddress as u32));

    // 5h. Unknown state byte owned by verifier rejected with NotRegistered (0x14).
    let mut bad_state = registered_acc.data.clone();
    bad_state[OFF_STATE] = 99;
    {
        let mut svm = rpc.svm.lock().unwrap();
        let rent = svm.minimum_balance_for_rent_exemption(bad_state.len());
        svm.set_account(
            wrong_addr,
            SvmAccount {
                lamports: rent,
                data: bad_state,
                owner: p.verifier,
                executable: false,
                rent_epoch: 0,
            },
        )
        .unwrap();
    }
    let err = send_raw(
        &rpc,
        &payer,
        &[],
        &[ix::verify(&p, &wrong_addr, &proof.address, &case.public)],
        700_000,
        Some(HEAP_BYTES),
    )
    .unwrap_err();
    assert_eq!(custom_err(&err), Some(StarkProgramError::NotRegistered as u32));
}

/// Verifies CPI return-data authentication: stale genuine verifier return data from an
/// earlier instruction in the same transaction cannot spoof a subsequent CPI call,
/// wrong verifier program is rejected, wrong AIR id is rejected with `WrongAir`, and
/// `record == extra` aliasing in `example-caller` fails cleanly.
#[test]
fn review_b_cpi_return_data_and_aliasing() {
    let payer = kp(105);
    let rpc = SvmRpc::new(&payer);
    let c = fast_client(&rpc, &payer);
    let p = c.programs;

    let ca = fib_a();
    let cb = fib_alt_air();
    let air_a = c.register_air(&ca.air).unwrap();
    let air_b = c.register_air(&cb.air).unwrap();
    let proof_a = c.upload_proof(&ca.proof).unwrap();
    let proof_b = c.upload_proof(&cb.proof).unwrap();

    // Create record account.
    let record = ix::with_seed(&payer.pubkey(), ix::RECORD_SEED, &p.caller);
    let rec_rent = rpc.get_minimum_balance_for_rent_exemption(ix::RECORD_BYTES).unwrap();
    send_raw(
        &rpc,
        &payer,
        &[],
        &[ix::create_with_seed(&payer.pubkey(), ix::RECORD_SEED, rec_rent, ix::RECORD_BYTES as u64, &p.caller)],
        SMALL_COMPUTE_UNITS,
        None,
    )
    .unwrap();

    // 1. Stale genuine return data attack in ONE transaction:
    //    ix0 = genuine VERIFY for (air_a, proof_a, ca.public) -> sets genuine ASTKRES1 return data.
    //    ix1 = example-caller CHECK for (air_a, empty_proof, ca.public) -> MUST NOT accept stale return data.
    let empty_proof = Address::new_from_array(sha(&[b"empty-cpi-proof"]));
    fund(&rpc, empty_proof, 1_000_000);
    let ix0 = ix::verify(&p, &air_a.address, &proof_a.address, &ca.public);
    let ix1_bad_proof = ix::caller_check(
        &p,
        &air_a.id,
        &air_a.address,
        &empty_proof,
        &record,
        &payer.pubkey(),
        PublicSource::Inline(&ca.public),
    );
    let err = send_raw(&rpc, &payer, &[], &[ix0.clone(), ix1_bad_proof], 1_400_000, Some(HEAP_BYTES)).unwrap_err();
    assert_eq!(custom_err(&err), Some(layout::ERR_VERIFY_BASE));
    assert_eq!(rpc.get_account(&record).unwrap().unwrap().data[0], 0);

    // 2. Stale genuine return data + wrong verifier program (upload program substituted for verifier).
    let mut ix1_wrong_verifier = ix::caller_check(
        &p,
        &air_a.id,
        &air_a.address,
        &proof_a.address,
        &record,
        &payer.pubkey(),
        PublicSource::Inline(&ca.public),
    );
    ix1_wrong_verifier.accounts[0] = AccountMeta::new_readonly(p.upload, false);
    assert!(send_raw(&rpc, &payer, &[], &[ix0, ix1_wrong_verifier], 1_400_000, Some(HEAP_BYTES)).is_err());
    assert_eq!(rpc.get_account(&record).unwrap().unwrap().data[0], 0);

    // 3. Valid proof for AIR_B, but caller expects AIR_A -> VERIFY succeeds for AIR_B,
    //    then `check_return_data_with_id` rejects with `solmath_stark_cpi::Error::WrongAir`.
    let ix_wrong_air = ix::caller_check(
        &p,
        &air_a.id,
        &air_b.address,
        &proof_b.address,
        &record,
        &payer.pubkey(),
        PublicSource::Inline(&cb.public),
    );
    let err = send_raw(
        &rpc,
        &payer,
        &[],
        &[ix_wrong_air],
        verify_compute_limit(air_b.verify_ceiling),
        Some(HEAP_BYTES),
    )
    .unwrap_err();
    assert_eq!(custom_err(&err), Some(solmath_stark_cpi::Error::WrongAir.code()));
    assert_eq!(rpc.get_account(&record).unwrap().unwrap().data[0], 0);

    // 4. Same account in two roles (`record == extra` in SOURCE_ACCOUNT) fails cleanly (aliasing check).
    let ix_alias = ix::caller_check(
        &p,
        &air_a.id,
        &air_a.address,
        &proof_a.address,
        &record,
        &payer.pubkey(),
        PublicSource::Account(record),
    );
    assert!(send_raw(
        &rpc,
        &payer,
        &[],
        &[ix_alias],
        verify_compute_limit(air_a.verify_ceiling),
        Some(HEAP_BYTES),
    )
    .is_err());
}

/// Verifies `aspis-upload` edge cases in LiteSVM: out-of-order and overlapping writes,
/// `offset + len` overflow, post-upload mutation (no finalisation lock), third-party
/// interference rejection, close-and-revive in one transaction, and leaked session-key
/// capabilities.
#[test]
fn review_b_upload_edge_cases_close_revive_and_session_key() {
    let session = kp(106);
    let attacker = kp(107);
    let rpc = SvmRpc::new(&session);
    fund(&rpc, attacker.pubkey(), 10_000_000_000);
    let p = Programs::devnet();

    let seed = "p0123456789a";
    let buf_len = 64usize;
    let buf_addr = ix::with_seed(&session.pubkey(), seed, &p.upload);
    let rent = rpc.get_minimum_balance_for_rent_exemption(buf_len).unwrap();
    send_raw(
        &rpc,
        &session,
        &[],
        &[ix::create_with_seed(&session.pubkey(), seed, rent, buf_len as u64, &p.upload)],
        SMALL_COMPUTE_UNITS,
        None,
    )
    .unwrap();

    // 1. Out-of-order and overlapping writes succeed deterministically.
    send_raw(
        &rpc,
        &session,
        &[],
        &[
            ix::upload_write(&p, &session.pubkey(), seed, 32, &[0xbb; 32]),
            ix::upload_write(&p, &session.pubkey(), seed, 0, &[0xaa; 40]),
        ],
        20_000,
        None,
    )
    .unwrap();
    let data = rpc.get_account(&buf_addr).unwrap().unwrap().data;
    assert_eq!(&data[..40], &[0xaa; 40]);
    assert_eq!(&data[40..], &[0xbb; 24]);

    // 2. Out-of-range write and `u32::MAX + len` overflow rejected; buffer unchanged.
    for (off, bytes) in [
        (64u32, vec![1u8]),
        (63, vec![1u8, 2]),
        (u32::MAX, vec![1u8]),
        (u32::MAX - 2, vec![1u8; 4]),
    ] {
        assert!(send_raw(
            &rpc,
            &session,
            &[],
            &[ix::upload_write(&p, &session.pubkey(), seed, off, &bytes)],
            SMALL_COMPUTE_UNITS,
            None,
        )
        .is_err());
    }
    assert_eq!(rpc.get_account(&buf_addr).unwrap().unwrap().data, data);

    // 3. Third-party interference: attacker cannot WRITE or CLOSE session's buffer.
    let mut bad_write = ix::upload_write(&p, &session.pubkey(), seed, 0, &[0xff; 4]);
    bad_write.accounts[1] = AccountMeta::new_readonly(attacker.pubkey(), true);
    assert!(send_raw(&rpc, &attacker, &[], &[bad_write], SMALL_COMPUTE_UNITS, None).is_err());

    let mut bad_close = ix::upload_close(&p, &session.pubkey(), seed);
    bad_close.accounts[1] = AccountMeta::new(attacker.pubkey(), true);
    assert!(send_raw(&rpc, &attacker, &[], &[bad_close], SMALL_COMPUTE_UNITS, None).is_err());

    // 4. Close-and-revive in ONE transaction:
    //    ix0 = CLOSE(buf, session) -> zeroes, shrinks to 0, assigns to system program, refunds rent to session.
    //    ix1 = transfer(attacker -> buf, rent_0) -> revives lamports at `buf` within same tx.
    //    ix2 = WRITE(buf, session, 0, [0x99]) -> MUST fail owner check (`IncorrectProgramId`).
    let revive_lamports = rpc.get_minimum_balance_for_rent_exemption(0).unwrap();
    let close_ix = ix::upload_close(&p, &session.pubkey(), seed);
    let revive_ix = system_transfer(&attacker.pubkey(), &buf_addr, revive_lamports);
    let write_after = ix::upload_write(&p, &session.pubkey(), seed, 0, &[0x99]);
    assert!(send_raw(&rpc, &session, &[&attacker], &[close_ix.clone(), revive_ix.clone(), write_after], 40_000, None).is_err());

    // Close + revive alone succeeds, leaving `buf` owned by system program with 0 data bytes,
    // and refunds all staging rent exclusively to `session`.
    let session_before = rpc.balance(&session.pubkey());
    send_raw(&rpc, &session, &[&attacker], &[close_ix, revive_ix], 40_000, None).unwrap();
    let revived = rpc.get_account(&buf_addr).unwrap().unwrap();
    assert_eq!(revived.owner, ix::SYSTEM_PROGRAM);
    assert!(revived.data.is_empty());
    assert_eq!(revived.lamports, revive_lamports);
    // Session paid the tx base fee (2 signers = 10,000) and received `rent` back.
    assert_eq!(rpc.balance(&session.pubkey()), session_before + rent - 10_000);

    // 5. Leaked session key: anyone holding `session`'s private key can overwrite a staged buffer
    //    (no finalisation lock), close it, and sweep refunded rent + remaining SOL to an attacker.
    let seed2 = "p0123456789b";
    let buf2 = ix::with_seed(&session.pubkey(), seed2, &p.upload);
    let rent2 = rpc.get_minimum_balance_for_rent_exemption(128).unwrap();
    send_raw(
        &rpc,
        &session,
        &[],
        &[
            ix::create_with_seed(&session.pubkey(), seed2, rent2, 128, &p.upload),
            ix::upload_write(&p, &session.pubkey(), seed2, 0, &[0x11; 128]),
        ],
        30_000,
        None,
    )
    .unwrap();
    // Holder of leaked session key overwrites after upload, closes, and sweeps balance to attacker.
    let attacker_before = rpc.balance(&attacker.pubkey());
    let sess_bal = rpc.balance(&session.pubkey());
    let drain_amt = sess_bal + rent2 - 5_000;
    send_raw(
        &rpc,
        &session,
        &[],
        &[
            ix::upload_write(&p, &session.pubkey(), seed2, 0, &[0x22; 128]),
            ix::upload_close(&p, &session.pubkey(), seed2),
            system_transfer(&session.pubkey(), &attacker.pubkey(), drain_amt),
        ],
        40_000,
        None,
    )
    .unwrap();
    assert_eq!(rpc.balance(&session.pubkey()), 0);
    assert_eq!(rpc.balance(&attacker.pubkey()), attacker_before + drain_amt);
    assert!(rpc.get_account(&buf2).unwrap().is_none());
}
