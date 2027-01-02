//! The client against LiteSVM with the production verifier, the devnet example caller
//! and the staging program, all deployed at the devnet program ids.
//!
//! Proofs are made in-process by the prover (`AirRandomness::Seed`, fixed seeds) for
//! the Fibonacci AIR at `n = 10` and `n = 12` and the Poseidon2 chain at `n = 10`
//! (`b = 13`, 21 queries).

mod common;

use solmath_stark_air::builder::encode;
use solmath_stark_client::*;
use solmath_stark_prover::air::{prove_air, AirRandomness};
use solmath_stark_prover::demo::{chain_air_tight, chain_trace, fib_air, fib_trace, pub_bytes};
use solmath_stark_prover::Sha256 as ProverSha;
use common::SvmRpc;
use solana_signer::Signer;
use std::sync::OnceLock;
use std::time::Duration;

struct Case {
    air: Vec<u8>,
    public: Vec<u8>,
    proof: Vec<u8>,
}

fn prove(air: Vec<u8>, base: Vec<Vec<u32>>, public: Vec<u8>, seed: u8) -> Case {
    let (proof, _) = prove_air(&air, &[&public], &base, &[], &AirRandomness::Seed([seed; 32]), false, ProverSha).expect("honest proof");
    verify_locally(&air, &public, &proof).expect("accepted locally");
    Case { air, public, proof }
}

fn fib(n: u8) -> &'static Case {
    static C10: OnceLock<Case> = OnceLock::new();
    static C12: OnceLock<Case> = OnceLock::new();
    let cell = if n == 10 { &C10 } else { &C12 };
    cell.get_or_init(|| {
        let (base, pv) = fib_trace(n as u32, 2, 3);
        prove(encode(&fib_air(n, 13, 21, true)), base, pub_bytes(&pv), n)
    })
}

fn chain() -> &'static Case {
    static C: OnceLock<Case> = OnceLock::new();
    C.get_or_init(|| {
        let init: [u32; 24] = core::array::from_fn(|i| 1000 + 17 * i as u32);
        let (base, pv) = chain_trace(10, init);
        prove(encode(&chain_air_tight(10, 13, 21, true)), base, pub_bytes(&pv), 77)
    })
}

/// A Fibonacci description padded with unused constants past one instruction's account
/// growth (10,176 bytes), so that registration needs two `REGISTER_AIR` instructions.
fn fib_padded() -> &'static Case {
    static C: OnceLock<Case> = OnceLock::new();
    C.get_or_init(|| {
        let mut d = fib_air(10, 13, 21, true);
        d.consts = (0..3000u32).map(|i| i.wrapping_mul(2_654_435_761) % 0x7fff_ffff).collect();
        let (base, pv) = fib_trace(10, 2, 3);
        prove(encode(&d), base, pub_bytes(&pv), 5)
    })
}

fn payer(tag: u8) -> Keypair {
    Keypair::new_from_array([tag; 32])
}

fn fast(c: &mut Client<'_, SvmRpc>) {
    c.options.poll_interval = Duration::from_millis(1);
    c.options.resend_interval = Duration::from_millis(5);
}

/// Register, stage, verify, close; checks every transaction size, the record account,
/// the refund and the cost estimate's transaction counts and rent.
fn full_flow(case: &Case, tag: u8) {
    let kp = payer(tag);
    let rpc = SvmRpc::new(&kp);
    let mut c = Client::new(&rpc, &kp);
    fast(&mut c);
    let fees = FeeSchedule::fetch(&rpc, 0).unwrap();
    let est = cost_estimate(&case.air, case.proof.len(), &fees).unwrap();
    let start = rpc.balance(&kp.pubkey());

    let air = c.register_air(&case.air).expect("register");
    assert_eq!(air.transactions.len(), est.register_transactions);
    assert_eq!(air.verify_ceiling, est.verify_ceiling);
    let acc = rpc.get_account(&air.address).unwrap().unwrap();
    assert_eq!(acc.lamports, est.air_rent);
    // Idempotent: the second call sends nothing.
    let before = rpc.executed_count();
    let again = c.register_air(&case.air).expect("register again");
    assert_eq!((again.id, again.address, again.transactions.len()), (air.id, air.address, 0));
    assert_eq!(rpc.executed_count(), before);

    let proof = c.upload_proof(&case.proof).expect("upload");
    let zero_chunks = case.proof.chunks(CHUNK_BYTES).filter(|ch| ch.iter().all(|&b| b == 0)).count();
    assert_eq!(proof.transactions.len(), est.upload_transactions - zero_chunks);
    assert!(proof.transactions.len() <= est.upload_transactions);
    assert_eq!(rpc.get_account(&proof.address).unwrap().unwrap().lamports, est.proof_rent);
    let v = c.verify(&air.id, &proof, &case.public).expect("verify");
    assert_eq!(v.setup.len() + 1, est.verify_transactions);
    let cu = v.compute_units.unwrap();
    assert!(cu <= v.compute_unit_limit as u64, "verify used {cu} of {}", v.compute_unit_limit);
    let record = rpc.get_account(&ix::with_seed(&kp.pubkey(), ix::RECORD_SEED, &c.programs.caller)).unwrap().unwrap();
    assert_eq!(record.lamports, est.record_rent);
    assert_eq!(record.data[0], 1);
    assert_eq!(&record.data[1..33], &air.id);
    assert_eq!(&record.data[33..65], &v.public_hash);
    assert_eq!(u64::from_le_bytes(record.data[65..73].try_into().unwrap()), 1);

    let (refund, _) = c.close_proof(&proof).expect("close");
    assert_eq!(refund, est.proof_rent);
    assert!(rpc.get_account(&proof.address).unwrap().is_none());
    let spent = start - rpc.balance(&kp.pubkey());
    let fees_paid = spent - est.air_rent - est.record_rent;
    let actual_txs = air.transactions.len() + proof.transactions.len() + v.setup.len() + 2;
    assert_eq!(fees_paid, actual_txs as u64 * 5_000, "every transaction paid the base fee once");
    assert_eq!(actual_txs + zero_chunks, est.total_transactions);
    assert!(fees_paid <= est.fees);
    assert!(rpc.max_wire() <= 1_232, "largest transaction {} bytes", rpc.max_wire());
    eprintln!(
        "flow tag={tag}: air {} B, proof {} B, public {} B, register {} txs, upload {} txs ({} chunks), verify CU {cu} (limit {}), verify tx {} B, largest tx {} B, fees {fees_paid}, AIR rent {}, proof rent {}",
        case.air.len(),
        case.proof.len(),
        case.public.len(),
        air.transactions.len(),
        proof.transactions.len(),
        proof.chunks,
        v.compute_unit_limit,
        v.tx_bytes,
        rpc.max_wire(),
        est.air_rent,
        est.proof_rent
    );
}

#[test]
fn flow_fib_n10() {
    full_flow(fib(10), 1);
}

#[test]
fn flow_fib_n12() {
    full_flow(fib(12), 2);
}

#[test]
fn flow_chain_n10() {
    full_flow(chain(), 3);
}

#[test]
fn register_in_two_instructions() {
    let case = fib_padded();
    assert!(case.air.len() > 10_176, "{} bytes", case.air.len());
    let kp = payer(4);
    let rpc = SvmRpc::new(&kp);
    let mut c = Client::new(&rpc, &kp);
    fast(&mut c);
    let air = c.register_air(&case.air).expect("register");
    let acc = rpc.get_account(&air.address).unwrap().unwrap();
    assert_eq!(acc.data.len(), 64 + case.air.len());
    let proof = c.upload_proof(&case.proof).unwrap();
    c.verify(&air.id, &proof, &case.public).expect("verify");
    assert_eq!(c.register_air(&case.air).unwrap().transactions.len(), 0);
    assert!(rpc.max_wire() <= 1_232);
}

#[test]
fn resumed_upload_after_outage() {
    let case = fib(10);
    let kp = payer(5);
    let rpc = SvmRpc::new(&kp);
    let mut c = Client::new(&rpc, &kp);
    fast(&mut c);
    c.options.concurrency = 4;
    let air = c.register_air(&case.air).unwrap();
    let before = rpc.executed_count();
    // The RPC endpoint fails after the account creation and 20 writes.
    rpc.fail_after.store(before + 21, std::sync::atomic::Ordering::SeqCst);
    let err = c.upload_proof(&case.proof).expect_err("upload interrupted");
    assert!(matches!(err, Error::Rpc(_)), "{err}");
    let done = rpc.executed_count() - before;
    assert_eq!(done, 21);
    rpc.fail_after.store(usize::MAX, std::sync::atomic::Ordering::SeqCst);
    let proof = c.upload_proof(&case.proof).expect("resumed upload");
    let chunks = case.proof.len().div_ceil(CHUNK_BYTES);
    let zero_chunks = case.proof.chunks(CHUNK_BYTES).filter(|ch| ch.iter().all(|&b| b == 0)).count();
    // No second account creation; only the chunks the first call did not write.
    assert_eq!(proof.transactions.len(), proof.chunks_written);
    assert_eq!(proof.chunks_written, chunks - zero_chunks - 20);
    c.verify(&air.id, &proof, &case.public).expect("verify after resume");
    eprintln!("resume: {chunks} chunks, 20 written before the outage, {} after", proof.chunks_written);
}

#[test]
fn dropped_transactions_are_resent() {
    let case = fib(10);
    let kp = payer(6);
    let rpc = SvmRpc::new(&kp);
    let mut c = Client::new(&rpc, &kp);
    fast(&mut c);
    rpc.drop_every.store(3, std::sync::atomic::Ordering::SeqCst);
    let air = c.register_air(&case.air).unwrap();
    let proof = c.upload_proof(&case.proof).expect("upload with drops");
    c.verify(&air.id, &proof, &case.public).expect("verify with drops");
    let w = rpc.wires.lock().unwrap();
    let dropped = w.iter().filter(|x| !x.1).count();
    assert!(dropped >= 20, "{dropped} dropped sends");
    eprintln!("drops: {dropped} of {} sends dropped, all re-sent", w.len());
}

#[test]
fn corrupted_chunk_detected_before_verify() {
    let case = fib(10);
    let kp = payer(7);
    let rpc = SvmRpc::new(&kp);
    let mut c = Client::new(&rpc, &kp);
    fast(&mut c);
    let air = c.register_air(&case.air).unwrap();
    let proof = c.upload_proof(&case.proof).unwrap();
    rpc.set_data(&proof.address, |d| d[5 * CHUNK_BYTES + 17] ^= 0x40);
    let before = rpc.executed_count();
    let err = c.verify(&air.id, &proof, &case.public).expect_err("corruption detected");
    assert!(matches!(err, Error::ProofAccountChanged { .. }), "{err}");
    assert_eq!(rpc.executed_count(), before, "nothing sent");
    // Without the client's check the verifier rejects the corrupted proof.
    c.options.check_proof_account = false;
    let err = c.verify(&air.id, &proof, &case.public).expect_err("verifier rejects");
    assert!(matches!(err, Error::Rejected(VerifierError::Proof(_))), "{err}");
    c.options.check_proof_account = true;
    // Uploading again rewrites exactly the corrupted chunk.
    let fixed = c.upload_proof(&case.proof).unwrap();
    assert_eq!(fixed.chunks_written, 1);
    c.verify(&air.id, &fixed, &case.public).expect("verify after repair");
    eprintln!("corruption: detected before sending ({err}); repaired with one write");
}

#[test]
fn wrong_public_input_and_wrong_air_rejected() {
    let (f, ch) = (fib(10), chain());
    let kp = payer(8);
    let rpc = SvmRpc::new(&kp);
    let mut c = Client::new(&rpc, &kp);
    fast(&mut c);
    let fa = c.register_air(&f.air).unwrap();
    let ca = c.register_air(&ch.air).unwrap();
    let proof = c.upload_proof(&f.proof).unwrap();
    let before = rpc.executed_count();
    let mut wrong = f.public.clone();
    wrong[8] ^= 1;
    let e1 = c.verify(&fa.id, &proof, &wrong).expect_err("wrong public input");
    assert!(matches!(e1, Error::Rejected(VerifierError::Proof(_))), "{e1}");
    let e2 = c.verify(&ca.id, &proof, &f.public).expect_err("wrong AIR");
    assert!(matches!(e2, Error::Rejected(_)), "{e2}");
    let e3 = c.verify(&[9; 32], &proof, &f.public).expect_err("unregistered AIR");
    assert!(matches!(e3, Error::NotRegistered { .. }), "{e3}");
    // The record account creation is the only transaction sent (simulation caught the rest).
    assert_eq!(rpc.executed_count() - before, 1);
    // Sent without simulation, the rejection comes from the landed transaction.
    c.options.simulate = false;
    let e4 = c.verify(&fa.id, &proof, &wrong).expect_err("wrong public input, no simulation");
    assert!(matches!(e4, Error::Rejected(VerifierError::Proof(_))), "{e4}");
    c.verify(&fa.id, &proof, &f.public).expect("right inputs");
    eprintln!("rejections: wrong public input: {e1}; wrong AIR: {e2}; unregistered: {e3}");
}

#[test]
fn transaction_sizes() {
    let kp = payer(9);
    let p = Programs::devnet();
    let cfg = TxConfig { compute_unit_limit: WRITE_COMPUTE_UNITS, heap_bytes: None, loaded_accounts_data_size_limit: 1 << 20 };
    let seed = staging_seed('p', b"x");
    assert_eq!(seed.len(), SEED_LEN);
    let w = ix::upload_write(&p, &kp.pubkey(), &seed, 70_000, &[0xa5; CHUNK_BYTES]);
    let n = tx::transaction_size(&kp.pubkey(), &[w], &cfg, 1).unwrap();
    assert!(n <= tx::PACKET_BYTES, "write {n} bytes");
    let headroom = tx::PACKET_BYTES - n;
    let w_fit = ix::upload_write(&p, &kp.pubkey(), &seed, 70_000, &vec![0xa5; CHUNK_BYTES + headroom]);
    assert_eq!(tx::transaction_size(&kp.pubkey(), &[w_fit], &cfg, 1).unwrap(), tx::PACKET_BYTES);
    let w_over = ix::upload_write(&p, &kp.pubkey(), &seed, 70_000, &vec![0xa5; CHUNK_BYTES + headroom + 1]);
    assert!(tx::transaction_size(&kp.pubkey(), &[w_over], &cfg, 1).unwrap() > tx::PACKET_BYTES);
    eprintln!("a full staging write is {n} bytes (priority fee field included, {headroom} bytes headroom to 1,232)");
}

#[test]
fn ids_and_layout_agree() {
    use solmath_stark_verifier::layout as l;
    assert_eq!(l::TAG_VERIFY, solmath_stark_cpi::TAG_VERIFY);
    assert_eq!(l::TAG_REGISTER_AIR, solmath_stark_cpi::TAG_REGISTER_AIR);
    assert_eq!(l::AIR_SEED, solmath_stark_cpi::AIR_SEED);
    assert_eq!(l::RESULT_MAGIC, solmath_stark_cpi::RESULT_MAGIC);
    assert_eq!(l::RESULT_BYTES, solmath_stark_cpi::RESULT_BYTES);
    assert_eq!(l::HEAP_BYTES as u32, solmath_stark_cpi::HEAP_BYTES);
    assert_eq!(l::MAX_VERIFY_CEILING + solmath_stark_cpi::CALLER_ALLOWANCE as u64, 1_400_000);
    assert_eq!(ix::RECORD_BYTES, solmath_stark_example_caller_record());
    let p = Programs::devnet();
    assert_eq!(p.verifier.to_string(), "JYaNbM9tdQzw4bqKbfzGwu943L3FWRNGmGjhduCLn1x");
    assert_eq!(p.caller.to_string(), "5K3Gd8LNFLbBA2jEDhUB79utZPdwXkimE2Sa8375jEK");
    assert_eq!(p.upload.to_string(), "6PYiup2nQ8CoYtRSYwzev4YX2t1n9ZY3wXEC7VYZx7Kk");
}

#[test]
fn direct_verify_instruction_succeeds() {
    let case = fib(10);
    let kp = payer(10);
    let rpc = SvmRpc::new(&kp);
    let mut c = Client::new(&rpc, &kp);
    fast(&mut c);
    let air = c.register_air(&case.air).unwrap();
    let proof = c.upload_proof(&case.proof).unwrap();
    let ix = verify_instruction(&air.id, &proof.address, &case.public);
    let cfg = TxConfig {
        compute_unit_limit: verify_compute_limit(air.verify_ceiling),
        heap_bytes: Some(HEAP_BYTES),
        loaded_accounts_data_size_limit: LOADED_DATA_LIMIT,
    };
    let tx_bytes = tx::transaction_size(&kp.pubkey(), std::slice::from_ref(&ix), &cfg, 1).unwrap();
    assert!(tx_bytes <= tx::PACKET_BYTES, "direct verify tx {tx_bytes} bytes");
    // Build, sign and simulate via the public instruction builder.
    let bh = rpc.get_latest_blockhash().unwrap();
    let mut m_cfg = solana_message::v1::TransactionConfig::empty()
        .with_priority_fee(0)
        .with_compute_unit_limit(cfg.compute_unit_limit)
        .with_heap_size(HEAP_BYTES)
        .with_loaded_accounts_data_size_limit(LOADED_DATA_LIMIT);
    let _ = &mut m_cfg;
    let msg = solana_message::VersionedMessage::V1(
        solana_message::v1::Message::try_compile_with_config(&kp.pubkey(), &[ix], bh.hash, m_cfg).unwrap(),
    );
    let signed = solana_transaction::versioned::VersionedTransaction::try_new(msg, &[&kp]).unwrap();
    let mut wire = signed.message.serialize();
    for s in &signed.signatures {
        wire.extend_from_slice(s.as_ref());
    }
    let sim = rpc.simulate_transaction(&wire).unwrap();
    assert!(sim.err.is_none(), "direct verify failed: {:?}", sim.err);
    let (who, data) = sim.return_data.expect("return data");
    let ph: [u8; 32] = <sha2::Sha256 as sha2::Digest>::digest(&case.public).into();
    solmath_stark_cpi::check_result(&who.to_bytes(), &data, &Programs::devnet().verifier.to_bytes(), &air.id, &ph).expect("return data matches");
    assert_eq!(ix::compute_budget_instructions(cfg.compute_unit_limit, HEAP_BYTES).len(), 2);
}

fn solmath_stark_example_caller_record() -> usize {
    1 + 32 + 32 + 8 + 32
}
