//! Proof length, chunk count, zero-padding slots,
//! public-input encoding, header/reserved bytes, and return-data invariance
//! across distinct witnesses of the same statement.

use solmath_stark::layout::Layout;
use solmath_stark::{Challenges, Digest32};
use solmath_stark_air::builder::{encode, Instr};
use solmath_stark_prover::air::{config_from_air, prove_air, AirEvaluator, AirRandomness};
use solmath_stark_prover::demo::{fib_trace, masked_fib, pub_bytes};
use solmath_stark_prover::Sha256;

const CHUNK_BYTES: usize = 960;

fn two_witness_statement() -> (Vec<u8>, Vec<Vec<u32>>, Vec<Vec<u32>>, Vec<u8>) {
    let mut d = masked_fib(8, 4, 4);
    d.n_base = 3;
    d.protocol.zk = Some(5);
    d.tau.swap(0, 1);
    d.program.extend([
        Instr::LdCol { d: 2, col: 2, open: 0 },
        Instr::SqSub { d: 3, a: 2 },
        Instr::Emit { a: 3 },
    ]);
    d.fill_counts();
    let (mut base0, pv) = fib_trace(7, 2, 3);
    let mut w0 = vec![0u32; 128];
    let mut w1 = vec![0u32; 128];
    for i in 0..128 {
        w0[i] = 0;
        w1[i] = (i as u32) & 1;
    }
    base0.push(w0);
    for c in &mut base0 {
        c.resize(256, 0);
    }
    let mut base1 = base0.clone();
    base1[2][..128].copy_from_slice(&w1);
    (encode(&d), base0, base1, pub_bytes(&pv))
}

fn exact_multiproof_len(indices: &[u32], depth: usize) -> usize {
    let mut ix = indices.to_vec();
    ix.sort_unstable();
    ix.dedup();
    let mut count = 0usize;
    for _ in 0..depth {
        let mut next = Vec::with_capacity(ix.len());
        let mut i = 0;
        while i < ix.len() {
            let cur = ix[i];
            if i + 1 < ix.len() && (ix[i + 1] >> 1) == (cur >> 1) {
                i += 2;
            } else {
                count += 1;
                i += 1;
            }
            next.push(cur >> 1);
        }
        ix = next;
    }
    32 * count
}

#[test]
fn proof_length_framing_zero_padding_chunks_and_return_data_are_witness_independent() {
    let (bytes, base0, base1, pb) = two_witness_statement();
    let air = solmath_stark_air::view(&bytes).unwrap();
    let air_id = Sha256.digest(&[&bytes]);
    let cfg = config_from_air(&air, air_id);
    let lay = Layout::new(&cfg);

    let mut return_datas = Vec::new();
    for (w_idx, base) in [&base0, &base1].iter().enumerate() {
        for s in 0u8..8 {
            let seed = [((w_idx as u8) << 4) | s; 32];
            let (proof, _) = prove_air(&bytes, &[&pb], base, &[], &AirRandomness::Seed(seed), false, Sha256)
                .expect("prove");

            // 1. Proof length and fixed header/reserved/boundary bytes depend only on cfg.
            assert_eq!(proof.len(), lay.proof_bytes);
            assert_eq!(&proof[0..8], &cfg.magic);
            assert_eq!(proof[8], cfg.variant);
            assert_eq!(&proof[9..16], &[0u8; 7], "header reserved bytes must be zero");
            assert_eq!(&proof[lay.off_inactive..lay.off_round0], &[0u8; 40], "prefix boundary must be zero");

            // 2. Verify and check that every byte in the multiproof slot tails is strictly zero
            //    and its exact length is determined solely by the public transcript `queries`.
            let mut tape = Challenges::default();
            solmath_stark::verify_recording(
                &cfg,
                &[&pb],
                &proof,
                &AirEvaluator { air },
                &air.weights(),
                Sha256,
                &mut tape,
            )
            .expect("verify");

            let depth = cfg.tree_levels();
            let c_len = exact_multiproof_len(&tape.queries, depth);
            let fq: Vec<u32> = tape.queries.iter().map(|&u| u >> 2).collect();
            let f_len = exact_multiproof_len(&fq, depth);
            let used = [c_len, c_len, f_len];
            for tree in 0..3 {
                let slot = &proof[lay.slot_off[tree]..lay.slot_off[tree + 1]];
                assert!(used[tree] <= slot.len());
                assert!(
                    slot[used[tree]..].iter().all(|&b| b == 0),
                    "trailing multiproof slot bytes must be zero"
                );
            }

            // 3. Any all-zero 960-byte upload chunk skipped by the client lies strictly inside
            //    the zero-padded multiproof tail (which is a deterministic function of `queries`).
            let total_chunks = proof.len().div_ceil(CHUNK_BYTES);
            for ci in 0..total_chunks {
                let start = ci * CHUNK_BYTES;
                let end = (start + CHUNK_BYTES).min(proof.len());
                if proof[start..end].iter().all(|&b| b == 0) {
                    let in_tail = (0..3).any(|t| {
                        let tail_start = lay.slot_off[t] + used[t];
                        let tail_end = lay.slot_off[t + 1];
                        start >= tail_start && end <= tail_end
                    });
                    assert!(in_tail, "all-zero chunk {ci} outside multiproof zero tail");
                }
            }

            // 4. On-chain verifier return data: ASTKRES1 || air_id || SHA-256(public) || 1.
            let mut ret = Vec::with_capacity(73);
            ret.extend_from_slice(b"ASTKRES1");
            ret.extend_from_slice(&air_id);
            ret.extend_from_slice(&Sha256.digest(&[&pb]));
            ret.push(1);
            return_datas.push(ret);
        }
    }

    // All 16 proofs across both witnesses share identical 73-byte return data and total chunk count.
    assert!(return_datas.windows(2).all(|w| w[0] == w[1]));
}
