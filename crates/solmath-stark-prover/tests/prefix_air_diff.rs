//! Differential tests for `prefix.rs`, `air.rs` seeded/fresh entry points, and `trace.rs`.

use solmath_stark_air::builder::encode;
use solmath_stark_prover::air::{
    prove_air, prove_air_seeded, try_prove_air_fresh, try_prove_air_fresh_typed, AirProveError,
    AirRandomness, FreshProveError, SeedSource, MAX_FRESH_ATTEMPTS,
};
use solmath_stark_prover::demo::{
    chain_air_tight, chain_trace, fib_air, fib_trace, masked_chain, masked_fib, pub_bytes,
};
use solmath_stark_prover::trace::{TraceError, TraceFile};
use solmath_stark_prover::{ProveError, Sha256, F};

fn seed_of(i: u32) -> [u8; 32] {
    let mut s = [0u8; 32];
    s[..4].copy_from_slice(&i.to_le_bytes());
    s
}

struct VecSeedSource {
    items: Vec<Result<[u8; 32], u32>>,
    idx: usize,
}

impl SeedSource<u32> for VecSeedSource {
    fn next_seed(&mut self) -> Result<[u8; 32], u32> {
        let out = self.items[self.idx];
        self.idx += 1;
        out
    }
}

#[test]
fn seeded_and_fresh_typed_match_legacy_exact_bytes_and_errors() {
    // 1. fib_air (zk=true and zk=false)
    for zk in [false, true] {
        let desc = encode(&fib_air(8, 2, 8, zk));
        let (trace, pv) = fib_trace(8, 2, 3);
        let pb = pub_bytes(&pv);
        let seed = [5u8; 32];
        let p_legacy = prove_air(&desc, &[&pb], &trace, &[], &AirRandomness::Seed(seed), false, Sha256)
            .expect("legacy fib")
            .0;
        let p_seeded = prove_air_seeded(&desc, &pb, &trace, &[], &seed, false, Sha256)
            .expect("seeded fib");
        assert_eq!(p_seeded, p_legacy, "fib zk={zk}");

        let mut bad = trace.clone();
        bad[1][23] = (bad[1][23] + 1) % 0x7fff_ffff;
        let e_legacy = prove_air(&desc, &[&pb], &bad, &[], &AirRandomness::Seed(seed), false, Sha256).unwrap_err();
        let e_seeded = prove_air_seeded(&desc, &pb, &bad, &[], &seed, false, Sha256).unwrap_err();
        assert_eq!(e_seeded, e_legacy);
    }

    // 2. chain_air_tight
    {
        let desc = encode(&chain_air_tight(8, 2, 8, true));
        let init: [u32; 24] = core::array::from_fn(|i| 1000 + 17 * i as u32);
        let (trace, pv) = chain_trace(8, init);
        let pb = pub_bytes(&pv);
        let seed = [9u8; 32];
        let p_legacy = prove_air(&desc, &[&pb], &trace, &[], &AirRandomness::Seed(seed), false, Sha256)
            .expect("legacy chain")
            .0;
        let p_seeded = prove_air_seeded(&desc, &pb, &trace, &[], &seed, false, Sha256)
            .expect("seeded chain");
        assert_eq!(p_seeded, p_legacy);
    }

    // 3. masked_fib_prefix + try_prove_air_fresh_typed across all retry/error branches
    {
        let mut d = masked_fib(8, 4, 16);
        d.protocol.query_blocks = 2;
        d.protocol.query_draws = 16;
        let desc = encode(&d);
        let (mut base, pv) = fib_trace(7, 2, 3);
        for col in &mut base {
            col.resize(256, 0);
        }
        let pb = pub_bytes(&pv);

        // Passing seed 0
        let p_legacy = prove_air(&desc, &[&pb], &base, &[], &AirRandomness::Seed(seed_of(0)), false, Sha256)
            .expect("legacy masked fib")
            .0;
        let p_seeded = prove_air_seeded(&desc, &pb, &base, &[], &seed_of(0), false, Sha256)
            .expect("seeded masked fib");
        assert_eq!(p_seeded, p_legacy);

        // Guard failure on seed 8
        assert_eq!(
            prove_air_seeded(&desc, &pb, &base, &[], &seed_of(8), false, Sha256).unwrap_err(),
            AirProveError::Prove(ProveError::Guard),
        );

        // Retry on Guard then succeed on attempt 2
        let seq = vec![Ok(seed_of(8)), Ok(seed_of(0))];
        let mut i1 = 0usize;
        let r_legacy = try_prove_air_fresh(&desc, &[&pb], &base, &[], false, Sha256, || {
            let v = seq[i1];
            i1 += 1;
            v
        })
        .expect("legacy fresh");
        let mut src = VecSeedSource { items: seq, idx: 0 };
        let (p_typed, att_typed) =
            try_prove_air_fresh_typed(&desc, &pb, &base, &[], false, Sha256, &mut src)
                .expect("typed fresh");
        assert_eq!(att_typed, r_legacy.attempts);
        assert_eq!(p_typed, r_legacy.proof);

        // Duplicate seed -> Config
        let mut dup = VecSeedSource {
            items: vec![Ok(seed_of(8)), Ok(seed_of(8))],
            idx: 0,
        };
        assert_eq!(
            try_prove_air_fresh_typed(&desc, &pb, &base, &[], false, Sha256, &mut dup),
            Err(FreshProveError::Prove(AirProveError::Prove(ProveError::Config))),
        );

        // Seed source error -> Seed(77)
        let mut err_src = VecSeedSource {
            items: vec![Ok(seed_of(8)), Err(77)],
            idx: 0,
        };
        assert_eq!(
            try_prove_air_fresh_typed(&desc, &pb, &base, &[], false, Sha256, &mut err_src),
            Err(FreshProveError::Seed(77)),
        );

        // 8 distinct failing seeds -> Guard
        let fails = [8u32, 35, 52, 54, 87, 90, 98, 113];
        assert_eq!(fails.len(), MAX_FRESH_ATTEMPTS);
        let mut fail_src = VecSeedSource {
            items: fails.iter().map(|&i| Ok(seed_of(i))).collect(),
            idx: 0,
        };
        assert_eq!(
            try_prove_air_fresh_typed(&desc, &pb, &base, &[], false, Sha256, &mut fail_src),
            Err(FreshProveError::Prove(AirProveError::Prove(ProveError::Guard))),
        );
    }

    // 4. masked_chain_prefix
    {
        let mut d = masked_chain(10, 4, 16);
        d.protocol.query_blocks = 2;
        d.protocol.query_draws = 16;
        let desc = encode(&d);
        let init: [u32; 24] = core::array::from_fn(|i| 1000 + 17 * i as u32);
        let (mut base, pv) = chain_trace(9, init);
        for col in &mut base {
            col.resize(1024, 0);
        }
        let pb = pub_bytes(&pv);
        let p_legacy = prove_air(&desc, &[&pb], &base, &[], &AirRandomness::Seed(seed_of(0)), false, Sha256)
            .expect("legacy masked chain")
            .0;
        let p_seeded = prove_air_seeded(&desc, &pb, &base, &[], &seed_of(0), false, Sha256)
            .expect("seeded masked chain");
        assert_eq!(p_seeded, p_legacy);
    }
}

#[test]
fn trace_file_decode_matches_oracle() {
    let tf = TraceFile {
        log_rows: 3,
        base: vec![vec![0, 1, 2, 3, 4, 5, 6, 7], vec![10, 20, 30, 40, 50, 60, 70, 80]],
        c1_ext: vec![vec![F([1, 2, 3, 4, 5]); 8]],
    };
    let bytes = tf.encode();
    assert_eq!(TraceFile::decode(&bytes), Ok(tf));
    assert_eq!(TraceFile::decode(&bytes[..10]), Err(TraceError::Magic));
    let mut bad_magic = bytes.clone();
    bad_magic[3] ^= 1;
    assert_eq!(TraceFile::decode(&bad_magic), Err(TraceError::Magic));
    let mut too_large = bytes.clone();
    too_large[8..12].copy_from_slice(&25u32.to_le_bytes());
    assert_eq!(TraceFile::decode(&too_large), Err(TraceError::TooLarge));
    assert_eq!(TraceFile::decode(&bytes[..bytes.len() - 4]), Err(TraceError::Length));
    let mut bad_nc_base = bytes.clone();
    bad_nc_base[24..28].copy_from_slice(&0x7fff_ffffu32.to_le_bytes());
    assert_eq!(TraceFile::decode(&bad_nc_base), Err(TraceError::NonCanonical));
    let mut bad_nc_c1 = bytes.clone();
    let off = 20 + 4 * 8 * 2 + 12;
    bad_nc_c1[off..off + 4].copy_from_slice(&0x7fff_ffffu32.to_le_bytes());
    assert_eq!(TraceFile::decode(&bad_nc_c1), Err(TraceError::NonCanonical));
}
