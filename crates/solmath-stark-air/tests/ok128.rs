//! `ok128` against the values tabulated in `proofs/v2/starkgen/STARKGEN.md`
//! ("Error bound of the scoping configurations") and the V2 configuration
//! `StarkGen.v2` of `StarkGen/Config.lean`.
use solmath_stark_air::ok128::*;

fn params(n: u32, b: u32, q: u32, links: u32) -> Params {
    Params {
        n,
        log_blowup: b,
        queries: q,
        sumcheck_degree: 27,
        cols: 30,
        base: 27,
        lanes: 33,
        helpers: 4,
        links,
        link_degree: 24,
        openings: 4,
        ood_points: 3,
    }
}

#[test]
fn atom_numerator_is_the_ceiling() {
    assert!(atom_numerator_ok());
}

/// Rows `n/b/q` of the STARKGEN.md table: derived `L`, `T₀, T₁, T₂`, and the
/// integer part of `-log2 upper` (table: 133.54, 133.52, 131.28, 131.28,
/// 131.32, 131.32), checked as `upper <= 2^-floor` and not `upper <= 2^-(floor+1)`.
#[test]
fn starkgen_table_rows() {
    let rows: [(u32, u32, u32, u128, [u128; 3], u32); 6] = [
        (10, 13, 21, 469, [101_951, 25_488, 6_372], 133),
        (12, 13, 21, 469, [407_801, 101_952, 25_488], 133),
        (14, 10, 27, 162, [576_717, 144_180, 36_045], 131),
        (18, 10, 27, 162, [9_227_469, 2_306_868, 576_717], 131),
        (16, 8, 34, 79, [1_153_434, 288_360, 72_090], 131),
        (20, 8, 34, 79, [18_454_938, 4_613_736, 1_153_434], 131),
    ];
    for (n, b, q, l, t, bits) in rows {
        for cols in [30u32, 70, 100] {
            let mut p = params(n, b, q, 133);
            p.cols = cols;
            let c = derive(&p).unwrap();
            assert_eq!((c.l, [c.t0, c.t1, c.t2]), (l, t), "{n}/{b}/{q}");
            assert!(wf(&c) && side(&c), "{n}/{b}/{q}");
            assert!(upper_le_pow2(&c, bits), "{n}/{b}/{q} below {bits} bits");
            assert!(!upper_le_pow2(&c, bits + 1), "{n}/{b}/{q} above {} bits", bits + 1);
            assert!(ok(&c), "{n}/{b}/{q}");
        }
    }
}

/// `StarkGen.v2`: the derived geometry is V2's (caps are the least satisfying
/// `Config.WF`, below V2's `k0, k1, k2`), and V2's own caps also pass.
#[test]
fn v2_configuration() {
    let c = derive(&params(10, 13, 21, 133)).unwrap();
    assert_eq!((c.d_o, c.n0, c.n1, c.n2, c.d1, c.d2, c.f, c.d_f), (1024, 8_388_608, 2_097_152, 524_288, 255, 63, 6, 6));
    assert!(c.k0 <= 529_212_457_110_552_515 && c.k1 <= 399_246_391_137_247_107 && c.k2 <= 101_599_241_861_691_146);
    let v2 = ModelConfig { k0: 529_212_457_110_552_515, k1: 399_246_391_137_247_107, k2: 101_599_241_861_691_146, ..c };
    assert!(ok(&v2));
    assert!(upper_le_pow2(&v2, 133) && !upper_le_pow2(&v2, 134));
    // The payment AIR declares 139 links.
    let pay = derive(&params(10, 13, 21, 139)).unwrap();
    assert!(ok(&pay) && upper_le_pow2(&pay, 133) && !upper_le_pow2(&pay, 134));
}

/// Boundaries: 20 queries at V2 fall below 128 bits; each structural condition rejects.
#[test]
fn rejections() {
    assert!(!ok(&derive(&params(10, 13, 20, 133)).unwrap()));
    let good = derive(&params(10, 13, 21, 133)).unwrap();
    let bad = [
        ModelConfig { lanes: 0, ..good },
        ModelConfig { base: 29, ..good },
        ModelConfig { l: good.l - 1, ..good },
        ModelConfig { k0: good.k0 - 1, ..good },
        ModelConfig { k1: good.k1 - 1, ..good },
        ModelConfig { k2: good.k2 - 1, ..good },
        ModelConfig { t0: good.t0 - 1, ..good },
        ModelConfig { t2: good.t2 + 1, ..good },
        ModelConfig { q: 0, ..good },
    ];
    for (i, c) in bad.iter().enumerate() {
        assert!(!ok(c), "case {i}");
    }
    // Circuit counts at the format limits keep V2's geometry above 128 bits
    // (the copy charge carries a², the masked charge is about 2^-134.8).
    assert!(ok(&derive(&Params { sumcheck_degree: 255, lanes: 1024, helpers: 64, links: 16_384, link_degree: 64, ..params(10, 13, 21, 133) }).unwrap()));
    // A smaller blowup with the same queries does not.
    assert!(!ok(&derive(&params(10, 4, 21, 133)).unwrap()));
    assert!(derive(&params(3, 13, 21, 133)).is_none());
}

/// Configurations outside the table, against an independent exact evaluation
/// of `upper` (Python `fractions`, same formula): `L` and the integer part of
/// `-log2 upper` (128.17, 137.60, 125.80, 111.39, 137.50).
#[test]
fn reference_configurations() {
    let rows: [([u32; 12], u128, u32); 5] = [
        ([8, 15, 18, 9, 12, 8, 5, 4, 10, 3, 2, 1], 943, 128),
        ([20, 8, 40, 60, 200, 150, 900, 60, 4000, 64, 5, 4], 79, 137),
        ([12, 16, 16, 27, 30, 27, 33, 4, 139, 24, 4, 2], 1336, 125),
        ([16, 12, 19, 100, 255, 200, 1024, 64, 16000, 64, 5, 4], 330, 111),
        ([10, 13, 22, 27, 30, 27, 33, 4, 139, 24, 4, 3], 469, 137),
    ];
    for (v, l, bits) in rows {
        let p = Params {
            n: v[0],
            log_blowup: v[1],
            queries: v[2],
            sumcheck_degree: v[3],
            cols: v[4],
            base: v[5],
            lanes: v[6],
            helpers: v[7],
            links: v[8],
            link_degree: v[9],
            openings: v[10],
            ood_points: v[11],
        };
        let c = derive(&p).unwrap();
        assert_eq!(c.l, l, "{v:?}");
        assert!(upper_le_pow2(&c, bits) && !upper_le_pow2(&c, bits + 1), "{v:?}");
        assert_eq!(ok(&c), bits >= 128, "{v:?}");
    }
    // An exponent beyond the integer width rejects.
    assert!(!ok(&derive(&Params { queries: 1000, ..params(10, 13, 21, 133) }).unwrap()));
}

/// `Config.WF` requires `6 <= dF` and `f = n - 4`: every derived configuration
/// has them, and `config_wf` rejects a configuration without either.
#[test]
fn wf_final_fold_conditions() {
    for n in [8u32, 10, 16, 20] {
        let c = derive(&params(n, 13, 21, 27)).unwrap();
        assert_eq!((c.d_f, c.f), (6, n as u128 - 4));
        assert!(solmath_stark_air::config_wf(&c));
        let mut bad = derive(&params(n, 13, 21, 27)).unwrap();
        bad.d_f = 5;
        assert!(wf(&bad) && !solmath_stark_air::config_wf(&bad));
        let mut bad = derive(&params(n, 13, 21, 27)).unwrap();
        bad.f = n as u128 - 3;
        assert!(wf(&bad) && !solmath_stark_air::config_wf(&bad));
    }
}
