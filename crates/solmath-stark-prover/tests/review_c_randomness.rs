//! Randomness accounting, domain separation, leaf-salt coverage, sampling
//! exactness, and seed-reuse witness-difference recovery for masked proofs.

use solmath_stark::field::ordinary_sample_f;
use solmath_stark::layout::Layout;
use solmath_stark::points::opening_point;
use solmath_stark::{Challenges, Digest32};
use solmath_stark_air::builder::{encode, Entry, Instr, Table, Window};
use solmath_stark_prover::air::{config_from_air, prove_air, AirEvaluator, AirRandomness};
use solmath_stark_prover::commit::{salt_at, C1_TAG, C2_TAG, FOLDED_TAG};
use solmath_stark_prover::demo::{fib_trace, masked_fib, pub_bytes};
use solmath_stark_prover::poly::{eq_table, ood_basis, row_of, Domain};
use solmath_stark_prover::{SaltSeeds, Sha256, F, M31};
use std::collections::{HashMap, HashSet};
use std::sync::Mutex;

const P_U64: u64 = 0x7fff_ffff;

/// Build a masked AIR with a single LogUp copy table (2 helpers + U + V in C2, D in C1)
/// so helper-column randomness accounting is exercised alongside base, U, V and D.
fn masked_fib_with_copy_table() -> (Vec<u8>, Vec<Vec<u32>>, Vec<u8>) {
    // 256 rows, active prefix [0, 128), successor reserved at row 128 -> 127 free rows.
    // Small blowup b=4, q=4, k=2 => required base rank = 5*(2+1+2)+16 = 41 <= 127.
    let mut d = masked_fib(8, 4, 4);
    d.n_base = 3; // col 0, 1: fib; col 2: private boolean column with a copy from row 0 to row 1
    d.n_c2 = 4; // h1 (col 3), h2 (col 4), U (col 5), V (col 6)
    d.n_c1 = 1; // D (col 7)
    d.protocol.zk = Some(7);
    d.tau.swap(0, 1);

    // Table with 1 lane (col 2), nl=4 (16 lo rows, 16 hi blocks): copy col 2 from row 0 to row 1.
    d.tables = vec![Table {
        n_p: 1,
        n_c: 1,
        nl: 4,
        n_lanes: 1,
        tag_base: 1,
        windows: vec![Window::Direct { start: 0, len: 1 }],
        entries: vec![
            Entry { side: 0, block: 0, lo: 0, tag_delta: 0, window: 0, cond: 0, cond_pub: 0 },
            Entry { side: 1, block: 0, lo: 1, tag_delta: 0, window: 0, cond: 0, cond_pub: 0 },
        ],
    }];

    // Build program: keep fib constraints, add col2*(col2-1)=0, then LOGUP + S9 tail.
    let mut prog = d.program.clone();
    // Existing fib program uses registers 2..=15. Use high registers for copy machinery.
    let r_c2 = 20u16;
    let r_sq = 21u16;
    let r_hi = 24u16; // 16 regs: 24..40
    let r_lo = 40u16; // 16 regs: 40..56
    let r_ch = 56u16; // 4 regs: 56..60 (ch[0..4])
    let r_h1 = 60u16;
    let r_h2 = 61u16;
    let r_out = 62u16; // 2 regs: 62..64
    let r_mu = 64u16;
    let r_mu2 = 65u16;
    let r_na = 66u16;
    let r_c = 67u16;
    let r_hc = 68u16;
    let r_s = 69u16;

    prog.extend([
        Instr::LdCol { d: r_c2, col: 2, open: 0 },
        Instr::SqSub { d: r_sq, a: r_c2 },
        Instr::Emit { a: r_sq },
        Instr::SelProd { d: r_hi, first: 0, len: 4 },
        Instr::SelProd { d: r_lo, first: 4, len: 4 },
        Instr::LdChs { d: r_ch, i: 0, m: 4 },
        Instr::LdCol { d: r_h1, col: 3, open: 0 },
        Instr::LdCol { d: r_h2, col: 4, open: 0 },
        Instr::LogUp {
            d: r_out,
            tbl: 0,
            z: r_c2,
            hi: r_hi,
            lo: r_lo,
            act: 1, // active everywhere on the cube (gated by outer prefix gate)
            lch: vec![(r_ch, r_ch + 1, r_h1), (r_ch + 2, r_ch + 3, r_h2)],
        },
        Instr::Emit { a: r_out },
        Instr::Emit { a: r_out + 1 },
        // S9 tail: mu is challenge row n + 5 = 13.
        Instr::LdCh { d: r_mu, i: 13 },
        Instr::Sqr { d: r_mu2, a: r_mu },
        Instr::Sub { d: r_na, a: 1, b: 1 },
        Instr::Fma { d: r_c, a: r_mu2, b: r_na, c: r_mu },
        Instr::Fma { d: r_hc, a: r_mu2, b: r_h2, c: r_h1 },
        Instr::Mul { d: r_s, a: r_c, b: r_hc },
        Instr::EmitSum { a: r_s },
    ]);
    d.program = prog;
    d.n_regs = 80;
    // Degree of LOGUP + prefix gate may increase; bump sumcheck_degree safely.
    d.protocol.sumcheck_degree = 14;
    d.fill_counts();

    let bytes = encode(&d);
    let air = solmath_stark_air::view(&bytes).expect("view");
    solmath_stark_air::validate(&bytes).expect("validate");
    solmath_stark_air::register::scope(&air).expect("scope");
    solmath_stark_air::register::scope_lanes(&air).expect("scope_lanes");

    let (mut base, pv) = fib_trace(7, 2, 3);
    let mut priv_col = vec![0u32; 128];
    priv_col[0] = 1;
    priv_col[1] = 1; // satisfies copy 0 -> 1
    priv_col[2] = 1;
    base.push(priv_col);
    for c in &mut base {
        c.resize(256, 0);
    }
    (bytes, base, pub_bytes(&pv))
}

#[derive(Clone, Copy)]
struct RecordingSha<'a> {
    calls: &'a Mutex<Vec<Vec<u8>>>,
}

impl Digest32 for RecordingSha<'_> {
    fn digest(&self, parts: &[&[u8]]) -> [u8; 32] {
        let mut flat = Vec::new();
        for p in parts {
            flat.extend_from_slice(p);
        }
        self.calls.lock().unwrap().push(flat);
        Sha256.digest(parts)
    }
}

#[test]
fn sampling_limit_is_exact_multiple_of_p5_and_unbiased() {
    // UNIFORM_F_LIMIT_LE_U64 = 2^256 - (2^256 mod p^5) from crates/solmath-stark-prover/src/mask.rs.
    let limit_limbs: [u64; 4] = [
        0x0000_4fff_ffff_dd00,
        0x0000_1bff_ffff_ba00,
        0xffff_ffff_ffff_fba0,
        0xffff_ffff_ffff_ffff,
    ];
    let mut limit_bytes = [0u8; 32];
    for (i, &w) in limit_limbs.iter().enumerate() {
        limit_bytes[8 * i..8 * i + 8].copy_from_slice(&w.to_le_bytes());
    }
    let mut minus_one = limit_limbs;
    minus_one[0] -= 1;
    let mut minus_one_bytes = [0u8; 32];
    for (i, &w) in minus_one.iter().enumerate() {
        minus_one_bytes[8 * i..8 * i + 8].copy_from_slice(&w.to_le_bytes());
    }

    // If limit is an exact multiple of p^5, ordinary_sample_f(limit) == [0;5]
    // and ordinary_sample_f(limit - 1) == [p-1; 5].
    assert_eq!(ordinary_sample_f(&limit_bytes), F([0, 0, 0, 0, 0]));
    assert_eq!(
        ordinary_sample_f(&minus_one_bytes),
        F([P_U64 as u32 - 1; 5])
    );

    // Verify 2^256 - limit < p^5: compute remainder = 2^256 - limit in u128 limbs and check < p^5.
    // Since limit_limbs[3] == u64::MAX and limit_limbs[2] == 0xfffffffffffffba0,
    // 2^256 - limit fits in 128 + 16 bits. Specifically:
    let mut borrow = 0u128;
    let mut rem = [0u64; 4];
    for i in 0..4 {
        let sub = (limit_limbs[i] as u128) + borrow;
        if sub == 0 {
            rem[i] = 0;
            borrow = 0;
        } else {
            rem[i] = ((1u128 << 64) - sub) as u64;
            borrow = 1;
        }
    }
    assert_eq!(borrow, 1);
    assert_eq!(rem[3], 0);
    // p^5 as 192-bit integer: p = 2^31 - 1, p^5 < 2^155.
    // Check rem < p^5 using exact 256-bit comparison:
    // rem = rem[0] + rem[1]*2^64 + rem[2]*2^128.
    let p5: u128 = (P_U64 as u128).pow(4); // wait p^4 < 2^124; multiply by p in (lo, hi):
    let lo = (p5 & ((1u128 << 64) - 1)) * (P_U64 as u128);
    let mid = (p5 >> 64) * (P_U64 as u128) + (lo >> 64);
    let p5_limbs = [
        (lo & ((1u128 << 64) - 1)) as u64,
        (mid & ((1u128 << 64) - 1)) as u64,
        (mid >> 64) as u64,
    ];
    let lt = (rem[2], rem[1], rem[0]) < (p5_limbs[2], p5_limbs[1], p5_limbs[0]);
    assert!(lt, "2^256 - limit must be strictly less than p^5");

    // Verify ordinary_sample_f agrees with exact schoolbook base-p conversion on 1,000 blocks.
    for k in 0u32..1000 {
        let blk = Sha256.digest(&[b"review_c_sample_check", &k.to_le_bytes()]);
        let got = ordinary_sample_f(&blk);
        // Compute rank(blk) mod p^5 via Horner in base 2^32 using 5-digit base-p arithmetic.
        let mut digits = [0u64; 5];
        for w in blk.chunks_exact(4).rev() {
            let word = u32::from_le_bytes(w.try_into().unwrap()) as u64;
            // Multiply 5-digit base-p number by 2^32 = 2p + 2, then add word.
            let mut carry = word;
            let mut next = [0u64; 5];
            for i in 0..5 {
                let v = digits[i] * 2 + carry;
                next[i] = v % P_U64;
                carry = v / P_U64 + digits[i] * 2;
            }
            digits = next;
        }
        assert_eq!(got.0, digits.map(|x| x as u32));
    }
}

#[test]
fn prefix_randomness_accounting_domain_separation_and_salts() {
    let (bytes, base, public) = masked_fib_with_copy_table();
    let air = solmath_stark_air::view(&bytes).unwrap();
    let cfg = config_from_air(&air, Sha256.digest(&[&bytes]));
    let seed = [0x5Au8; 32];

    let log = Mutex::new(Vec::<Vec<u8>>::new());
    let rec = RecordingSha { calls: &log };
    let (proof, _) = prove_air(&bytes, &[&public], &base, &[], &AirRandomness::Seed(seed), false, rec)
        .expect("masked proof with table");

    // Verify proof with ordinary Sha256.
    let mut tape = Challenges::default();
    solmath_stark::verify_recording(
        &cfg,
        &[&public],
        &proof,
        &AirEvaluator { air },
        &air.weights(),
        Sha256,
        &mut tape,
    )
    .expect("verify");

    let calls = log.into_inner().unwrap();
    let salts = SaltSeeds::from_seed(Sha256, &seed);
    let rows = 1usize << cfg.log_rows;
    let fibres = 1usize << (cfg.log_rows + cfg.log_blowup - 2);

    // Partition all hash calls by format and verify strict disjointness and completeness.
    let mut cell_draws: HashMap<(u8, u32), Vec<u8>> = HashMap::new();
    let mut salt_seed_tags: HashSet<u8> = HashSet::new();
    let mut c1_salt_ix: HashSet<u32> = HashSet::new();
    let mut c2_salt_ix: HashSet<u32> = HashSet::new();
    let mut folded_salt_ix: HashSet<u32> = HashSet::new();
    let mut c1_leaves: usize = 0;
    let mut c2_leaves: usize = 0;
    let mut folded_leaves: usize = 0;
    let mut secret_inputs: HashSet<Vec<u8>> = HashSet::new();
    let mut public_inputs: HashSet<Vec<u8>> = HashSet::new();

    for inp in &calls {
        if inp.starts_with(b"ASPIS-STARK:PREFIX:2") && inp.len() == 58 {
            assert_eq!(&inp[20..52], &seed);
            let col = inp[52];
            let row = u32::from_le_bytes(inp[53..57].try_into().unwrap());
            let ctr = inp[57];
            cell_draws.entry((col, row)).or_default().push(ctr);
            assert!(secret_inputs.insert(inp.clone()), "duplicate PREFIX:2 preimage for col={col} row={row} ctr={ctr}");
        } else if inp.starts_with(b"ASPIS-STARK:PROVER:LEAF-SALTS") && inp.len() == 62 {
            assert_eq!(&inp[29..61], &seed);
            assert!(salt_seed_tags.insert(inp[61]), "duplicate salt seed tag");
            assert!(secret_inputs.insert(inp.clone()), "duplicate LEAF-SALTS preimage");
        } else if inp.len() == 36 && inp[..32] == salts.c1 {
            let u = u32::from_le_bytes(inp[32..36].try_into().unwrap());
            c1_salt_ix.insert(u);
            secret_inputs.insert(inp.clone());
        } else if inp.len() == 36 && inp[..32] == salts.c2 {
            let u = u32::from_le_bytes(inp[32..36].try_into().unwrap());
            c2_salt_ix.insert(u);
            secret_inputs.insert(inp.clone());
        } else if inp.len() == 36 && inp[..32] == salts.folded {
            let u = u32::from_le_bytes(inp[32..36].try_into().unwrap());
            folded_salt_ix.insert(u);
            secret_inputs.insert(inp.clone());
        } else {
            if inp.len() >= 2 && inp[0] == 0x10 {
                match inp[1] {
                    C1_TAG => {
                        let expected_len = 2 + 16 * (cfg.base_cols + 5 * cfg.c1_ext_cols) + 32;
                        assert_eq!(inp.len(), expected_len, "C1 leaf must include 32-byte salt");
                        c1_leaves += 1;
                    }
                    C2_TAG => {
                        let expected_len = 2 + 16 * (5 * cfg.c2_ext_cols) + 32;
                        assert_eq!(inp.len(), expected_len, "C2 leaf must include 32-byte salt");
                        c2_leaves += 1;
                    }
                    FOLDED_TAG => {
                        let expected_len = 2 + 160 + 32;
                        assert_eq!(inp.len(), expected_len, "folded leaf must include 32-byte salt");
                        folded_leaves += 1;
                    }
                    _ => {}
                }
            }
            public_inputs.insert(inp.clone());
        }
    }

    // 1. No overlap between any secret derivation preimage and any public preimage.
    assert!(secret_inputs.is_disjoint(&public_inputs), "secret and public hash preimages collided");

    // 2. Exact set of cell draws:
    // - Base columns 0, 1, 2: free rows 129..256 (127 rows each).
    // - Helper columns 3, 4: free rows 129..256 (127 rows each).
    // - Batching columns U=5, V=6: ALL rows 0..256.
    // - Mask column D=7: ALL rows 0..256.
    let mut expected_cells: HashSet<(u8, u32)> = HashSet::new();
    for col in 0u8..5 {
        for r in 129u32..rows as u32 {
            expected_cells.insert((col, r));
        }
    }
    for col in 5u8..8 {
        for r in 0u32..rows as u32 {
            expected_cells.insert((col, r));
        }
    }
    let got_cells: HashSet<(u8, u32)> = cell_draws.keys().copied().collect();
    assert_eq!(got_cells, expected_cells, "drawn cell set mismatch");

    // 3. All 3 salt seeds derived once.
    assert_eq!(salt_seed_tags, HashSet::from([C1_TAG, C2_TAG, FOLDED_TAG]));

    // 4. Every leaf on C1, C2, and folded (including zero-padded folded leaves) is individually salted.
    assert_eq!(c1_salt_ix.len(), fibres);
    assert_eq!(c2_salt_ix.len(), fibres);
    assert_eq!(folded_salt_ix.len(), fibres);
    assert_eq!(c1_leaves, fibres);
    assert_eq!(c2_leaves, fibres);
    assert_eq!(folded_leaves, fibres);

    // 5. Verify no unopened leaf salt leaks into the proof bytes.
    let queried_c: HashSet<usize> = tape.queries.iter().map(|&u| u as usize).collect();
    let queried_f: HashSet<usize> = tape.queries.iter().map(|&u| (u / 4) as usize).collect();
    for u in 0..fibres {
        if !queried_c.contains(&u) {
            let s1 = salt_at(Sha256, &salts.c1, u);
            let s2 = salt_at(Sha256, &salts.c2, u);
            assert!(!proof.windows(32).any(|w| w == s1), "unopened C1 salt leaked");
            assert!(!proof.windows(32).any(|w| w == s2), "unopened C2 salt leaked");
        }
        if !queried_f.contains(&u) {
            let sf = salt_at(Sha256, &salts.folded, u);
            assert!(!proof.windows(32).any(|w| w == sf), "unopened folded salt leaked");
        }
    }
}

/// M31 modular arithmetic helpers for solving linear systems in seed-reuse recovery.
fn m31_inv(x: u32) -> u32 {
    M31::new(x).unwrap().try_inv().expect("nonzero pivot").get()
}

fn m31_add(a: u32, b: u32) -> u32 {
    ((a as u64 + b as u64) % P_U64) as u32
}

fn m31_sub(a: u32, b: u32) -> u32 {
    ((a as u64 + P_U64 - b as u64) % P_U64) as u32
}

fn m31_mul(a: u32, b: u32) -> u32 {
    ((a as u64 * b as u64) % P_U64) as u32
}

/// Build the `r x rows` M31 direct-observation matrix (in row order `0..rows`) for a base column
/// from the public transcript challenges, and extract the observed `r`-vector for `col` from `proof`.
fn base_observation_system(
    cfg: &solmath_stark::Config,
    lay: &Layout,
    proof: &[u8],
    tape: &Challenges,
    col: usize,
) -> (Vec<Vec<u32>>, Vec<u32>) {
    let n = cfg.log_rows as usize;
    let rows = 1 << n;
    let ncols = cfg.cols();
    let width = cfg.sumcheck_degree + 1;
    let mut mw = vec![F::ZERO; rows - n * width];
    for &x in &tape.alpha {
        let mut p = F::ONE;
        for _ in 0..width {
            mw.push(p);
            p = p.mul(x);
        }
    }
    let mut eqs = Vec::new();
    for &pt in &cfg.points[..cfg.num_points] {
        let mut x = vec![F::ZERO; n];
        opening_point(pt, &tape.alpha, &mut x);
        eqs.push(eq_table(&x));
    }
    let oods: Vec<_> = tape.ood.iter().map(|z| (ood_basis(z.x, n), z.y)).collect();
    let dom = Domain::new(cfg);

    // Rows of M: 5*num_points (ordinary claims) + 5 (mask claim) + 5*ood_points + 4*queries.
    let n_eqs = 5 * (cfg.num_points + 1 + cfg.ood_points) + 4 * cfg.queries;
    let mut mat = vec![vec![0u32; rows]; n_eqs];

    for j in 0..rows {
        let r = row_of(cfg, j);
        let mut row_idx = 0;
        for eq in &eqs {
            for limb in 0..5 {
                mat[row_idx + limb][r] = eq[r].0[limb];
            }
            row_idx += 5;
        }
        for limb in 0..5 {
            mat[row_idx + limb][r] = mw[j].0[limb];
        }
        row_idx += 5;
        for (basis, y) in &oods {
            let v = if j & 1 == 0 { basis[j / 2] } else { basis[j / 2].mul(*y) };
            for limb in 0..5 {
                mat[row_idx + limb][r] = v.0[limb];
            }
            row_idx += 5;
        }
        // Fibre query rows: unit coefficient at j evaluated at fibre u.
        let mut unit = vec![0u32; rows];
        unit[j] = 1;
        let lanes = solmath_stark_prover::commit::ChannelLanes::new(&[unit]);
        for &qu in &tape.queries {
            let leaf = solmath_stark_prover::commit::fibre_leaf(&dom, &lanes, qu as usize);
            for s in 0..4 {
                mat[row_idx + s][r] = u32::from_le_bytes(leaf[4 * s..4 * s + 4].try_into().unwrap());
            }
            row_idx += 4;
        }
        assert_eq!(row_idx, n_eqs);
    }

    // Extract observed values y from proof bytes for `col`.
    let mut y = Vec::with_capacity(n_eqs);
    let claims_start = lay.off_ood - lay.claims_payload;
    for set in 0..(cfg.num_points + 1) {
        let off = claims_start + (set * ncols + col) * 20;
        for limb in 0..5 {
            y.push(u32::from_le_bytes(proof[off + 4 * limb..off + 4 * limb + 4].try_into().unwrap()));
        }
    }
    for k in 0..cfg.ood_points {
        let off = lay.off_ood + (k * ncols + col) * 20;
        for limb in 0..5 {
            y.push(u32::from_le_bytes(proof[off + 4 * limb..off + 4 * limb + 4].try_into().unwrap()));
        }
    }
    let c1_lanes = cfg.base_cols + 5 * cfg.c1_ext_cols;
    for qi in 0..cfg.queries {
        let q_off = lay.off_openings + qi * lay.opening;
        for s in 0..4 {
            let off = q_off + s * 4 * c1_lanes + 4 * col;
            y.push(u32::from_le_bytes(proof[off..off + 4].try_into().unwrap()));
        }
    }
    assert_eq!(y.len(), n_eqs);
    (mat, y)
}

/// Solve `A x = b` over M31 for square invertible `A`.
fn solve_m31(mut a: Vec<Vec<u32>>, mut b: Vec<u32>) -> Vec<u32> {
    let n = b.len();
    for col in 0..n {
        let piv = (col..n).find(|&r| a[r][col] != 0).expect("singular matrix");
        a.swap(col, piv);
        b.swap(col, piv);
        let inv = m31_inv(a[col][col]);
        for j in col..n {
            a[col][j] = m31_mul(a[col][j], inv);
        }
        b[col] = m31_mul(b[col], inv);
        for r in 0..n {
            if r != col && a[r][col] != 0 {
                let f = a[r][col];
                for j in col..n {
                    a[r][j] = m31_sub(a[r][j], m31_mul(f, a[col][j]));
                }
                b[r] = m31_sub(b[r], m31_mul(f, b[col]));
            }
        }
    }
    b
}

#[test]
fn seed_reuse_across_witnesses_links_mask_sum_and_recovers_witness_diff() {
    // Construct a tight interval layout: N=256, b=4, q=4, k=2 -> required = 41.
    // Set active interval [0, 214) with Next => row 214 reserved => free rows = 215..256 (exactly 41 free cells!).
    let mut d = masked_fib(8, 4, 4);
    d.n_base = 3;
    d.protocol.zk = Some(5);
    d.active = vec![(0, 214)];
    d.protocol.sumcheck_degree = 12;
    // Constrain private col 2 to be boolean on all active rows; leave fib on rows 0..128 only by
    // simply letting fib run on all 214 active rows (valid trace of length 215).
    d.program.extend([
        Instr::LdCol { d: 2, col: 2, open: 0 },
        Instr::SqSub { d: 3, a: 2 },
        Instr::Emit { a: 3 },
    ]);
    // Fix row selector in fib_air? Instead, build fib_trace on 256 rows and use public b_last at row 127
    // (masked_fib checks row 0 and row 127, and transition on all rows except 127! So wait:
    // on rows 128..214, masked_fib's transition runs too! Fill fib continuously through row 214).
    d.fill_counts();
    let bytes = encode(&d);
    let air = solmath_stark_air::view(&bytes).unwrap();
    solmath_stark_air::validate(&bytes).expect("validate tight interval");
    let cfg = config_from_air(&air, Sha256.digest(&[&bytes]));
    let lay = Layout::new(&cfg);

    // Build a valid fib trace on all 256 rows (row 127 is checked against b_last, transition holds everywhere).
    let (mut base0, _pv) = fib_trace(8, 2, 3);
    // Recompute pv[2] = base0[1][127] (masked_fib checks row 127 = N/2 - 1).
    let pb = pub_bytes(&[base0[0][0], base0[1][0], base0[1][127]]);
    // Private witness column 2: differs between w0 and w1 in 10 active rows (0..10), zero elsewhere.
    let mut w0_col = vec![0u32; 256];
    let mut w1_col = vec![0u32; 256];
    let secret_bits: [u32; 10] = [1, 0, 1, 1, 0, 1, 0, 0, 1, 1];
    for i in 0..10 {
        w0_col[i] = 0;
        w1_col[i] = secret_bits[i];
    }
    base0.push(w0_col);
    let mut base1 = base0.clone();
    base1[2] = w1_col;

    // Prove both witnesses with the SAME seed.
    let reused_seed = [0x33u8; 32];
    let (p0, _) = prove_air(&bytes, &[&pb], &base0, &[], &AirRandomness::Seed(reused_seed), false, Sha256).expect("p0");
    let (p1, _) = prove_air(&bytes, &[&pb], &base1, &[], &AirRandomness::Seed(reused_seed), false, Sha256).expect("p1");

    // 1. Immediate linkability: mask_sum record is byte-for-byte identical across both proofs!
    let mask_sum_row_off = lay.off_semantic + 32 + 5 * cfg.pre_c2_challenges + (5 + 32)
        + 5 * (lay.first_round_row - 1 - cfg.pre_c2_challenges - 1);
    let ms0 = &p0[mask_sum_row_off..mask_sum_row_off + 25];
    let ms1 = &p1[mask_sum_row_off..mask_sum_row_off + 25];
    assert_eq!(ms0[0], 2, "expected mask_sum tag 2");
    assert_eq!(ms0, ms1, "reusing a seed produces an identical mask_sum across different witnesses");

    // 2. Full algebraic witness recovery: eliminate the 41 shared free cells (215..256) between p0 and p1.
    let mut t0 = Challenges::default();
    let mut t1 = Challenges::default();
    solmath_stark::verify_recording(&cfg, &[&pb], &p0, &AirEvaluator { air }, &air.weights(), Sha256, &mut t0).unwrap();
    solmath_stark::verify_recording(&cfg, &[&pb], &p1, &AirEvaluator { air }, &air.weights(), Sha256, &mut t1).unwrap();

    let (m0, y0) = base_observation_system(&cfg, &lay, &p0, &t0, 2);
    let (m1, y1) = base_observation_system(&cfg, &lay, &p1, &t1, 2);

    // Since base0[2][0..215] == 0 (known baseline), y0 = M0_free * free.
    // Even without knowing base0, (M0_free)^{-1} eliminates `free` completely:
    // M1_act * w1 - M1_free * M0_free^{-1} * M0_act * w0 = y1 - M1_free * M0_free^{-1} * y0.
    let free_rows: Vec<usize> = (215..256).collect();
    assert_eq!(free_rows.len(), 41);
    let m0_free: Vec<Vec<u32>> = (0..41).map(|r| free_rows.iter().map(|&c| m0[r][c]).collect()).collect();
    let recovered_free = solve_m31(m0_free, y0.clone());

    // Subtract M1_free * recovered_free from y1 -> leaves EXACT noise-free equations M1_act * w1 = rhs!
    let mut rhs = vec![0u32; 41];
    for r in 0..41 {
        let mut free_part = 0u32;
        for (i, &c) in free_rows.iter().enumerate() {
            free_part = m31_add(free_part, m31_mul(m1[r][c], recovered_free[i]));
        }
        rhs[r] = m31_sub(y1[r], free_part);
    }

    // Solve the first 10 independent equations for the 10 secret witness bits w1[0..10]
    // (using only the two proofs and public transcript!).
    let a10: Vec<Vec<u32>> = (0..10).map(|r| (0..10).map(|c| m1[r][c]).collect()).collect();
    let b10: Vec<u32> = rhs[..10].to_vec();
    let recovered_secret = solve_m31(a10, b10);
    assert_eq!(recovered_secret, secret_bits.to_vec(), "seed reuse must recover private witness");
}
