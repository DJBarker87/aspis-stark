//! AIR (a): a two-column Fibonacci AIR.
//!
//! Columns `a`, `b`; transitions `a' = b`, `b' = a + b` on every row except the
//! last; boundary `a(0) = p0`, `b(0) = p1`, `b(N-1) = p2`.

mod common;
use solmath_stark_air::builder::*;
use solmath_stark_air::field::F;
use solmath_stark_air::{evaluate, run, validate, view};
use common::*;

const N: u8 = 8;

pub fn fib_air() -> Desc {
    let mut d = fib_air_uncounted();
    d.fill_counts();
    d
}

fn fib_air_uncounted() -> Desc {
    let n = N as u32;
    let mut p = Prog::new();
    let a = p.ldcol(0, 0);
    let b = p.ldcol(1, 0);
    let a1 = p.ldcol(0, 1);
    let b1 = p.ldcol(1, 1);
    let first = p.rowsel(0);
    let last = p.rowsel((1 << n) - 1);
    let not_last = p.sub(ONE, last);
    let t0 = p.sub(a1, b);
    let c0 = p.mul(not_last, t0);
    let ab = p.add(a, b);
    let t1 = p.sub(b1, ab);
    let c1 = p.mul(not_last, t1);
    let p0 = p.ldpub(0);
    let p1 = p.ldpub(1);
    let p2 = p.ldpub(2);
    let t2 = p.sub(a, p0);
    let c2 = p.mul(first, t2);
    let t3 = p.sub(b, p1);
    let c3 = p.mul(first, t3);
    let t4 = p.sub(b, p2);
    let c4 = p.mul(last, t4);
    for c in [c0, c1, c2, c3, c4] {
        p.emit(c);
    }
    Desc {
        version: 1,
        masked: false,
        declared: None,
        active: vec![],
        runs: false,
        log_rows: N,
        n_base: 2,
        // The verifier core commits at least one C2 column; this one is unconstrained.
        n_c2: 1,
        n_c1: 0,
        openings: vec![IDENTITY, SUCCESSOR],
        tau: (0..N / 2).collect(),
        protocol: plain_protocol(N, N + 2),
        pub_types: vec![0, 0, 0],
        consts: vec![],
        poseidon: None,
        rowsets: vec![],
        tables: vec![],
        n_regs: p.next,
        program: p.instrs,
    }
}

fn trace(a0: u32, b0: u32) -> (Vec<F>, Vec<F>) {
    let rows = 1usize << N;
    let mut a = vec![F::ZERO; rows];
    let mut b = vec![F::ZERO; rows];
    a[0] = lift(a0);
    b[0] = lift(b0);
    for r in 1..rows {
        a[r] = b[r - 1];
        b[r] = a[r - 1].add(b[r - 1]);
    }
    (a, b)
}

fn boolean_claims(a: &[F], b: &[F], r: usize) -> Vec<F> {
    let rows = a.len();
    let s = (r + 1) % rows;
    vec![a[r], b[r], F::ZERO, a[s], b[s], F::ZERO]
}

#[test]
fn fib_valid_and_degree() {
    let bytes = encode(&fib_air());
    let info = validate(&bytes).expect("valid");
    assert_eq!(info.n_emit, 5);
    // Successor opening: degree j + 1 in alpha_j, times (1 - last): N + 1, plus eq.
    assert_eq!(info.degree, N as u32 + 2);
    assert_eq!(encode(&decode(&bytes).unwrap()), bytes);
}

#[test]
fn fib_vanishes_on_valid_trace_and_detects_tampering() {
    let bytes = encode(&fib_air());
    validate(&bytes).unwrap();
    let air = view(&bytes).unwrap();
    let (a, b) = trace(3, 5);
    let rows = a.len();
    let pubs = pub_bytes(&[3, 5, b[rows - 1].0[0]]);
    let ch = vec![F::ONE; N as usize + 1];
    for r in 0..rows {
        let out = run(&air, &pubs, &boolean_claims(&a, &b, r), &bits_point(r, N as usize), &ch).unwrap();
        assert!(out.constraints.iter().all(|c| *c == F::ZERO), "row {r}");
    }
    for bad in 0..rows {
        let mut b2 = b.clone();
        b2[bad] = b2[bad].add(F::ONE);
        let mut nonzero = false;
        for r in 0..rows {
            let out = run(&air, &pubs, &boolean_claims(&a, &b2, r), &bits_point(r, N as usize), &ch).unwrap();
            nonzero |= out.constraints.iter().any(|c| *c != F::ZERO);
        }
        assert!(nonzero, "tampering at row {bad} undetected");
    }
}

#[test]
fn fib_matches_reference_at_random_points() {
    let bytes = encode(&fib_air());
    validate(&bytes).unwrap();
    let air = view(&bytes).unwrap();
    let mut rng = Rng(7);
    let n = N as usize;
    for _ in 0..50 {
        let a: Vec<F> = (0..1 << n).map(|_| rng.f()).collect();
        let b: Vec<F> = (0..1 << n).map(|_| rng.f()).collect();
        let alpha: Vec<F> = (0..n).map(|_| rng.f()).collect();
        let ch: Vec<F> = (0..n + 1).map(|_| rng.f()).collect();
        let pv = [rng.m31(), rng.m31(), rng.m31()];
        let succ = successor_point(&alpha);
        let claims = vec![mle(&a, &alpha), mle(&b, &alpha), rng.f(), mle(&a, &succ), mle(&b, &succ), rng.f()];
        let got = evaluate(&air, &pub_bytes(&pv), &claims, &alpha, &ch).unwrap();
        // Reference.
        let first = eq_row(&alpha, 0);
        let last = eq_row(&alpha, (1 << n) - 1);
        let nl = F::ONE.sub(last);
        let c = [
            nl.mul(claims[3].sub(claims[1])),
            nl.mul(claims[4].sub(claims[0]).sub(claims[1])),
            first.mul(claims[0].sub(lift(pv[0]))),
            first.mul(claims[1].sub(lift(pv[1]))),
            last.mul(claims[1].sub(lift(pv[2]))),
        ];
        let theta = ch[n];
        let mut comb = F::ZERO;
        let mut pw = F::ONE;
        for ci in c {
            comb = comb.add(pw.mul(ci));
            pw = pw.mul(theta);
        }
        let mut eq = F::ONE;
        for j in 0..n {
            let p = ch[j].mul(alpha[j]);
            eq = eq.mul(F::ONE.sub(ch[j]).sub(alpha[j]).add(p.add(p)));
        }
        assert_eq!(got, eq.mul(comb));
    }
}

#[test]
fn fib_rejects_bad_runtime_inputs() {
    let bytes = encode(&fib_air());
    let air = view(&bytes).unwrap();
    let n = N as usize;
    let claims = vec![F::ZERO; 6];
    let alpha = vec![F::ZERO; n];
    let ch = vec![F::ZERO; n + 1];
    assert!(evaluate(&air, &pub_bytes(&[1, 2, 3]), &claims, &alpha, &ch).is_ok());
    assert!(evaluate(&air, &pub_bytes(&[1, 2]), &claims, &alpha, &ch).is_err());
    assert!(evaluate(&air, &pub_bytes(&[1, 2, P]), &claims, &alpha, &ch).is_err());
    assert!(evaluate(&air, &pub_bytes(&[1, 2, 3]), &claims[..5], &alpha, &ch).is_err());
    assert!(evaluate(&air, &pub_bytes(&[1, 2, 3]), &claims, &alpha[..n - 1], &ch).is_err());
    assert!(evaluate(&air, &pub_bytes(&[1, 2, 3]), &claims, &alpha, &ch[..n]).is_err());
}

/// `FLAG_RUNS` without a table is rejected (one encoding per AIR).
#[test]
fn fib_runs_flag_without_table() {
    let mut d = fib_air();
    d.version = 2;
    d.runs = true;
    assert_eq!(solmath_stark_air::validate(&solmath_stark_air::builder::encode(&d)).err(), Some(solmath_stark_air::Error::Reserved));
}
