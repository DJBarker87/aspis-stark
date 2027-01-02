//! Plonky3 AIRs through the adapter: Plonky3's own Fibonacci AIR end to end,
//! small AIRs written against the trait, random AIRs, the Poseidon2 AIR, and
//! refusals for AIRs that do not fit. For each, Plonky3's debug checker
//! (`check_all_constraints`) and the compiled description run by the AIR
//! crate's interpreter agree on which rows satisfy the constraints.

mod plonky3 {
    pub mod fib_air;
}

use solmath_stark_air::builder::Desc;
use solmath_stark_air::field::{Quintic, F};
use solmath_stark_circuit::{Compiled, Params, ProveError};
use solmath_stark_p3::{compile, trace_from_matrix, translate, Translated};
use p3_air::symbolic::SymbolicAirBuilder;
use p3_air::{check_all_constraints, Air, AirBuilder, BaseAir, DebugConstraintBuilder, WindowAccess};
use p3_field::{PrimeCharacteristicRing, PrimeField32};
use p3_matrix::dense::RowMajorMatrix;
use p3_mersenne_31::Mersenne31 as M;
use plonky3::fib_air::{generate_trace_rows, FibonacciAir};
use std::collections::BTreeSet;

fn m(v: u32) -> M {
    M::from_u32(v % 0x7fff_ffff)
}

fn lift(v: u32) -> F {
    Quintic([v, 0, 0, 0, 0])
}

/// Rows where Plonky3's debug checker reports a failure.
fn p3_failing_rows<A>(air: &A, t: &RowMajorMatrix<M>, pv: &[M]) -> BTreeSet<usize>
where
    A: for<'a> Air<DebugConstraintBuilder<'a, M>>,
{
    check_all_constraints(air, t, pv, None).failures.iter().map(|f| f.row).collect()
}

/// Rows where some constraint lane of the compiled description is nonzero
/// at the row's Boolean point.
fn interp_failing_rows(k: &Compiled, tr: &solmath_stark_circuit::Trace) -> BTreeSet<usize> {
    let desc: &Desc = &k.desc;
    let air = solmath_stark_air::view(&k.description).unwrap();
    let n = desc.log_rows as usize;
    let rows = 1usize << n;
    let mut cols: Vec<Vec<F>> = tr.columns().unwrap().iter().map(|c| c.iter().map(|&v| lift(v)).collect()).collect();
    for _ in 0..(desc.n_c2 + desc.n_c1) {
        cols.push(vec![F::ZERO; rows]);
    }
    let pubs: Vec<u8> = tr.public_values().unwrap().iter().flat_map(|v| v.to_le_bytes()).collect();
    let ch = vec![Quintic([5, 4, 3, 2, 1]); n + 7];
    let mut out = BTreeSet::new();
    for r in 0..rows {
        let claims = solmath_stark_prover::air::row_claims(desc, &cols, r);
        let pt = solmath_stark_prover::air::bits_point(r, n);
        let o = solmath_stark_air::run(&air, &pubs, &claims, &pt, &ch).unwrap();
        if o.constraints.iter().any(|c| *c != F::ZERO) {
            out.insert(r);
        }
    }
    out
}

fn agree<A>(air: &A, t: &Translated, k: &Compiled, m: &RowMajorMatrix<M>, pv: &[M]) -> (usize, usize)
where
    A: for<'a> Air<DebugConstraintBuilder<'a, M>>,
{
    let tr = trace_from_matrix(t, m, pv).unwrap();
    let a = p3_failing_rows(air, m, pv);
    let b = interp_failing_rows(k, &tr);
    assert_eq!(a, b, "Plonky3 checker and interpreter disagree");
    let c: BTreeSet<usize> = t.circuit.check_rows(&tr).iter().enumerate().filter(|(_, ok)| !**ok).map(|(r, _)| r).collect();
    assert_eq!(a, c, "Plonky3 checker and native checker disagree");
    (tr.rows() - a.len(), a.len())
}

/// Prove and verify an accepted trace; a rejected trace is refused.
fn end_to_end(name: &str, t: &Translated, k: &Compiled, good: &RowMajorMatrix<M>, bad: &RowMajorMatrix<M>, pv: &[M]) {
    println!("== {name}\n{}", k.report);
    let tr = trace_from_matrix(t, good, pv).unwrap();
    let p = k.prove_with_seed(&t.circuit, &tr, [9; 32]).unwrap_or_else(|e| panic!("{name}: {e}"));
    println!("proved in {:.2} s, {} bytes", p.seconds, p.bytes.len());
    assert!(k.verify(&p.publics, &p.bytes));
    let mut pb = p.bytes.clone();
    pb[p.bytes.len() / 3] ^= 4;
    assert!(!k.verify(&p.publics, &pb));
    if !p.publics.is_empty() {
        let mut pv2 = p.publics.clone();
        pv2[0] = (pv2[0] + 1) % 0x7fff_ffff;
        assert!(!k.verify(&pv2, &p.bytes));
    }
    let trb = trace_from_matrix(t, bad, pv).unwrap();
    match k.prove(&t.circuit, &trb) {
        Err(ProveError::Check(r)) => println!("rejected trace refused:\n{}", r.failures[0]),
        _ => panic!("{name}: rejected trace not refused"),
    }
    assert!(k.prove_unchecked(&trb, [1; 32]).is_err());
}

#[test]
fn plonky3_fibonacci_air() {
    let air = FibonacciAir {};
    let rows = 256;
    let (t, k) = compile(&air, rows, Params::auto()).unwrap();
    let good = generate_trace_rows::<M>(0, 1, rows);
    let out = good.values[2 * (rows - 1) + 1];
    let pv = [M::ZERO, M::ONE, out];
    assert!(p3_failing_rows(&air, &good, &pv).is_empty());
    let mut bad = good.clone();
    bad.values[2 * 77] += M::ONE;
    assert!(!p3_failing_rows(&air, &bad, &pv).is_empty());
    let (s, f) = agree(&air, &t, &k, &good, &pv);
    assert_eq!((s, f), (rows, 0));
    agree(&air, &t, &k, &bad, &pv);
    // Wrong public value: the last row fails.
    agree(&air, &t, &k, &good, &[M::ZERO, M::ONE, out + M::ONE]);
    end_to_end("Plonky3 FibonacciAir", &t, &k, &good, &bad, &pv);
}

/// A running sum with a bounded step: `x' = x + 2 s` on transitions, `s` is
/// Boolean on every row, `x(0) = pv[0]`, `x(last) = pv[1]`.
struct StepAir;
impl<T> BaseAir<T> for StepAir {
    fn width(&self) -> usize {
        2
    }
    fn num_public_values(&self) -> usize {
        2
    }
}
impl<AB: AirBuilder> Air<AB> for StepAir {
    fn eval(&self, b: &mut AB) {
        let main = b.main();
        let (cur, next) = (main.current_slice(), main.next_slice());
        let (x, s, x1) = (cur[0], cur[1], next[0]);
        let pv = b.public_values();
        let (p0, p1) = (pv[0], pv[1]);
        b.assert_bool(s);
        b.when_transition().assert_eq(x1, x + s + s);
        b.when_first_row().assert_eq(x, p0);
        b.when_last_row().assert_eq(x, p1);
    }
}

fn step_trace(rows: usize, seed: u64) -> (RowMajorMatrix<M>, Vec<M>) {
    let mut v = Vec::with_capacity(2 * rows);
    let mut x = 7u32;
    let mut z = seed | 1;
    for _ in 0..rows {
        z ^= z << 13;
        z ^= z >> 7;
        z ^= z << 17;
        let s = (z & 1) as u32;
        v.push(m(x));
        v.push(m(s));
        x += 2 * s;
    }
    let last = v[2 * (rows - 1)];
    (RowMajorMatrix::new(v, 2), vec![m(7), last])
}

/// Three columns, degree 4 on every row and degree 3 with the next row:
/// `c = a^2 b^2`, `a' = a b + c`, `b' = b + 1`.
struct PolyAir;
impl<T> BaseAir<T> for PolyAir {
    fn width(&self) -> usize {
        3
    }
    fn num_public_values(&self) -> usize {
        1
    }
}
impl<AB: AirBuilder> Air<AB> for PolyAir {
    fn eval(&self, b: &mut AB) {
        let main = b.main();
        let (cur, next) = (main.current_slice(), main.next_slice());
        let (a, bb, c, a1, b1) = (cur[0], cur[1], cur[2], next[0], next[1]);
        let pv = b.public_values()[0];
        let ab: AB::Expr = a * bb;
        b.assert_eq(c, ab.clone() * ab.clone());
        b.when_transition().assert_eq(a1, ab * c + c);
        b.when_transition().assert_eq(b1, bb + AB::Expr::ONE);
        b.when_first_row().assert_eq(bb, pv);
    }
}

fn poly_trace(rows: usize) -> (RowMajorMatrix<M>, Vec<M>) {
    let mut v = Vec::with_capacity(3 * rows);
    let (mut a, mut b) = (m(3), m(11));
    for _ in 0..rows {
        let c = a * a * b * b;
        v.extend([a, b, c]);
        a = a * b * c + c;
        b += M::ONE;
    }
    (RowMajorMatrix::new(v, 3), vec![m(11)])
}

#[test]
fn step_and_poly_airs() {
    for (name, rows) in [("StepAir", 256usize), ("StepAir", 1024)] {
        let (t, k) = compile(&StepAir, rows, Params::auto()).unwrap();
        let (good, pv) = step_trace(rows, 5);
        let mut bad = good.clone();
        bad.values[2 * 30 + 1] = m(2);
        agree(&StepAir, &t, &k, &good, &pv);
        agree(&StepAir, &t, &k, &bad, &pv);
        if rows == 256 {
            end_to_end(name, &t, &k, &good, &bad, &pv);
        }
    }
    let rows = 1024;
    let (t, k) = compile(&PolyAir, rows, Params::auto()).unwrap();
    let (good, pv) = poly_trace(rows);
    let mut bad = good.clone();
    bad.values[3 * 500 + 2] += M::ONE;
    agree(&PolyAir, &t, &k, &good, &pv);
    agree(&PolyAir, &t, &k, &bad, &pv);
    end_to_end("PolyAir", &t, &k, &good, &bad, &pv);
}

/// Periodic columns and public boundary cells: `y' = y + k` on transitions
/// with `k` a periodic column of period 4, `z = y * w` with `w` a periodic
/// column of period 1 (a constant), `y(0) = pv[0]` and `y(last) = pv[1]`
/// through `public_boundary_io` rather than constraints.
struct PeriodicAir {
    io: Vec<p3_air::BoundaryPublic>,
}
impl PeriodicAir {
    fn new() -> Self {
        use p3_air::{BoundaryEnd, BoundaryPublic};
        PeriodicAir { io: vec![BoundaryPublic::new(0, BoundaryEnd::First, 0), BoundaryPublic::new(0, BoundaryEnd::Last, 1)] }
    }
}
impl BaseAir<M> for PeriodicAir {
    fn width(&self) -> usize {
        2
    }
    fn num_public_values(&self) -> usize {
        2
    }
    fn num_periodic_columns(&self) -> usize {
        2
    }
    fn periodic_columns(&self) -> std::borrow::Cow<'_, [Vec<M>]> {
        std::borrow::Cow::Owned(vec![vec![m(3), m(0), m(5), m(1)], vec![m(7)]])
    }
    fn public_boundary_io(&self) -> &[p3_air::BoundaryPublic] {
        &self.io
    }
}
impl<AB: AirBuilder<F = M>> Air<AB> for PeriodicAir {
    fn eval(&self, b: &mut AB) {
        let main = b.main();
        let (y, z, y1) = (main.current_slice()[0], main.current_slice()[1], main.next_slice()[0]);
        let per = b.periodic_values().to_vec();
        let (k, w): (AB::Expr, AB::Expr) = (per[0].into(), per[1].into());
        b.when_transition().assert_eq(y1, y + k);
        b.assert_eq(z, w * y);
    }
}

fn periodic_trace(rows: usize) -> (RowMajorMatrix<M>, Vec<M>) {
    let ks = [3u32, 0, 5, 1];
    let mut v = Vec::new();
    let mut y = m(10);
    for r in 0..rows {
        v.extend([y, y * m(7)]);
        y += m(ks[r % 4]);
    }
    let last = v[2 * (rows - 1)];
    (RowMajorMatrix::new(v, 2), vec![m(10), last])
}

#[test]
fn periodic_and_boundary_air() {
    let air = PeriodicAir::new();
    let rows = 1024;
    let (t, k) = compile(&air, rows, Params::auto()).unwrap();
    let (good, pv) = periodic_trace(rows);
    assert!(p3_failing_rows(&air, &good, &pv).is_empty());
    let mut bad = good.clone();
    bad.values[2 * 601] += M::ONE;
    bad.values[2 * 602] += M::ONE;
    bad.values[2 * 603 + 1] += M::ONE;
    agree(&air, &t, &k, &good, &pv);
    agree(&air, &t, &k, &bad, &pv);
    // A wrong boundary value fails at the last row in both checkers.
    let (_, f) = agree(&air, &t, &k, &good, &[pv[0], pv[1] + M::ONE]);
    assert_eq!(f, 1);
    let (_, f) = agree(&air, &t, &k, &good, &[pv[0] + M::ONE, pv[1]]);
    assert_eq!(f, 1);
    end_to_end("PeriodicAir", &t, &k, &good, &bad, &pv);
}

struct BitsAir;
impl<T> BaseAir<T> for BitsAir {
    fn width(&self) -> usize {
        1
    }
    fn assumes_boolean_trace(&self) -> bool {
        true
    }
}
impl<AB: AirBuilder> Air<AB> for BitsAir {
    fn eval(&self, _: &mut AB) {}
}

#[test]
fn boolean_trace_air_refused() {
    let e = translate(&BitsAir, 256).err().unwrap();
    println!("BitsAir refused: {e}");
}

/// A random AIR: a list of operations over the current and next rows,
/// public values and constants, and constraints with random selectors.
#[derive(Clone)]
enum Op {
    Cur(usize),
    Next(usize),
    Pub(usize),
    Const(u32),
    Add(usize, usize),
    Sub(usize, usize),
    Mul(usize, usize),
    Neg(usize),
}
struct RandAir {
    width: usize,
    npub: usize,
    ops: Vec<Op>,
    cons: Vec<(u8, usize)>,
}
impl<T> BaseAir<T> for RandAir {
    fn width(&self) -> usize {
        self.width
    }
    fn num_public_values(&self) -> usize {
        self.npub
    }
}
impl<AB: AirBuilder> Air<AB> for RandAir {
    fn eval(&self, b: &mut AB) {
        let main = b.main();
        let (cur, next) = (main.current_slice().to_vec(), main.next_slice().to_vec());
        let pv = b.public_values().to_vec();
        let mut v: Vec<AB::Expr> = Vec::new();
        for op in &self.ops {
            let e: AB::Expr = match op {
                Op::Cur(i) => cur[*i].into(),
                Op::Next(i) => next[*i].into(),
                Op::Pub(i) => pv[*i].into(),
                Op::Const(k) => AB::Expr::from_u32(*k),
                Op::Add(a, c) => v[*a].clone() + v[*c].clone(),
                Op::Sub(a, c) => v[*a].clone() - v[*c].clone(),
                Op::Mul(a, c) => v[*a].clone() * v[*c].clone(),
                Op::Neg(a) => -v[*a].clone(),
            };
            v.push(e);
        }
        for (sel, i) in &self.cons {
            let e = v[*i].clone();
            match sel {
                0 => b.assert_zero(e),
                1 => b.when_first_row().assert_zero(e),
                2 => b.when_last_row().assert_zero(e),
                3 => b.when_transition().assert_zero(e),
                _ => {
                    let s = v[(*i) / 2].clone();
                    b.when(s).assert_zero(e)
                }
            }
        }
    }
}

struct Rng(u64);
impl Rng {
    fn u(&mut self) -> u64 {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        self.0
    }
    fn below(&mut self, n: u64) -> u64 {
        self.u() % n
    }
}

fn rand_air(seed: u64) -> RandAir {
    let mut r = Rng(seed.wrapping_mul(0x2545_f491_4f6c_dd1d) | 1);
    let width = 1 + r.below(8) as usize;
    let npub = r.below(3) as usize;
    let mut ops = Vec::new();
    for _ in 0..3 + r.below(25) {
        let l = ops.len() as u64;
        let op = match r.below(if l < 2 { 4 } else { 11 }) {
            0 | 1 => Op::Cur(r.below(width as u64) as usize),
            2 => Op::Next(r.below(width as u64) as usize),
            3 if npub > 0 => Op::Pub(r.below(npub as u64) as usize),
            3 => Op::Const(r.below(4) as u32),
            4 | 5 => Op::Add(r.below(l) as usize, r.below(l) as usize),
            6 | 7 => Op::Sub(r.below(l) as usize, r.below(l) as usize),
            8 | 9 => Op::Mul(r.below(l) as usize, r.below(l) as usize),
            _ => Op::Neg(r.below(l) as usize),
        };
        ops.push(op);
    }
    let cons = (0..1 + r.below(6)).map(|_| (r.below(5) as u8, r.below(ops.len() as u64) as usize)).collect();
    RandAir { width, npub, ops, cons }
}

#[test]
fn random_airs_agree() {
    let rows = 1024;
    let (mut n_airs, mut sat, mut unsat) = (0, 0, 0);
    for seed in 0..220u64 {
        let air = rand_air(seed);
        let (t, k) = match compile(&air, rows, Params::auto()) {
            Ok(x) => x,
            Err(e) => panic!("seed {seed}: {e}"),
        };
        let mut r = Rng(seed + 17);
        let alpha = 1 + r.below(2);
        for _ in 0..2 {
            let v: Vec<M> = (0..rows * air.width).map(|_| m(r.below(alpha + 1) as u32)).collect();
            let mt = RowMajorMatrix::new(v, air.width);
            let pv: Vec<M> = (0..air.npub).map(|_| m(r.below(alpha + 1) as u32)).collect();
            let (s, f) = agree(&air, &t, &k, &mt, &pv);
            sat += s;
            unsat += f;
        }
        n_airs += 1;
    }
    println!("random Plonky3 AIRs: {n_airs}, rows compared {} ({sat} satisfying, {unsat} not)", sat + unsat);
    assert!(sat > 10_000 && unsat > 10_000);
}

/// Plonky3's Poseidon2 AIR over Mersenne-31, width 16, S-box degree 5, four
/// half full rounds and 14 partial rounds, without S-box registers (158
/// columns) and with one register per S-box (300 columns).
#[test]
fn poseidon2_air() {
    use p3_mersenne_31::GenericPoseidon2LinearLayersMersenne31 as L;
    use p3_poseidon2_air::{num_cols, Poseidon2Air, RoundConstants};
    let mut r = Rng(42);
    let mut rc = || m(r.below(0x7fff_ffff) as u32);
    let consts = RoundConstants::<M, 16, 4, 14>::new(
        std::array::from_fn(|_| std::array::from_fn(|_| rc())),
        std::array::from_fn(|_| rc()),
        std::array::from_fn(|_| std::array::from_fn(|_| rc())),
    );
    let air0 = Poseidon2Air::<M, L, 16, 5, 0, 4, 14>::new(consts.clone());
    println!("Poseidon2Air<16, 5, 0, 4, 14>: {} columns", num_cols::<16, 5, 0, 4, 14>());
    let rows = 256;
    match compile(&air0, rows, Params::auto()) {
        Ok((t, k)) => {
            let good = air0.generate_random_trace_rows(rows, 0);
            let mut bad = good.clone();
            bad.values[40 * t.columns.len() + 20] += M::ONE;
            agree(&air0, &t, &k, &good, &[]);
            agree(&air0, &t, &k, &bad, &[]);
            // Over the one-transaction budget, but it registers under the
            // format's rules, so the prover and the core still run.
            assert!(!k.report.fits_one_transaction);
            end_to_end("Poseidon2Air<16, 5, 0, 4, 14>", &t, &k, &good, &bad, &[]);
        }
        Err(e) => println!("Poseidon2Air<16, 5, 0, 4, 14> refused: {e}"),
    }
    let air1 = Poseidon2Air::<M, L, 16, 5, 1, 4, 14>::new(consts);
    println!("Poseidon2Air<16, 5, 1, 4, 14>: {} columns", num_cols::<16, 5, 1, 4, 14>());
    let e = compile(&air1, rows, Params::auto()).err().expect("301 columns do not fit");
    println!("Poseidon2Air<16, 5, 1, 4, 14> refused: {e}");
}

#[test]
fn keccak_and_blake3_refused() {
    let rows = 256;
    let e = compile(&p3_keccak_air::KeccakAir {}, rows, Params::auto()).err().expect("Keccak does not fit");
    println!("KeccakAir ({} columns) refused: {e}", p3_keccak_air::NUM_KECCAK_COLS);
    let e = compile(&p3_blake3_air::Blake3Air {}, rows, Params::auto()).err().expect("Blake3 does not fit");
    println!("Blake3Air ({} columns) refused: {e}", p3_blake3_air::NUM_BLAKE3_COLS);
}

#[test]
fn inadmissible_row_counts() {
    for rows in [128usize, 512, 100] {
        let e = translate(&FibonacciAir {}, rows).err().unwrap();
        println!("{rows} rows: {e}");
    }
}

#[allow(dead_code)]
fn _bounds<A: Air<SymbolicAirBuilder<M>>>(_: &A) {}
#[allow(dead_code)]
fn _canon(x: M) -> u32 {
    x.as_canonical_u32()
}
