//! Seeded version-2 prefix masking. The guard is for the fixed-tape
//! experiment in solmath-stark/ZK-DESIGN.md.
use crate::air::{concat, try_build_helpers, AirEvaluator, AirProveError, AirRandomness};
use crate::poly::{eq_table, eval_poly, lift, ood_basis, row_of_raw, to_coeffs_raw};
use crate::prove::{prove_typed, BuildC2, TypedProveInput};
use crate::{Config, GuardInput, ProveError, ProverZk, SaltSeeds, F};
use solmath_stark::config::MAX_DIGITS;
use solmath_stark::domain::{correction, doublem, line_node, mulm};
use solmath_stark::field::QuinticCirclePoint;
use solmath_stark::points::opening_point;
use solmath_stark::{field::ordinary_sample_f, Digest32, RowOffset};
use solmath_stark_air::{builder::Desc, Air};

fn draw_block<H: Digest32>(hash: H, seed: &[u8; 32], col: usize, row: usize, i: u8) -> [u8; 32] {
    let cb = [col as u8];
    let rb = (row as u32).to_le_bytes();
    let ib = [i];
    hash.digest(&[b"ASPIS-STARK:PREFIX:2", seed, &cb, &rb, &ib])
}

// Each column has its own stream, including U,V and D. Base cells use
// coordinate zero of an exactly sampled quintic. Fail on counter exhaustion.
fn draw<H: Digest32>(hash: H, seed: &[u8; 32], col: usize, row: usize) -> Result<F, ProveError> {
    let mut i = 0u32;
    let mut found = false;
    let mut out = F::ZERO;
    while i < 256 && !found {
        let b = draw_block(hash, seed, col, row, i as u8);
        if crate::mask::below_limit(&b) {
            out = ordinary_sample_f(&b);
            found = true;
        }
        i += 1;
    }
    if found {
        Ok(out)
    } else {
        Err(ProveError::Rejected)
    }
}

fn clear_bool_range(dst: &mut [bool], a: usize, b: usize) {
    let mut r = a;
    while r < b {
        dst[r] = false;
        r += 1;
    }
}

fn padding_from_intervals(ivs: &[(u32, u32)], extra: usize, rows: usize) -> Vec<bool> {
    let mut free = vec![true; rows];
    let mut i = 0usize;
    while i < ivs.len() {
        let (a, b) = ivs[i];
        clear_bool_range(&mut free, a as usize, b as usize + extra);
        i += 1;
    }
    free
}

fn padding(air: &Air, rows: usize) -> Vec<bool> {
    let extra = air.reserve_next() as usize;
    let ivs = air.intervals();
    padding_from_intervals(&ivs, extra, rows)
}

struct Mask {
    free: Vec<bool>,
    rows: usize,
    width: usize,
    coefficients: Vec<F>,
}

fn push_x_powers(w: &mut Vec<F>, x: F, width: usize) {
    let mut p = F::ONE;
    let mut j = 0usize;
    while j < width {
        w.push(p);
        p = p.mul(x);
        j += 1;
    }
}

impl ProverZk for Mask {
    fn mask_sum(&self) -> F {
        let count = self.coefficients.len() / self.width;
        let mut sum = F::ZERO;
        let mut c = 0usize;
        while c < count {
            let p = &self.coefficients[c * self.width..(c + 1) * self.width];
            sum = sum.add(p[0]).add(eval_poly(p, F::ONE));
            c += 1;
        }
        sum.mul(lift((self.rows / 2) as u32))
    }

    fn mask_at(&self, x: &[F]) -> F {
        let chunks = self.coefficients.len() / self.width;
        let count = if chunks < x.len() { chunks } else { x.len() };
        let mut sum = F::ZERO;
        let mut c = 0usize;
        while c < count {
            let p = &self.coefficients[c * self.width..(c + 1) * self.width];
            sum = sum.add(eval_poly(p, x[c]));
            c += 1;
        }
        sum
    }

    fn mask_weights(&self, alpha: &[F]) -> Vec<F> {
        let mut w = vec![F::ZERO; self.rows - self.coefficients.len()];
        let mut i = 0usize;
        while i < alpha.len() {
            push_x_powers(&mut w, alpha[i], self.width);
            i += 1;
        }
        w
    }

    fn boundary_weights(&self) -> Vec<F> {
        vec![F::ZERO; self.rows]
    }

    fn guard(&self, inp: &GuardInput<'_>) -> Result<bool, ProveError> {
        let i = inp.cfg.base_cols + inp.cfg.c2_ext_cols - 2;
        let (u, v) = (inp.g[i], inp.g[i + 1]);
        if u.lo.mul(v.hi) == u.hi.mul(v.lo) {
            return Ok(false);
        }
        let r = ranks(inp, &self.mask_weights(inp.alpha), &self.free);
        Ok(r.base == r.base_required && r.spare == r.spare_required)
    }
}

fn alloc_empty_basis(height: usize) -> Vec<Vec<F>> {
    let mut out = Vec::with_capacity(height);
    let mut i = 0usize;
    while i < height {
        out.push(Vec::new());
        i += 1;
    }
    out
}

fn scale_tail_f(v: &mut [F], start: usize, inv: F) {
    let mut j = start;
    while j < v.len() {
        v[j] = v[j].mul(inv);
        j += 1;
    }
}

fn sub_scaled_tail_f(v: &mut [F], pivot: &[F], start: usize, a: F) {
    let n = if v.len() < pivot.len() { v.len() } else { pivot.len() };
    let mut j = start;
    while j < n {
        v[j] = v[j].sub(a.mul(pivot[j]));
        j += 1;
    }
}

struct RankBasis {
    basis: Vec<Vec<F>>,
    rank: usize,
    height: usize,
}

impl RankBasis {
    fn new(height: usize) -> RankBasis {
        RankBasis {
            basis: alloc_empty_basis(height),
            rank: 0,
            height,
        }
    }

    fn insert(&mut self, mut v: Vec<F>) -> bool {
        let mut done = false;
        let mut i = 0usize;
        while i < self.height && !done {
            let a = v[i];
            if a != F::ZERO {
                if self.basis[i].is_empty() {
                    let inv = a.try_inv().expect("nonzero pivot");
                    scale_tail_f(&mut v, i, inv);
                    self.basis[i] = v.clone();
                    self.rank += 1;
                    done = true;
                } else {
                    sub_scaled_tail_f(&mut v, &self.basis[i], i, a);
                }
            }
            i += 1;
        }
        self.rank == self.height
    }
}

#[cfg(test)]
fn rank(cols: impl Iterator<Item = Vec<F>>, height: usize) -> usize {
    let mut rb = RankBasis::new(height);
    for v in cols {
        if rb.insert(v) {
            return rb.rank;
        }
    }
    rb.rank
}

#[derive(Debug)]
struct Ranks {
    base: usize,
    base_required: usize,
    spare: usize,
    spare_required: usize,
}

#[derive(Clone, Copy)]
struct RankPoints {
    num_points: usize,
    p0: RowOffset,
    p1: RowOffset,
    p2: RowOffset,
    p3: RowOffset,
}

impl RankPoints {
    fn from_config(cfg: &Config) -> RankPoints {
        RankPoints {
            num_points: cfg.num_points,
            p0: cfg.points[0],
            p1: cfg.points[1],
            p2: cfg.points[2],
            p3: cfg.points[3],
        }
    }

    fn at(&self, p: usize) -> RowOffset {
        match p {
            0 => self.p0,
            1 => self.p1,
            2 => self.p2,
            _ => self.p3,
        }
    }
}

fn build_ordinary_tables(rp: RankPoints, n: usize, alpha: &[F]) -> Vec<Vec<F>> {
    let mut ordinary = Vec::with_capacity(rp.num_points);
    let mut p = 0usize;
    while p < rp.num_points {
        let mut x = vec![F::ZERO; n];
        opening_point(rp.at(p), alpha, &mut x);
        ordinary.push(eq_table(&x));
        p += 1;
    }
    ordinary
}

fn build_ood_tables(ood: &[QuinticCirclePoint], n: usize) -> (Vec<Vec<F>>, Vec<F>) {
    let mut bases = Vec::with_capacity(ood.len());
    let mut ys = Vec::with_capacity(ood.len());
    let mut i = 0usize;
    while i < ood.len() {
        let z = ood[i];
        bases.push(ood_basis(z.x, n));
        ys.push(z.y);
        i += 1;
    }
    (bases, ys)
}

fn build_query_factors(u: u32, corr: Option<(u32, u32)>, n: usize) -> Vec<u32> {
    let count = n - 2;
    let mut t = line_node(u as usize, corr);
    let mut factors = Vec::with_capacity(count);
    let mut i = 0usize;
    while i < count {
        factors.push(t);
        t = doublem(t);
        i += 1;
    }
    factors
}

fn build_all_nodes(queries: &[u32], corr: Option<(u32, u32)>, n: usize) -> Vec<Vec<u32>> {
    let mut nodes = Vec::with_capacity(queries.len());
    let mut i = 0usize;
    while i < queries.len() {
        nodes.push(build_query_factors(queries[i], corr, n));
        i += 1;
    }
    nodes
}

fn push_rank_f(v: &mut Vec<F>, x: F, base: bool) {
    if base {
        v.push(lift(x.0[0]));
        v.push(lift(x.0[1]));
        v.push(lift(x.0[2]));
        v.push(lift(x.0[3]));
        v.push(lift(x.0[4]));
    } else {
        v.push(x);
    }
}

fn eval_node_term(factors: &[u32], j: usize) -> u32 {
    let mut term = 1u32;
    let mut i = 0usize;
    while i < factors.len() {
        if (j >> (2 + i)) & 1 != 0 {
            term = mulm(term, factors[i]);
        }
        i += 1;
    }
    term
}

fn rotate_right_f(src: &[F], k: usize) -> Vec<F> {
    let len = src.len();
    let split = len - k;
    let mut out = Vec::with_capacity(len);
    let mut i = split;
    while i < len {
        out.push(src[i]);
        i += 1;
    }
    let mut j = 0usize;
    while j < split {
        out.push(src[j]);
        j += 1;
    }
    out
}

fn push_ood_rank_entries(
    ood_bases: &[Vec<F>],
    ood_ys: &[F],
    j: usize,
    base: bool,
    v: &mut Vec<F>,
) {
    let half_j = j / 2;
    let odd = (j & 1) != 0;
    let mut di = 0usize;
    while di < ood_bases.len() {
        let x = ood_bases[di][half_j];
        let y = ood_ys[di];
        let val = if odd { x.mul(y) } else { x };
        push_rank_f(v, val, base);
        di += 1;
    }
}

fn push_node_rank_entries(nodes: &[Vec<u32>], j: usize, v: &mut Vec<F>) {
    let mut ni = 0usize;
    while ni < nodes.len() {
        let term = eval_node_term(&nodes[ni], j);
        let mut block = [F::ZERO; 4];
        block[j & 3] = lift(term);
        v.push(block[0]);
        v.push(block[1]);
        v.push(block[2]);
        v.push(block[3]);
        ni += 1;
    }
}

fn build_rank_column(
    digits: usize,
    tau: &[u8; MAX_DIGITS],
    ordinary: &[Vec<F>],
    ood_bases: &[Vec<F>],
    ood_ys: &[F],
    nodes: &[Vec<u32>],
    mask: &[F],
    j: usize,
    base: bool,
    cap: usize,
) -> Vec<F> {
    let mut v = Vec::with_capacity(cap);
    let r = row_of_raw(digits, tau, j);
    let mut oi = 0usize;
    while oi < ordinary.len() {
        push_rank_f(&mut v, ordinary[oi][r], base);
        oi += 1;
    }
    push_ood_rank_entries(ood_bases, ood_ys, j, base, &mut v);
    if base {
        push_rank_f(&mut v, mask[j], true);
    }
    push_node_rank_entries(nodes, j, &mut v);
    rotate_right_f(&v, 4 * nodes.len())
}

fn compute_base_rank(
    rows: usize,
    digits: usize,
    tau: &[u8; MAX_DIGITS],
    ordinary: &[Vec<F>],
    ood_bases: &[Vec<F>],
    ood_ys: &[F],
    nodes: &[Vec<u32>],
    mask: &[F],
    padding: &[bool],
    base_required: usize,
) -> usize {
    let mut rb = RankBasis::new(base_required);
    let mut full = base_required == 0;
    let mut j = rows;
    while j > 0 && !full {
        j -= 1;
        if padding[row_of_raw(digits, tau, j)] {
            let col = build_rank_column(
                digits,
                tau,
                ordinary,
                ood_bases,
                ood_ys,
                nodes,
                mask,
                j,
                true,
                base_required,
            );
            full = rb.insert(col);
        }
    }
    rb.rank
}

fn compute_spare_rank(
    spare_end: usize,
    digits: usize,
    tau: &[u8; MAX_DIGITS],
    ordinary: &[Vec<F>],
    ood_bases: &[Vec<F>],
    ood_ys: &[F],
    nodes: &[Vec<u32>],
    mask: &[F],
    spare_required: usize,
) -> usize {
    let mut rb = RankBasis::new(spare_required);
    let mut full = spare_required == 0;
    let mut j = 0usize;
    while j < spare_end && !full {
        let col = build_rank_column(
            digits,
            tau,
            ordinary,
            ood_bases,
            ood_ys,
            nodes,
            mask,
            j,
            false,
            spare_required,
        );
        full = rb.insert(col);
        j += 1;
    }
    rb.rank
}

fn ranks(inp: &GuardInput<'_>, mask: &[F], padding: &[bool]) -> Ranks {
    let cfg = inp.cfg;
    let n = cfg.log_rows as usize;
    let rows = 1usize << n;
    let spare_end = rows - n * (cfg.sumcheck_degree + 1);
    let digits = cfg.digits();
    let tau = cfg.tau;
    let rp = RankPoints::from_config(cfg);
    let ordinary = build_ordinary_tables(rp, n, inp.alpha);
    let (ood_bases, ood_ys) = build_ood_tables(inp.ood, n);
    let corr = correction(cfg.log_rows + cfg.log_blowup);
    let nodes = build_all_nodes(inp.queries, corr, n);
    let s = ordinary.len() + ood_bases.len();
    let base_required = 5 * (s + 1) + 4 * nodes.len();
    let spare_required = s + 4 * nodes.len();
    let base = compute_base_rank(
        rows,
        digits,
        &tau,
        &ordinary,
        &ood_bases,
        &ood_ys,
        &nodes,
        mask,
        padding,
        base_required,
    );
    let spare = compute_spare_rank(
        spare_end,
        digits,
        &tau,
        &ordinary,
        &ood_bases,
        &ood_ys,
        &nodes,
        mask,
        spare_required,
    );
    Ranks {
        base,
        base_required,
        spare,
        spare_required,
    }
}

fn check_col_canonical_u32(col: &[u32]) -> bool {
    let mut ok = true;
    let mut i = 0usize;
    while i < col.len() && ok {
        if col[i] >= 0x7fff_ffff {
            ok = false;
        }
        i += 1;
    }
    ok
}

fn validate_prefix_base_cols(
    base: &[Vec<u32>],
    expected_cols: usize,
    rows: usize,
) -> Result<(), ProveError> {
    if base.len() != expected_cols {
        return Err(ProveError::Shape);
    }
    let mut shape_ok = true;
    let mut i = 0usize;
    while i < base.len() && shape_ok {
        if base[i].len() != rows {
            shape_ok = false;
        }
        i += 1;
    }
    if !shape_ok {
        return Err(ProveError::Shape);
    }
    let mut canon_ok = true;
    let mut j = 0usize;
    while j < base.len() && canon_ok {
        if !check_col_canonical_u32(&base[j]) {
            canon_ok = false;
        }
        j += 1;
    }
    if canon_ok {
        Ok(())
    } else {
        Err(ProveError::NonCanonical)
    }
}

fn pad_one_base_col<H: Digest32>(
    hash: H,
    seed: &[u8; 32],
    col_idx: usize,
    src: &[u32],
    free: &[bool],
) -> Result<Vec<u32>, ProveError> {
    let mut col = Vec::with_capacity(src.len());
    let mut err: Option<ProveError> = None;
    let mut r = 0usize;
    while r < src.len() && err.is_none() {
        if free[r] {
            match draw(hash, seed, col_idx, r) {
                Ok(v) => {
                    col.push(v.0[0]);
                }
                Err(e) => {
                    err = Some(e);
                }
            }
        } else {
            col.push(src[r]);
        }
        r += 1;
    }
    match err {
        Some(e) => Err(e),
        None => Ok(col),
    }
}

fn pad_base_cols<H: Digest32>(
    hash: H,
    seed: &[u8; 32],
    base: &[Vec<u32>],
    free: &[bool],
) -> Result<Vec<Vec<u32>>, ProveError> {
    let mut padded = Vec::with_capacity(base.len());
    let mut err: Option<ProveError> = None;
    let mut i = 0usize;
    while i < base.len() && err.is_none() {
        match pad_one_base_col(hash, seed, i, &base[i], free) {
            Ok(col) => padded.push(col),
            Err(e) => err = Some(e),
        }
        i += 1;
    }
    match err {
        Some(e) => Err(e),
        None => Ok(padded),
    }
}

fn draw_d_col<H: Digest32>(
    hash: H,
    seed: &[u8; 32],
    col_idx: usize,
    rows: usize,
) -> Result<Vec<F>, ProveError> {
    let mut d = Vec::with_capacity(rows);
    let mut err: Option<ProveError> = None;
    let mut r = 0usize;
    while r < rows && err.is_none() {
        match draw(hash, seed, col_idx, r) {
            Ok(v) => d.push(v),
            Err(e) => err = Some(e),
        }
        r += 1;
    }
    match err {
        Some(e) => Err(e),
        None => Ok(d),
    }
}

fn lift_u32_col(src: &[u32]) -> Vec<F> {
    let mut out = Vec::with_capacity(src.len());
    let mut i = 0usize;
    while i < src.len() {
        out.push(lift(src[i]));
        i += 1;
    }
    out
}

fn lift_u32_cols(src: &[Vec<u32>]) -> Vec<Vec<F>> {
    let mut out = Vec::with_capacity(src.len());
    let mut i = 0usize;
    while i < src.len() {
        out.push(lift_u32_col(&src[i]));
        i += 1;
    }
    out
}

fn alloc_zero_f_cols(count: usize, rows: usize) -> Vec<Vec<F>> {
    let mut out = Vec::with_capacity(count);
    let mut i = 0usize;
    while i < count {
        out.push(vec![F::ZERO; rows]);
        i += 1;
    }
    out
}

fn pad_one_c2_col<H: Digest32>(
    hash: H,
    seed: &[u8; 32],
    col_idx: usize,
    pad_all: bool,
    col: &mut [F],
    free: &[bool],
) -> Result<(), ProveError> {
    let mut err: Option<ProveError> = None;
    let mut r = 0usize;
    while r < col.len() && err.is_none() {
        if pad_all || free[r] {
            match draw(hash, seed, col_idx, r) {
                Ok(v) => {
                    col[r] = v;
                }
                Err(e) => {
                    err = Some(e);
                }
            }
        }
        r += 1;
    }
    match err {
        Some(e) => Err(e),
        None => Ok(()),
    }
}

fn pad_c2_cols<H: Digest32>(
    hash: H,
    seed: &[u8; 32],
    base_cols: usize,
    c2_ext_cols: usize,
    c2: &mut [Vec<F>],
    free: &[bool],
) -> Result<(), ProveError> {
    let mut err: Option<ProveError> = None;
    let mut i = 0usize;
    while i < c2.len() && err.is_none() {
        let pad_all = i >= c2_ext_cols - 2;
        if let Err(e) = pad_one_c2_col(hash, seed, base_cols + i, pad_all, &mut c2[i], free) {
            err = Some(e);
        }
        i += 1;
    }
    match err {
        Some(e) => Err(e),
        None => Ok(()),
    }
}

struct PrefixC2Builder<'a, H: Digest32> {
    air: Air<'a>,
    desc: &'a Desc,
    pubs: &'a [u8],
    padded: &'a [Vec<u32>],
    c1: &'a [Vec<F>],
    free: &'a [bool],
    seed: &'a [u8; 32],
    nch: usize,
    base_cols: usize,
    c2_ext_cols: usize,
    rows: usize,
    hash: H,
}

impl<H: Digest32> BuildC2 for PrefixC2Builder<'_, H> {
    fn build_c2(&self, pre: &[F]) -> Result<Vec<Vec<F>>, ProveError> {
        let mut ch = pre.to_vec();
        ch.resize(self.nch, F::ZERO);
        let mut c2 = if self.air.n_tables == 0 {
            alloc_zero_f_cols(self.c2_ext_cols, self.rows)
        } else {
            let base_f = lift_u32_cols(self.padded);
            try_build_helpers(
                self.desc,
                self.air,
                self.pubs,
                &base_f,
                self.c1,
                self.c2_ext_cols,
                &ch,
            )?
        };
        pad_c2_cols(
            self.hash,
            self.seed,
            self.base_cols,
            self.c2_ext_cols,
            &mut c2,
            self.free,
        )?;
        Ok(c2)
    }
}

/// Static-generic seeded prefix prover without `dyn`, `&[&[u8]]`, `Instant`, or `f64`.
#[allow(clippy::too_many_arguments)]
pub(crate) fn prove_seeded<H: Digest32 + Sync>(
    air: Air<'_>,
    desc: &Desc,
    cfg: &Config,
    pubs: &[u8],
    base: &[Vec<u32>],
    c1_ext: &[Vec<F>],
    seed: &[u8; 32],
    hash: H,
) -> Result<Vec<u8>, AirProveError> {
    use AirProveError::{Description, Prove};
    // The guard and the gate are defined only for the declared configuration.
    if let Err(e) = solmath_stark_air::validate(air.bytes) {
        return Err(Description(e));
    }
    let checked = match solmath_stark_air::view(air.bytes) {
        Ok(v) => v,
        Err(e) => return Err(Description(e)),
    };
    if let Err(e) = solmath_stark_air::register::scope(&checked) {
        return Err(Description(e));
    }
    if let Err(e) = solmath_stark_air::register::scope_lanes(&checked) {
        return Err(Description(e));
    }
    let expected = crate::air::config_from_air(&checked, hash.digest(&[air.bytes]));
    let decoded = match solmath_stark_air::builder::decode(air.bytes) {
        Ok(d) => d,
        Err(e) => return Err(Description(e)),
    };
    if !checked.masked || *cfg != expected || *desc != decoded {
        return Err(Prove(ProveError::Config));
    }
    let air = checked;
    if let Err(e) = solmath_stark_air::eval::check_publics(&air, pubs) {
        return Err(Description(e));
    }
    let rows = 1usize << cfg.log_rows;
    if !c1_ext.is_empty() {
        return Err(Prove(ProveError::Shape));
    }
    if let Err(e) = validate_prefix_base_cols(base, cfg.base_cols, rows) {
        return Err(Prove(e));
    }
    let free = padding(&air, rows);
    let padded = match pad_base_cols(hash, seed, base, &free) {
        Ok(v) => v,
        Err(e) => return Err(Prove(e)),
    };
    let d = match draw_d_col(hash, seed, cfg.cols() - 1, rows) {
        Ok(v) => v,
        Err(e) => return Err(Prove(e)),
    };
    let width = cfg.sumcheck_degree + 1;
    let d_coeffs = to_coeffs_raw(cfg.digits(), &cfg.tau, &d);
    let mask_start = rows - width * cfg.log_rows as usize;
    let mask = Mask {
        free,
        rows,
        width,
        coefficients: d_coeffs[mask_start..].to_vec(),
    };
    let c1 = [d];
    let builder = PrefixC2Builder {
        air,
        desc,
        pubs,
        padded: &padded,
        c1: &c1,
        free: &mask.free,
        seed,
        nch: cfg.num_challenges(),
        base_cols: cfg.base_cols,
        c2_ext_cols: cfg.c2_ext_cols,
        rows,
        hash,
    };
    let eval = AirEvaluator { air };
    let input = TypedProveInput {
        cfg,
        public: pubs,
        eval: &eval,
        base: &padded,
        c1_ext: &c1,
        c2: &builder,
        zk: Some(&mask),
        salts: SaltSeeds::from_seed(hash, seed),
        unchecked: false,
    };
    match prove_typed(&input, hash) {
        Ok(proof) => Ok(proof),
        Err(e) => Err(Prove(e)),
    }
}

#[allow(clippy::too_many_arguments)]
pub(crate) fn prove<H: Digest32 + Sync>(
    air: Air<'_>,
    desc: &Desc,
    cfg: &Config,
    public: &[&[u8]],
    base: &[Vec<u32>],
    c1_ext: &[Vec<F>],
    rnd: &AirRandomness<'_>,
    hash: H,
) -> Result<(Vec<u8>, crate::prove::Timings), AirProveError> {
    let start = crate::portable::Instant::now();
    let AirRandomness::Seed(seed) = rnd else {
        return Err(AirProveError::Prove(ProveError::Config));
    };
    let pubs = concat(public);
    let proof = prove_seeded(air, desc, cfg, &pubs, base, c1_ext, seed, hash)?;
    let mut timing = crate::prove::Timings::default();
    timing.total = start.elapsed().as_secs_f64();
    Ok((proof, timing))
}

#[cfg(test)]
use crate::poly::row_of;
#[cfg(test)]
#[path = "prefix_tests.rs"]
mod tests;
