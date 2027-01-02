//! The semantic transcript rows and the zerocheck sumcheck prover.
//!
//! The summand is the verifier's own constraint value `C(x)`: at every point `x` the prover
//! gathers the multilinear column evaluations at the opening points of `x` and calls the
//! same [`ConstraintEvaluator`] the verifier calls at `alpha`. With ZK the summand is
//! `mask(x) + zeta C(x)`.

use crate::poly::{eq_table, eval_poly, interpolate, mle_at, par_ranges};
use crate::prove::{ProveError, ProverZk};
use crate::F;
use solmath_stark::field::ordinary_sample_f;
use solmath_stark::points::opening_point;
use solmath_stark::{Config, ConstraintEvaluator, Digest32, RowOffset};

pub use solmath_stark::FlatEvaluator;

/// Frames a semantic record `tag || u32le(size) || payload`.
pub fn record(tag: u8, payload: &[u8]) -> Vec<u8> {
    let mut out = Vec::with_capacity(5 + payload.len());
    out.push(tag);
    out.extend_from_slice(&(payload.len() as u32).to_le_bytes());
    out.extend_from_slice(payload);
    out
}

/// Semantic transcript writer (V2 `absorb_sample`).
pub struct SemanticWriter<H: Digest32> {
    pub hash: H,
    pub state: [u8; 32],
    pub bytes: Vec<u8>,
}

impl<H: Digest32> SemanticWriter<H> {
    /// Absorbs the record of `row`, appends it, and returns the row sample.
    pub fn row(&mut self, row: usize, tag: u8, payload: &[u8]) -> F {
        let framed = record(tag, payload);
        let absorbed = self.hash.digest(&[&self.state, &[0, 0xa0 + row as u8], &framed]);
        let block = self.hash.digest(&[&absorbed, &[1]]);
        self.state = self.hash.digest(&[&absorbed, &[2]]);
        self.bytes.extend_from_slice(&framed);
        ordinary_sample_f(&block)
    }
}

#[derive(Clone, Copy)]
struct RoundPoints {
    num_points: usize,
    p0: RowOffset,
    p1: RowOffset,
    p2: RowOffset,
    p3: RowOffset,
}

impl RoundPoints {
    fn from_config(cfg: &Config) -> RoundPoints {
        RoundPoints {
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

fn push_col_mles(cols: &[Vec<F>], eq: &[F], out: &mut Vec<F>) {
    let mut c = 0usize;
    while c < cols.len() {
        out.push(mle_at(&cols[c], eq));
        c += 1;
    }
}

fn claims_at_raw(rp: RoundPoints, cols: &[Vec<F>], x: &[F]) -> Vec<F> {
    let mut out = Vec::with_capacity(rp.num_points * cols.len());
    let mut q = vec![F::ZERO; x.len()];
    let mut p = 0usize;
    while p < rp.num_points {
        opening_point(rp.at(p), x, &mut q);
        let eq = eq_table(&q);
        push_col_mles(cols, &eq, &mut out);
        p += 1;
    }
    out
}

/// Claims of every column at every opening point of `x`, point-major.
pub fn claims_at(cfg: &Config, cols: &[Vec<F>], x: &[F]) -> Vec<F> {
    let rp = RoundPoints::from_config(cfg);
    claims_at_raw(rp, cols, x)
}

fn xor_mask(o: RowOffset) -> u32 {
    match o {
        RowOffset::Xor(m) => m,
        _ => 0,
    }
}

fn vec_contains_u32(v: &[u32], x: u32) -> bool {
    let mut found = false;
    let mut i = 0usize;
    while i < v.len() && !found {
        if v[i] == x {
            found = true;
        }
        i += 1;
    }
    found
}

fn find_u32(v: &[u32], x: u32) -> usize {
    let mut idx = 0usize;
    let mut i = v.len();
    while i > 0 {
        i -= 1;
        if v[i] == x {
            idx = i;
        }
    }
    idx
}

fn build_xor_masks(rp: RoundPoints) -> Vec<u32> {
    let mut masks: Vec<u32> = vec![0];
    let mut p = 0usize;
    while p < rp.num_points {
        if let RowOffset::Xor(m) = rp.at(p) {
            if !vec_contains_u32(&masks, m) {
                masks.push(m);
            }
        }
        p += 1;
    }
    masks
}

fn clone_col_vec(cols: &[Vec<F>]) -> Vec<Vec<F>> {
    let mut out = Vec::with_capacity(cols.len());
    let mut c = 0usize;
    while c < cols.len() {
        out.push(cols[c].clone());
        c += 1;
    }
    out
}

fn init_tables(n_masks: usize, cols: &[Vec<F>]) -> Vec<Vec<Vec<F>>> {
    let mut tables = Vec::with_capacity(n_masks);
    let mut m = 0usize;
    while m < n_masks {
        tables.push(clone_col_vec(cols));
        m += 1;
    }
    tables
}

fn compute_flips(masks: &[u32], bit: usize) -> Vec<bool> {
    let mut out = Vec::with_capacity(masks.len());
    let mut i = 0usize;
    while i < masks.len() {
        out.push((masks[i] >> bit) & 1 == 1);
        i += 1;
    }
    out
}

fn compute_mask_pos(rp: RoundPoints, masks: &[u32]) -> Vec<usize> {
    let mut out = Vec::with_capacity(rp.num_points);
    let mut p = 0usize;
    while p < rp.num_points {
        let pos = match rp.at(p) {
            RowOffset::Next => usize::MAX,
            o => find_u32(masks, xor_mask(o)),
        };
        out.push(pos);
        p += 1;
    }
    out
}

fn build_xlast(prefix: &[F], tf: F, remaining: usize) -> Vec<F> {
    let mut xlast = Vec::with_capacity(prefix.len() + 1 + remaining);
    let mut i = 0usize;
    while i < prefix.len() {
        xlast.push(prefix[i]);
        i += 1;
    }
    xlast.push(tf);
    let mut j = 0usize;
    while j < remaining {
        xlast.push(F::ONE);
        j += 1;
    }
    xlast
}

fn carried_col_dot(col: &[F], eq: &[F], remaining: usize) -> F {
    let mut acc = F::ZERO;
    let mut k = 0usize;
    while k < eq.len() {
        acc = acc.add(eq[k].mul(col[k << remaining]));
        k += 1;
    }
    acc
}

fn compute_carried_range(
    cols: &[Vec<F>],
    eq: &[F],
    remaining: usize,
    lo: usize,
    hi: usize,
) -> Vec<F> {
    let cap = if hi > lo { hi - lo } else { 0 };
    let mut out = Vec::with_capacity(cap);
    let mut c = lo;
    while c < hi {
        out.push(carried_col_dot(&cols[c], eq, remaining));
        c += 1;
    }
    out
}

fn append_f_slice(dst: &mut Vec<F>, src: &[F]) {
    let mut i = 0usize;
    while i < src.len() {
        dst.push(src[i]);
        i += 1;
    }
}

fn flatten_f_parts(parts: &[Vec<F>]) -> Vec<F> {
    let mut total = 0usize;
    let mut p = 0usize;
    while p < parts.len() {
        total += parts[p].len();
        p += 1;
    }
    let mut out = Vec::with_capacity(total);
    let mut q = 0usize;
    while q < parts.len() {
        append_f_slice(&mut out, &parts[q]);
        q += 1;
    }
    out
}

fn compute_carried(
    cols: &[Vec<F>],
    prefix: &[F],
    tf: F,
    n: usize,
    round: usize,
    remaining: usize,
) -> Vec<F> {
    let xlast = build_xlast(prefix, tf, remaining);
    let mut q = vec![F::ZERO; n];
    opening_point(RowOffset::Next, &xlast, &mut q);
    let eq = eq_table(&q[..round + 1]);
    let parts = par_ranges(cols.len(), |lo, hi| {
        compute_carried_range(cols, &eq, remaining, lo, hi)
    });
    flatten_f_parts(&parts)
}

fn fill_bits_suffix(x: &mut [F], round: usize, remaining: usize, b: usize) {
    let mut j = 0usize;
    while j < remaining {
        x[round + 1 + j] = if (b >> (remaining - 1 - j)) & 1 == 1 {
            F::ONE
        } else {
            F::ZERO
        };
        j += 1;
    }
}

fn copy_f_slice(dst: &mut [F], src: &[F]) {
    let mut i = 0usize;
    while i < src.len() {
        dst[i] = src[i];
        i += 1;
    }
}

fn fill_line_claims(
    dst: &mut [F],
    tabs: &[Vec<F>],
    lo_i: usize,
    hi_i: usize,
    tf: F,
) {
    let mut c = 0usize;
    while c < tabs.len() {
        let tab = &tabs[c];
        dst[c] = tab[lo_i].add(tf.mul(tab[hi_i].sub(tab[lo_i])));
        c += 1;
    }
}

fn fill_one_point_claims(
    pt: RowOffset,
    mask_pos_p: usize,
    half: usize,
    b: usize,
    tf: F,
    tables: &[Vec<Vec<F>>],
    flips: &[bool],
    carried: &[F],
    dst: &mut [F],
) {
    match pt {
        RowOffset::Next => {
            if b + 1 < half {
                let bb = b + 1;
                let (lo_i, hi_i) = if flips[0] { (half + bb, bb) } else { (bb, half + bb) };
                fill_line_claims(dst, &tables[0], lo_i, hi_i, tf);
            } else {
                copy_f_slice(dst, carried);
            }
        }
        o => {
            let mi = mask_pos_p;
            let bb = b ^ (xor_mask(o) as usize & (half - 1));
            let (lo_i, hi_i) = if flips[mi] { (half + bb, bb) } else { (bb, half + bb) };
            fill_line_claims(dst, &tables[mi], lo_i, hi_i, tf);
        }
    }
}

fn fill_all_point_claims(
    rp: RoundPoints,
    ncols: usize,
    half: usize,
    b: usize,
    tf: F,
    tables: &[Vec<Vec<F>>],
    flips: &[bool],
    carried: &[F],
    mask_pos: &[usize],
    claims: &mut [F],
) {
    let mut p = 0usize;
    while p < rp.num_points {
        fill_one_point_claims(
            rp.at(p),
            mask_pos[p],
            half,
            b,
            tf,
            tables,
            flips,
            carried,
            &mut claims[p * ncols..(p + 1) * ncols],
        );
        p += 1;
    }
}

#[derive(Clone, Copy)]
struct RangeSum {
    sum: F,
    failed: bool,
}

struct EvalRoundCtx<'a, E, Z> {
    rp: RoundPoints,
    n: usize,
    ncols: usize,
    round: usize,
    remaining: usize,
    half: usize,
    tf: F,
    zeta: F,
    public: &'a [u8],
    eval: &'a E,
    challenges: &'a [F],
    zk: Option<&'a Z>,
    prefix: &'a [F],
    tables: &'a [Vec<Vec<F>>],
    flips: &'a [bool],
    carried: &'a [F],
    mask_pos: &'a [usize],
}

fn eval_round_range_loop<E: FlatEvaluator, Z: ProverZk>(
    rp: RoundPoints,
    n: usize,
    ncols: usize,
    round: usize,
    remaining: usize,
    half: usize,
    tf: F,
    zeta: F,
    public: &[u8],
    eval: &E,
    challenges: &[F],
    zk: Option<&Z>,
    prefix: &[F],
    tables: &[Vec<Vec<F>>],
    flips: &[bool],
    carried: &[F],
    mask_pos: &[usize],
    lo: usize,
    hi: usize,
) -> RangeSum {
    let mut sum = F::ZERO;
    let mut claims = vec![F::ZERO; rp.num_points * ncols];
    let mut x = vec![F::ZERO; n];
    copy_f_slice(&mut x[..round], prefix);
    x[round] = tf;
    let mut failed = false;
    let mut b = lo;
    while b < hi && !failed {
        fill_bits_suffix(&mut x, round, remaining, b);
        fill_all_point_claims(
            rp,
            ncols,
            half,
            b,
            tf,
            tables,
            flips,
            carried,
            mask_pos,
            &mut claims,
        );
        match eval.evaluate_flat(public, &claims, &x, challenges) {
            Ok(c) => {
                let v = match zk {
                    Some(z) => z.mask_at(&x).add(zeta.mul(c)),
                    None => c,
                };
                sum = sum.add(v);
            }
            Err(_) => {
                failed = true;
            }
        }
        b += 1;
    }
    RangeSum { sum, failed }
}

fn eval_round_range<E: FlatEvaluator, Z: ProverZk>(
    ctx: &EvalRoundCtx<'_, E, Z>,
    lo: usize,
    hi: usize,
) -> RangeSum {
    eval_round_range_loop(
        ctx.rp,
        ctx.n,
        ctx.ncols,
        ctx.round,
        ctx.remaining,
        ctx.half,
        ctx.tf,
        ctx.zeta,
        ctx.public,
        ctx.eval,
        ctx.challenges,
        ctx.zk,
        ctx.prefix,
        ctx.tables,
        ctx.flips,
        ctx.carried,
        ctx.mask_pos,
        lo,
        hi,
    )
}

fn sum_f_results(parts: &[RangeSum]) -> Result<F, ProveError> {
    let mut sum = F::ZERO;
    let mut failed = false;
    let mut i = 0usize;
    while i < parts.len() && !failed {
        let p = parts[i];
        if p.failed {
            failed = true;
        } else {
            sum = sum.add(p.sum);
        }
        i += 1;
    }
    if failed {
        Err(ProveError::Evaluator)
    } else {
        Ok(sum)
    }
}

fn eval_round_t<E: FlatEvaluator + Sync, Z: ProverZk + Sync>(
    ctx: &EvalRoundCtx<'_, E, Z>,
) -> Result<F, ProveError> {
    let parts = par_ranges(ctx.half, |lo, hi| eval_round_range(ctx, lo, hi));
    sum_f_results(&parts)
}

fn eval_round_values<E: FlatEvaluator + Sync, Z: ProverZk + Sync>(
    rp: RoundPoints,
    n: usize,
    deg: usize,
    ncols: usize,
    round: usize,
    remaining: usize,
    half: usize,
    zeta: F,
    public: &[u8],
    eval: &E,
    challenges: &[F],
    cols: &[Vec<F>],
    zk: Option<&Z>,
    prefix: &[F],
    tables: &[Vec<Vec<F>>],
    flips: &[bool],
    mask_pos: &[usize],
) -> Result<Vec<F>, ProveError> {
    let mut values = vec![F::ZERO; deg + 1];
    let mut err: Option<ProveError> = None;
    let mut t = 0usize;
    while t <= deg && err.is_none() {
        let tf = F([t as u32, 0, 0, 0, 0]);
        let carried = compute_carried(cols, prefix, tf, n, round, remaining);
        let ctx = EvalRoundCtx {
            rp,
            n,
            ncols,
            round,
            remaining,
            half,
            tf,
            zeta,
            public,
            eval,
            challenges,
            zk,
            prefix,
            tables,
            flips,
            carried: &carried,
            mask_pos,
        };
        match eval_round_t(&ctx) {
            Ok(sum) => {
                values[t] = sum;
            }
            Err(e) => {
                err = Some(e);
            }
        }
        t += 1;
    }
    match err {
        Some(e) => Err(e),
        None => Ok(values),
    }
}

fn sum_poly_coeffs(poly: &[F]) -> F {
    let mut acc = poly[0];
    let mut i = 0usize;
    while i < poly.len() {
        acc = acc.add(poly[i]);
        i += 1;
    }
    acc
}

fn encode_round_payload(poly: &[F], deg: usize) -> Vec<u8> {
    let mut payload = Vec::with_capacity(deg * 20);
    payload.extend_from_slice(&poly[0].to_le_bytes());
    let mut i = 2usize;
    while i < poly.len() {
        payload.extend_from_slice(&poly[i].to_le_bytes());
        i += 1;
    }
    payload
}

fn fold_single_table(tab: &[F], half: usize, rr: F) -> Vec<F> {
    let mut folded = Vec::with_capacity(half);
    let mut b = 0usize;
    while b < half {
        folded.push(tab[b].add(rr.mul(tab[half + b].sub(tab[b]))));
        b += 1;
    }
    folded
}

fn fold_mask_tables(mask_tabs: &mut [Vec<F>], half: usize, rr: F) {
    let mut ci = 0usize;
    while ci < mask_tabs.len() {
        let folded = fold_single_table(&mask_tabs[ci], half, rr);
        mask_tabs[ci] = folded;
        ci += 1;
    }
}

fn fold_tables_for_round(
    masks: &[u32],
    tables: &mut [Vec<Vec<F>>],
    bit: usize,
    half: usize,
    r: F,
) {
    let mut mi = 0usize;
    while mi < masks.len() {
        let flip = (masks[mi] >> bit) & 1 == 1;
        let rr = if flip { F::ONE.sub(r) } else { r };
        fold_mask_tables(&mut tables[mi], half, rr);
        mi += 1;
    }
}

fn run_one_sumcheck_round<H: Digest32, E: FlatEvaluator + Sync, Z: ProverZk + Sync>(
    rp: RoundPoints,
    n: usize,
    deg: usize,
    ncols: usize,
    round: usize,
    zeta: F,
    public: &[u8],
    eval: &E,
    challenges: &[F],
    cols: &[Vec<F>],
    zk: Option<&Z>,
    masks: &[u32],
    tables: &mut [Vec<Vec<F>>],
    prefix: &mut Vec<F>,
    running: &mut F,
    w: &mut SemanticWriter<H>,
    first_row: usize,
    unchecked: bool,
) -> Result<(), ProveError> {
    let remaining = n - 1 - round;
    let half = 1usize << remaining;
    let bit = n - 1 - round;
    let flips = compute_flips(masks, bit);
    let mask_pos = compute_mask_pos(rp, masks);
    let values = eval_round_values(
        rp,
        n,
        deg,
        ncols,
        round,
        remaining,
        half,
        zeta,
        public,
        eval,
        challenges,
        cols,
        zk,
        prefix,
        tables,
        &flips,
        &mask_pos,
    )?;
    let poly = interpolate(&values);
    let boundary = sum_poly_coeffs(&poly);
    if boundary != *running && !unchecked {
        return Err(ProveError::Unsatisfied { round });
    }
    let payload = encode_round_payload(&poly, deg);
    let r = w.row(first_row + round, 2, &payload);
    *running = eval_poly(&poly, r);
    prefix.push(r);
    if round + 1 < n {
        fold_tables_for_round(masks, tables, bit, half, r);
    }
    Ok(())
}

fn prove_rounds_raw<H: Digest32, E: FlatEvaluator + Sync, Z: ProverZk + Sync>(
    rp: RoundPoints,
    n: usize,
    deg: usize,
    public: &[u8],
    eval: &E,
    challenges: &[F],
    cols: &[Vec<F>],
    zk: Option<&Z>,
    initial: F,
    w: &mut SemanticWriter<H>,
    first_row: usize,
    unchecked: bool,
) -> Result<(Vec<F>, F), ProveError> {
    let ncols = cols.len();
    let zeta = if challenges.is_empty() {
        F::ZERO
    } else {
        challenges[challenges.len() - 1]
    };
    let masks = build_xor_masks(rp);
    let mut tables = init_tables(masks.len(), cols);
    let mut prefix: Vec<F> = Vec::with_capacity(n);
    let mut running = initial;
    let mut err: Option<ProveError> = None;
    let mut round = 0usize;
    while round < n && err.is_none() {
        if let Err(e) = run_one_sumcheck_round(
            rp,
            n,
            deg,
            ncols,
            round,
            zeta,
            public,
            eval,
            challenges,
            cols,
            zk,
            &masks,
            &mut tables,
            &mut prefix,
            &mut running,
            w,
            first_row,
            unchecked,
        ) {
            err = Some(e);
        }
        round += 1;
    }
    match err {
        Some(e) => Err(e),
        None => Ok((prefix, running)),
    }
}

/// Static-generic sumcheck prover without `dyn` trait objects or `&[&[u8]]` nested borrows.
pub fn prove_rounds_typed<H: Digest32, E: FlatEvaluator + Sync, Z: ProverZk + Sync>(
    cfg: &Config,
    public: &[u8],
    eval: &E,
    challenges: &[F],
    cols: &[Vec<F>],
    zk: Option<&Z>,
    initial: F,
    w: &mut SemanticWriter<H>,
    first_row: usize,
    unchecked: bool,
) -> Result<(Vec<F>, F), ProveError> {
    let rp = RoundPoints::from_config(cfg);
    let n = cfg.log_rows as usize;
    let deg = cfg.sumcheck_degree;
    prove_rounds_raw(
        rp,
        n,
        deg,
        public,
        eval,
        challenges,
        cols,
        zk,
        initial,
        w,
        first_row,
        unchecked,
    )
}

pub(crate) struct SliceEval<'a, 'c, E: ConstraintEvaluator> {
    pub(crate) cfg: &'a Config<'c>,
    pub(crate) inner: &'a E,
    pub(crate) pieces: &'a [&'a [u8]],
}

impl<E: ConstraintEvaluator> FlatEvaluator for SliceEval<'_, '_, E> {
    fn evaluate_flat(
        &self,
        _public: &[u8],
        claims: &[F],
        point: &[F],
        challenges: &[F],
    ) -> Result<F, solmath_stark::EvalError> {
        self.inner.evaluate(self.cfg, self.pieces, claims, point, challenges)
    }
}

pub(crate) struct DynZkRef<'a>(pub(crate) &'a (dyn ProverZk + Sync));

impl ProverZk for DynZkRef<'_> {
    fn mask_sum(&self) -> F {
        self.0.mask_sum()
    }
    fn mask_at(&self, x: &[F]) -> F {
        self.0.mask_at(x)
    }
    fn mask_weights(&self, alpha: &[F]) -> Vec<F> {
        self.0.mask_weights(alpha)
    }
    fn boundary_weights(&self) -> Vec<F> {
        self.0.boundary_weights()
    }
    fn guard(&self, inp: &crate::prove::GuardInput<'_>) -> Result<bool, ProveError> {
        self.0.guard(inp)
    }
}

/// Runs the `n` sumcheck rounds. Returns `(alpha, final running value)`.
pub fn prove_rounds<H: Digest32, E: ConstraintEvaluator + Sync>(
    cfg: &Config,
    public: &[&[u8]],
    eval: &E,
    challenges: &[F],
    cols: &[Vec<F>],
    zk: Option<&(dyn ProverZk + Sync)>,
    initial: F,
    w: &mut SemanticWriter<H>,
    first_row: usize,
    unchecked: bool,
) -> Result<(Vec<F>, F), ProveError> {
    let wrapped_eval = SliceEval {
        cfg,
        inner: eval,
        pieces: public,
    };
    let wrapped_zk = zk.map(DynZkRef);
    prove_rounds_typed(
        cfg,
        &[],
        &wrapped_eval,
        challenges,
        cols,
        wrapped_zk.as_ref(),
        initial,
        w,
        first_row,
        unchecked,
    )
}
