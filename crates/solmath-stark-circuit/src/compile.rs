//! Compilation of a circuit to a solmath-stark AIR description.
//!
//! Layout chosen by the compiler (AIR-FORMAT.md section 5.1 requires it for
//! registration):
//!
//! * columns: the circuit's columns as base columns in declaration order;
//!   then the C2 columns: the two LogUp helper columns when the circuit has
//!   copy links, otherwise one column that no constraint reads (the verifier
//!   core commits at least one C2 column); then the mask column (one C1
//!   column, filled with random values by the prover);
//! * openings: identity, and successor when a constraint reads `next()` or
//!   the circuit uses the Poseidon2 primitive;
//! * challenges (rule S3): rows 0 to 3 the two copy pairs, row 4 theta, rows
//!   5 to `n + 4` the zerocheck point, row `n + 5` mu, row `n + 6` the mask
//!   challenge;
//! * constraint lanes: constraints with the same row selector are packed four
//!   to a lane with `PMA` (or `PACK4` without a selector); on the Boolean
//!   hypercube every constraint value is an element of M31, so a packed lane
//!   is zero exactly when its four constraints are;
//! * copy links: one LogUp table with one producer and one consumer side per
//!   use of a row (up to four each), one window per linked column, and the
//!   sum term `mu h_1 + mu^2 h_2`.

use crate::circuit::{Applies, Circuit, ScalarBlockDyn};
use crate::codegen::{Gen, ONE, ZERO};
use crate::dag::{Dag, Sel, D};
use solmath_stark_air::builder::{self, Desc, DotTerm, Entry, Instr, Opening, Poseidon2Params, Protocol, Table, Window, IDENTITY, SUCCESSOR};
use solmath_stark_air::ok128;
use std::collections::HashMap;

/// Format limits used by the compiler.
pub const MAX_COLUMNS: usize = 255;
pub const MAX_REGS: usize = 1024;
pub const MAX_DEGREE: u32 = 254;
/// Default bound on `log_rows + log_blowup`, the prover's evaluation domain
/// (the format allows 28). At `2^24` points a base column takes 64 MiB in the prover.
pub const DEFAULT_MAX_LOG_DOMAIN: u8 = 24;

/// Protocol parameters. [`Params::auto`] leaves every field to the tool.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Params {
    /// Base-2 logarithm of the blowup (rate `2^-log_blowup`).
    pub log_blowup: Option<u8>,
    /// Number of fibre queries.
    pub queries: Option<u8>,
    /// Number of out-of-domain points.
    pub ood_points: Option<u8>,
    /// Upper bound on `log_rows + log_blowup` for the automatic choice
    /// (default [`DEFAULT_MAX_LOG_DOMAIN`]).
    pub max_log_domain: Option<u8>,
}

impl Params {
    pub fn auto() -> Params {
        Params::default()
    }
}

/// The protocol configuration chosen for a compiled circuit.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Chosen {
    pub log_rows: u8,
    pub log_blowup: u8,
    pub queries: u8,
    pub ood_points: u8,
    /// Sumcheck round-polynomial degree (the format's degree bound).
    pub sumcheck_degree: u8,
    /// Largest `e` with the registration bound `upper <= 2^-e` (at least 128).
    pub security_bits: u32,
}

/// A registered circuit: description bytes that `solmath_stark_air::register`
/// accepted, with its id and cost report.
#[derive(Clone, Debug)]
pub struct Compiled {
    /// The AIR description (AIR-FORMAT.md).
    pub description: Vec<u8>,
    /// SHA-256 of `description`.
    pub id: [u8; 32],
    pub config: Chosen,
    pub report: crate::report::CostReport,
    /// Structured form of `description`.
    pub desc: Desc,
    /// Number of circuit (base) columns; the helper and mask columns follow.
    pub n_base: usize,
}

/// Why a circuit does not compile or register. `Display` gives a
/// plain-English explanation.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum CompileError {
    /// More committed columns than the format's 255 (including the helper and mask columns the tool adds).
    TooManyColumns { needed: usize, limit: usize },
    /// The constraint degree exceeds what the format tracks.
    DegreeTooHigh { degree: u32, limit: u32 },
    /// The static interpreter ceiling exceeds the 1,400,000 CU limit.
    CeilingOverBudget { ceiling: u64, limit: u64 },
    /// No configuration within the limits passes the 128-bit registration check.
    NoSecureConfig(String),
    /// A format limit other than the above (program too long, too many registers, ...).
    Limit(String),
    /// A construct the format cannot carry, named exactly.
    Unsupported(String),
    /// The description failed `validate` or `register` (a compiler error).
    Rejected(String),
}

impl std::fmt::Display for CompileError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            CompileError::TooManyColumns { needed, limit } => write!(
                f,
                "the circuit needs {needed} committed columns (its own columns plus the helper and mask columns the tool adds) and the format allows {limit}"
            ),
            CompileError::DegreeTooHigh { degree, limit } => write!(
                f,
                "a constraint has degree at least {degree} in one row coordinate (a next-row cell counts as degree log2(rows)), above the format's limit of {limit}"
            ),
            CompileError::CeilingOverBudget { ceiling, limit } => write!(
                f,
                "evaluating the constraints may cost up to {ceiling} compute units, above Solana's {limit} per transaction, before any other verification work"
            ),
            CompileError::NoSecureConfig(s) => write!(f, "no protocol configuration reaches 128-bit security: {s}"),
            CompileError::Limit(s) | CompileError::Unsupported(s) | CompileError::Rejected(s) => write!(f, "{s}"),
        }
    }
}

/// The shape-dependent part of a description before the protocol parameters are chosen.
#[derive(Clone)]
pub(crate) struct Shape {
    /// None for a fixed run list, Some(w) to optimise the interval endpoint.
    pub alignment: Option<u32>,
    pub desc: Desc,
    pub degree: u32,
    pub ceiling: u64,
}

fn protocol(n: u8, b: u8, q: u8, ood: u8, degree: u8, mask: u16) -> Protocol {
    let d1 = (n + b - 2) as u32;
    let d2 = (n + b - 4) as u32;
    Protocol {
        log_blowup: b,
        queries: q,
        query_blocks: 8,
        query_draws: 64,
        ood_points: ood,
        ood_max_attempts: 16,
        sumcheck_degree: degree,
        pre_c2: 4,
        post_c2: n + 2,
        zk: Some(mask),
        zc: 5,
        theta: 4,
        slot_nodes: [
            multiproof_nodes(q as u32, d1),
            multiproof_nodes(q as u32, d1),
            folded_multiproof_nodes(q as u32, d2),
        ],
        fold_log_arity: [2, 2],
        magic: *b"ASPISCKT",
        variant: 1,
        lanes: 0,
        helpers: 0,
        links: 0,
        link_degree: 0,
        seed_domain: b"ASPIS-STARK:CIRCUIT:SEED".to_vec(),
        opening_domain: b"ASPIS-STARK:CIRCUIT:OPENING".to_vec(),
    }
}

/// Largest number of sibling nodes a multiproof of `q` leaves in a binary
/// tree of depth `d` can need: `sum_{l=1}^{d-1} min(q, 2^(d-l)) + 2 - q`
/// (347 for 21 queries at depth 21, as in V2).
pub fn multiproof_nodes(q: u32, d: u32) -> u16 {
    let mut s: i64 = 2 - q as i64;
    for l in 1..d {
        s += (q as i64).min(1i64 << (d - l).min(40));
    }
    s.clamp(1, u16::MAX as i64) as u16
}

/// Largest number of sibling nodes a multiproof of `q` leaves in the folded
/// commitment tree can need: `commit_folded` builds a depth `d2 + 2` (`n + b - 2`)
/// tree whose active leaves lie in the leftmost quarter `0..2^d2`, adding 2
/// right-subtree siblings above the depth-`d2` quarter subtree.
pub fn folded_multiproof_nodes(q: u32, d2: u32) -> u16 {
    multiproof_nodes(q, d2).saturating_add(2)
}

enum CompileMode<'a> {
    Default,
    Prefix,
    Runs(&'a [(u32, u32)]),
}

/// With identity tau the selected mask coefficients occupy `[N - n(d+1), N)`.
/// The mask observation alone needs at least five independent base directions
/// there, counting all constant (power 0) entries as a single direction.
fn has_enough_mask_weights(n: u8, degree: u32, extra: u32, runs: &[(u32, u32)]) -> bool {
    let width = degree + 1;
    let end = 1u32 << n;
    let Some(start) = end.checked_sub(n as u32 * width) else {
        return false;
    };
    let mut constant = false;
    let mut directions = 0u32;
    for r in start..end {
        if runs.iter().any(|&(a, b)| a <= r && r < b + extra) {
            continue;
        }
        if (r - start) % width == 0 {
            if constant {
                continue;
            }
            constant = true;
        }
        directions += 1;
        if directions == 5 {
            return true;
        }
    }
    false
}

impl Circuit {
    /// Compile with automatic parameters.
    pub fn compile(&self) -> Result<Compiled, CompileError> {
        self.compile_with(Params::auto())
    }

    /// Compile with parameters, any of which may be fixed by the caller.
    pub fn compile_with(&self, params: Params) -> Result<Compiled, CompileError> {
        let mode = if self.masked && self.mask_layout == crate::MaskLayout::Prefix {
            CompileMode::Prefix
        } else {
            CompileMode::Default
        };
        self.search_rows(params, mode)
    }

    /// Compile a masked circuit explicitly in the legacy half-trace prefix
    /// layout (`FLAG_PREFIX` only, `A = N/2`, no `FLAG_INTERVAL` suffix).
    pub fn compile_prefix(&self) -> Result<Compiled, CompileError> {
        self.compile_prefix_with(Params::auto())
    }

    /// Compile a masked circuit explicitly in the legacy half-trace prefix
    /// layout (`A = N/2`) with caller-specified protocol parameters.
    pub fn compile_prefix_with(&self, params: Params) -> Result<Compiled, CompileError> {
        if !self.masked {
            return Err(CompileError::Limit("compile_prefix requires masked(true)".into()));
        }
        self.search_rows(params, CompileMode::Prefix)
    }

    /// A conservative cover of all logical rows with constraints or copy
    /// endpoints. A selector depending on a cell or public input may fire.
    pub fn required_runs(&self) -> Vec<(u32, u32)> {
        let count = self.rows.count();
        if count > 65536 { return vec![(0, count as u32)]; }
        let low = self.lowered();
        let words = count.div_ceil(64);
        let mut mask = vec![0u64; words];
        let mut memo = HashMap::new();
        let selectors = low.cons.iter().map(|c| c.sel)
            .chain(low.pos.iter().map(|p| p.0))
            .chain(low.dots.iter().map(|d| Some(d.local_sel)));
        for sel in selectors {
            let Some(i) = sel else { return vec![(0, count as u32)]; };
            let support = node_support(&low.dag, i, words, &mut memo);
            for (m, v) in mask.iter_mut().zip(support.bits) { *m |= v; }
        }
        let links = self.copies.iter().map(|c| [c.from.row,c.to.row])
            .chain(self.copy_tuples.iter().map(|c| [c.from_row,c.to_row]));
        for r in links.flatten() { mask[r/64] |= 1 << (r%64); }
        let mut runs = vec![];
        let mut start = None;
        for r in 0..=count {
            if r < count && mask[r/64] & (1 << (r%64)) != 0 {
                start.get_or_insert(r as u32);
            } else if let Some(a) = start.take() {
                runs.push((a,r as u32));
            }
        }
        runs
    }

    /// Compile a masked circuit with explicit active runs. Gaps must
    /// exclude only rows proved unused by the selector analysis.
    pub fn compile_active_runs(&self, runs: &[(u32,u32)]) -> Result<Compiled,CompileError> {
        self.compile_active_runs_with(runs, Params::auto())
    }

    /// Compile a masked circuit with explicit active runs and protocol parameters.
    pub fn compile_active_runs_with(&self, runs: &[(u32, u32)], params: Params) -> Result<Compiled, CompileError> {
        if !self.masked || runs.is_empty() || runs.len() > solmath_stark_air::format::MAX_ACTIVE_RUNS
            || runs.iter().any(|&(a,b)| a >= b || b >= 1 << 20)
            || runs.windows(2).any(|p| p[0].1 >= p[1].0) {
            return Err(CompileError::Limit("expected ordered, separated active runs on a masked circuit".into()));
        }
        for (l,h) in self.required_runs() {
            if !runs.iter().any(|&(a,b)| a <= l && h <= b) {
                return Err(CompileError::Rejected(format!("active runs omit a required row in [{l},{h})")));
            }
        }
        self.search_rows(params, CompileMode::Runs(runs))
    }

    fn search_rows(&self, params: Params, mode: CompileMode<'_>) -> Result<Compiled, CompileError> {
        let mut n = match mode {
            CompileMode::Prefix => {
                let mut log = 8u8;
                while (1usize << (log - 1)) < self.rows.count() {
                    log += 2;
                    if log > 20 {
                        return Err(CompileError::Limit("masked prefix circuit exceeds 2^19 active rows (2^20 total rows)".into()));
                    }
                }
                log
            }
            CompileMode::Runs(runs) => {
                let need = self.rows.count().max(runs.last().unwrap().1 as usize + 1);
                crate::rows(need).log
            }
            CompileMode::Default => self.trace_rows().log,
        };
        loop {
            let result = self.compile_at(params, n, &mode);
            if self.masked && n < 20 && matches!(result, Err(CompileError::NoSecureConfig(_))) {
                n += 2;
                continue;
            }
            return result;
        }
    }

    fn compile_at(&self, params: Params, n: u8, mode: &CompileMode<'_>) -> Result<Compiled, CompileError> {
        let prefix = matches!(mode, CompileMode::Prefix);
        let mut shape = self.shape_with(n, prefix)?;
        let choice = match *mode {
            CompileMode::Prefix => {
                shape.desc.active = vec![];
                shape.alignment = None;
                loop {
                    shape.desc.protocol.sumcheck_degree = shape.degree as u8;
                    match solmath_stark_air::validate(&builder::encode(&shape.desc)) {
                        Ok(info) => { shape.ceiling = info.cu_ceiling; break; }
                        Err(solmath_stark_air::Error::Degree) if shape.degree < MAX_DEGREE => shape.degree += 1,
                        Err(solmath_stark_air::Error::Masking) => return Err(CompileError::NoSecureConfig("insufficient prefix padding".into())),
                        Err(e) => return Err(CompileError::Rejected(format!("prefix masking: {e:?}"))),
                    }
                }
                crate::params::choose(&shape, params)?
            }
            CompileMode::Runs(runs) => {
                shape.desc.active = runs.to_vec();
                shape.alignment = None;
                loop {
                    shape.desc.protocol.sumcheck_degree = shape.degree as u8;
                    match solmath_stark_air::validate(&builder::encode(&shape.desc)) {
                        Ok(info) => { shape.ceiling = info.cu_ceiling; break; }
                        Err(solmath_stark_air::Error::Degree) if shape.degree < MAX_DEGREE => shape.degree += 1,
                        Err(solmath_stark_air::Error::Masking) => return Err(CompileError::NoSecureConfig("insufficient run padding".into())),
                        Err(e) => return Err(CompileError::Rejected(format!("active runs: {e:?}"))),
                    }
                }
                let extra = shape.desc.openings.contains(&SUCCESSOR) as u32;
                if !has_enough_mask_weights(n, shape.degree, extra, runs) {
                    return Err(CompileError::NoSecureConfig("too few free mask weights".into()));
                }
                crate::params::choose(&shape, params)?
            }
            CompileMode::Default if self.masked => {
                // The maximum degree can increase by only one. For each of the
                // two budgets, feasible endpoints are multiples of a power of two.
                let extra = shape.desc.openings.contains(&SUCCESSOR) as u32;
                let mut best = None;
                let mut best_key = None;
                for degree in shape.degree..=(shape.degree + 1).min(MAX_DEGREE) {
                    let mut candidate = shape.clone();
                    candidate.degree = degree;
                    candidate.desc.protocol.sumcheck_degree = degree as u8;
                    for t in 0..n {
                        let w = 1u32 << t;
                        let lo = (self.rows.count() as u32).div_ceil(w) * w;
                        if lo >= 1 << n { break; }
                        candidate.desc.active = vec![(0, lo)];
                        let info = match solmath_stark_air::validate(&builder::encode(&candidate.desc)) {
                            Ok(i) => i,
                            Err(solmath_stark_air::Error::Degree) => continue,
                            Err(solmath_stark_air::Error::Masking) => break,
                            Err(e) => return Err(CompileError::Rejected(format!("active interval: {e:?}"))),
                        };
                        // Test exact alignment as lo may have additional zero bits.
                        if lo.trailing_zeros() > t as u32 {
                            let mut probe = candidate.desc.clone();
                            probe.active[0].1 += w;
                            if solmath_stark_air::validate(&builder::encode(&probe)).is_err() { continue; }
                        }
                        candidate.alignment = Some(w);
                        candidate.ceiling = info.cu_ceiling;
                        match crate::params::choose(&candidate, params) {
                            Ok(ch) => {
                                let a = crate::params::capacity(&candidate, ch.queries, ch.ood_points).unwrap();
                                if !has_enough_mask_weights(n, degree, extra, &[(0, a)]) {
                                    continue;
                                }
                                candidate.desc.active[0].1 = a;
                                let cost = crate::params::cost(&candidate, ch.log_blowup, ch.queries, ch.ood_points);
                                let key = (cost.0 > crate::ceiling::MAX_VERIFY_CEILING, u32::MAX - a, cost);
                                if best_key.is_none_or(|old| key < old) {
                                    best_key = Some(key);
                                    best = Some((candidate, ch));
                                }
                            }
                            Err(CompileError::NoSecureConfig(_)) => (),
                            Err(e) => return Err(e),
                        }
                        break;
                    }
                }
                let (selected, ch) = best.ok_or_else(|| CompileError::NoSecureConfig(
                    format!("no masked configuration fits the degree and padding requirements at 2^{n} rows")
                ))?;
                shape = selected;
                ch
            }
            CompileMode::Default => crate::params::choose(&shape, params)?,
        };
        let mut desc = shape.desc.clone();
        desc.protocol = protocol(desc.log_rows, choice.log_blowup, choice.queries, choice.ood_points, choice.sumcheck_degree, desc.protocol.zk.unwrap());
        desc.fill_counts();
        let bytes = builder::encode(&desc);
        solmath_stark_air::register(&bytes).map_err(|e| CompileError::Rejected(format!("registration rejected the compiled description: {e:?}")))?;
        let id: [u8; 32] = {
            use sha2::Digest;
            sha2::Sha256::digest(&bytes).into()
        };
        let report = crate::report::report(self, &desc, &bytes, &shape, &choice);
        Ok(Compiled { description: bytes, id, config: choice, report, n_base: self.columns.len(), desc })
    }

    /// Build the description with placeholder protocol parameters and let
    /// the validator compute its degree bound and CU ceiling.
    fn shape_with(&self, n: u8, prefix: bool) -> Result<Shape, CompileError> {
        let active_n = self.rows.log;
        if !self.masked && (active_n % 2 != 0 || active_n < 8 || self.rows.count() != 1 << active_n) {
            return Err(CompileError::Limit(format!(
                "unmasked circuit needs an even power of two from 256 rows; use rows(...) or enable masked(true)"
            )));
        }
        if n > 20 {
            return Err(CompileError::Limit("masked circuit exceeds 2^20 total rows".into()));
        }

        let nb = self.columns.len();
        if nb == 0 {
            return Err(CompileError::Limit("a circuit needs at least one column".into()));
        }
        let has_copies = !self.copies.is_empty() || !self.copy_tuples.is_empty();
        let n_c2 = match (has_copies, self.masked) {
            (false, false) => 1,
            (true, false) => 2,
            (false, true) => 2,
            (true, true) => 4,
        };
        let total = nb + n_c2 + 1;
        if total > MAX_COLUMNS {
            return Err(CompileError::TooManyColumns { needed: total, limit: MAX_COLUMNS });
        }
        if self.publics.len() > 4096 {
            return Err(CompileError::Limit(format!("{} public inputs; the format allows 4096", self.publics.len())));
        }
        let mask = (nb + n_c2) as u16;

        // DAG of every constraint, selector and Poseidon2 operand.
        let mut dag = Dag::new_with_active(active_n, n);
        dag.logical_rows = self.rows.count() as u32;
        let last_active = dag.logical_rows - 1;
        // Increasing the public capacity must never extend a recurrence.
        // Restrict the user lanes to the original logical interval; in legacy
        // prefix mode where logical_rows == N/2 the verifier's own 1 - x[0]
        // gate already restricts to [0, N/2).
        let active_hi = if self.masked
            && self.rows.count() < 1 << n
            && !(prefix && self.rows.count() == 1usize << (n - 1))
        {
            let mut v = dag.c(0);
            let one = dag.c(1);
            for i in 0..n {
                let zero = dag.bit_zero(n - 1 - i);
                if dag.logical_rows & (1 << i) == 0 {
                    v = dag.mul(zero, v);
                } else {
                    let bit = dag.sub(one, zero);
                    let rest = dag.mul(bit, v);
                    v = dag.add(zero, rest);
                }
            }
            Some(v)
        } else { None };
        let mut lanes_in: Vec<(Option<u32>, u32)> = Vec::new();
        let mut degmemo = HashMap::new();
        for c in &self.constraints {
            let l = dag.lower(&c.eq.lhs);
            let r = dag.lower(&c.eq.rhs);
            let diff = dag.sub(l, r);
            let sel = match &c.applies {
                Applies::EveryRow => None,
                Applies::When(e) => Some(dag.lower(e)),
            };
            let sel = match sel.map(|s| (s, dag.konst(s))) {
                Some((_, Some(0))) => continue,
                Some((_, Some(_))) => None,
                Some((s, None)) => Some(s),
                None => None,
            };
            if dag.konst(diff) == Some(0) {
                continue;
            }
            let sel = if let Some(hi) = active_hi {
                match sel {
                    None => Some(hi),
                    Some(s) => match dag.nodes[s as usize] {
                        D::Sel(Sel::Row(row)) if row <= last_active => Some(s),
                        D::Sub(a, b) if dag.konst(a) == Some(1) && dag.nodes[b as usize] == D::Sel(Sel::Row(last_active)) => {
                            Some(dag.sub(hi, b))
                        }
                        _ => Some(dag.mul(hi, s)),
                    },
                }
            } else {
                sel
            };
            let deg = dag.degree(diff, &mut degmemo) + sel.map_or(0, |s| dag.degree(s, &mut degmemo)) + 1 + self.masked as u32;
            if deg > MAX_DEGREE {
                return Err(CompileError::DegreeTooHigh { degree: deg, limit: MAX_DEGREE });
            }
            lanes_in.push((sel, diff));
        }
        let mut pos_ops: Vec<(Option<u32>, Vec<u32>)> = Vec::new();
        for u in &self.poseidon {
            let s0 = u.cols.state[0].index();
            let a0 = u.cols.aux[0].index();
            if (0..24).any(|i| u.cols.state[i].index() != s0 + i) || (0..3).any(|i| u.cols.aux[i].index() != a0 + i) {
                return Err(CompileError::Unsupported(format!(
                    "{}: the Poseidon2 primitive needs 24 consecutive state columns and 3 consecutive witness columns (allocate them with Circuit::poseidon2_columns)",
                    u.name
                )));
            }
            let blk = u.blocks.as_ref().map(|e| dag.lower(e));
            let blk = if let Some(hi) = active_hi {
                Some(match blk {
                    None => hi,
                    Some(b) => dag.mul(hi, b),
                })
            } else {
                blk
            };
            let ab: Vec<u32> = u.absorb.iter().map(|e| dag.lower(e)).collect();
            pos_ops.push((blk, ab));
        }
        let mut dot_ops: Vec<(u32, Vec<u32>, Vec<u32>)> = Vec::with_capacity(self.dot_blocks.len());
        for db in &self.dot_blocks {
            let mut ls = dag.lower(&db.local_sel);
            let cols: Vec<u32> = db.cols.iter().map(|e| dag.lower(e)).collect();
            let sels: Vec<u32> = db.terms.iter().map(|t| dag.lower(&t.selector)).collect();
            if let Some(hi) = active_hi {
                let all_active_rows = sels
                    .iter()
                    .all(|&s| matches!(dag.nodes[s as usize], D::Sel(Sel::Row(r)) if r <= last_active));
                if !all_active_rows {
                    ls = if dag.konst(ls) == Some(1) { hi } else { dag.mul(hi, ls) };
                }
            }
            dot_ops.push((ls, cols, sels));
        }
        let mut roots: Vec<u32> = Vec::new();
        for (s, d) in &lanes_in {
            roots.push(*d);
            if let Some(s) = s {
                roots.push(*s);
            }
        }
        for (b, ab) in &pos_ops {
            roots.extend(b.iter().copied());
            roots.extend(ab.iter().copied());
        }
        for (ls, cols, sels) in &dot_ops {
            roots.push(*ls);
            roots.extend(cols.iter().copied());
            roots.extend(sels.iter().copied());
        }
        let mut pub_types = self.pub_types.clone();
        for l in &self.copy_tuples {
            if let Some((p, _)) = l.gate {
                pub_types[p.index()] = 1;
            }
        }
        for db in &self.dot_blocks {
            for t in &db.terms {
                if let Some((p, _)) = t.gate {
                    pub_types[p.index()] = 1;
                }
            }
        }
        let pub_bits: Vec<bool> = pub_types.iter().map(|&t| t == 1).collect();
        let uses_next = !self.poseidon.is_empty() || dag.nodes.iter().any(|d| matches!(d, D::Cell(_, 1)));
        let openings: Vec<Opening> = if uses_next { vec![IDENTITY, SUCCESSOR] } else { vec![IDENTITY] };
        let colmap: Vec<u16> = (0..nb as u16).collect();
        let mut g = Gen::new(&dag, &roots, colmap, 1, pub_bits);

        // Copy links.
        let mut tables = Vec::new();
        let mut copy_lanes = None;
        if has_copies {
            let (t, l) = self.copy_table(&mut g, n)?;
            tables.push(t);
            copy_lanes = Some(l);
        }

        // Row selectors are computed once, before the cells are loaded.
        // When there is no copy table (`g.hilo.is_none()`), pick between direct
        // `ROWSEL` and a `SELPROD` + `MUL` pair by static CU cost (reusing the
        // `selprod_low(4)` block that `POS2` already emits when cheaper).
        let sels: Vec<u32> = (0..dag.nodes.len() as u32)
            .filter(|&i| matches!(dag.nodes[i as usize], D::Sel(Sel::Row(_))) && g.uses[i as usize] > 0)
            .collect();
        if g.hilo.is_none() && !sels.is_empty() && n <= 16 {
            use solmath_stark_air::cu;
            let m = sels.len() as u64;
            let cost_rowsel = m * (cu::ROWSEL_BASE + cu::ROWSEL_TERM * n as u64);
            let has_pos2 = !self.poseidon.is_empty();
            let mut best: Option<(u64, u8)> = None;
            let mut try_split = |nl: u8| {
                let nh = n - nl;
                if nl == 0 || nh == 0 || nl > 10 || nh > 10 {
                    return;
                }
                let reg_need = (1usize << nh) + (1usize << nl) + sels.len();
                if reg_need > MAX_REGS - 256 {
                    return;
                }
                let hi_cost = cu::SELPROD_BASE + cu::SELPROD_TERM * (1u64 << nh);
                let lo_cost = if has_pos2 && nl == 4 {
                    0
                } else {
                    cu::SELPROD_BASE + cu::SELPROD_TERM * (1u64 << nl)
                };
                let cost = hi_cost + lo_cost + m * cu::MUL;
                if cost < cost_rowsel && best.map_or(true, |(bc, _)| cost < bc) {
                    best = Some((cost, nl));
                }
            };
            try_split(n / 2);
            if has_pos2 && n > 4 {
                try_split(4);
            }
            if let Some((_, nl)) = best {
                let nh = n - nl;
                let hi = g.block(1 << nh);
                g.push(Instr::SelProd { d: hi, first: 0, len: nh });
                let lo = g.selprod_low(nl);
                g.hilo = Some((hi, lo, nl));
            }
        }
        for s in sels {
            g.node(s);
        }
        let cells: Vec<(u16, u8)> = (0..dag.nodes.len())
            .filter(|&i| g.uses[i] > 0)
            .filter_map(|i| match dag.nodes[i] {
                D::Cell(c, o) => Some((c as u16, o)),
                _ => None,
            })
            .collect();
        g.preload(cells);

        // Poseidon2 blocks.
        for (u, (blk, ab)) in self.poseidon.iter().zip(pos_ops.iter()) {
            let s0 = u.cols.state[0].index() as u16;
            let a0 = u.cols.aux[0].index() as u16;
            let rate = ab.len() as u16;
            let (x, z) = if rate == 0 {
                let z = g.ldcols(s0, 24, 0);
                (z, z)
            } else {
                let x = g.block(rate + 24);
                for (i, &e) in ab.iter().enumerate() {
                    let v = g.node(e);
                    g.push(Instr::Add { d: x + i as u16, a: v, b: ZERO });
                }
                g.push(Instr::LdCols { d: x + rate, col: s0, m: 24, open: 0 });
                (x, x + rate)
            };
            let s = g.ldcols(s0, 24, 1);
            let uu = g.ldcols(a0, 3, 0);
            let loc = g.selprod_low(4);
            let b = match blk {
                Some(e) => g.node(*e),
                None => ONE,
            };
            let d = g.block(7);
            g.push(Instr::Pos2 { d, z, s, x, u: uu, blk: b, loc, rate: rate as u8 });
            for t in 0..7 {
                g.push(Instr::Emit { a: d + t });
            }
        }

        // Constraint lanes, grouped by selector, chunked 4 to a group, then packed
        // across mutually disjoint row supports into shared `PMA`/`FMA` lanes.
        let mut groups: Vec<(Option<u32>, Vec<u32>)> = Vec::new();
        for (s, d) in &lanes_in {
            match groups.iter_mut().find(|g| g.0 == *s) {
                Some(gr) => gr.1.push(*d),
                None => groups.push((*s, vec![*d])),
            }
        }
        let mut emitted = !self.poseidon.is_empty() || has_copies;

        // First emit every-row constraints (`s == None`), which apply on all rows.
        for (s, ds) in &groups {
            if s.is_some() {
                continue;
            }
            for ch in ds.chunks(4) {
                let r = if ch.len() == 1 {
                    g.node(ch[0])
                } else {
                    let mut v = [ZERO; 4];
                    for (i, &x) in ch.iter().enumerate() {
                        v[i] = g.node(x);
                    }
                    let d = g.one();
                    g.push(Instr::Pack4 { d, v });
                    d
                };
                g.push(Instr::Emit { a: r });
                emitted = true;
            }
        }

        // Pack selected chunks with provably disjoint Boolean-row supports into shared lanes.
        let mut sel_chunks: Vec<(u32, Vec<u32>)> = Vec::new();
        for (s, ds) in &groups {
            if let Some(sel) = *s {
                for ch in ds.chunks(4) {
                    sel_chunks.push((sel, ch.to_vec()));
                }
            }
        }
        let packed_lanes = pack_disjoint_chunks(&dag, n, sel_chunks);
        for lane in packed_lanes {
            let mut acc = ZERO;
            for (sel, ch) in lane {
                let sv = g.node(sel);
                let d = if ch.len() == 1 {
                    let v = g.node(ch[0]);
                    let out = g.one();
                    if acc == ZERO {
                        g.push(Instr::Mul { d: out, a: sv, b: v });
                    } else {
                        g.push(Instr::Fma { d: out, a: sv, b: v, c: acc });
                    }
                    out
                } else {
                    let mut v = [ZERO; 4];
                    for (i, &x) in ch.iter().enumerate() {
                        v[i] = g.node(x);
                    }
                    let out = g.one();
                    g.push(Instr::Pma { d: out, acc, s: sv, v });
                    out
                };
                acc = d;
            }
            g.push(Instr::Emit { a: acc });
            emitted = true;
        }
        // DOTS block contractions (`bind_blocks`).
        let mut consts: Vec<u32> = Vec::new();
        for (db, (ls_node, col_nodes, sel_nodes)) in self.dot_blocks.iter().zip(dot_ops.iter()) {
            if dag.konst(*ls_node) == Some(0) {
                continue;
            }
            let k = db.cols.len();
            let mut dot_terms: Vec<DotTerm> = Vec::with_capacity(db.terms.len());
            for (t, &sn) in db.terms.iter().zip(sel_nodes.iter()) {
                let src = g.node(sn);
                let br = match &t.block {
                    ScalarBlockDyn::Publics(ps) => solmath_stark_air::format::PUB_REF + ps[0].index() as u32,
                    ScalarBlockDyn::Constants(cs) => {
                        if let Some(pos) = consts.windows(k).position(|w| w == cs.as_slice()) {
                            pos as u32
                        } else {
                            let pos = consts.len();
                            consts.extend_from_slice(cs);
                            if consts.len() > 4096 {
                                return Err(CompileError::Limit(format!(
                                    "constant pool has {} entries; the format allows 4096",
                                    consts.len()
                                )));
                            }
                            pos as u32
                        }
                    }
                };
                let (gate, gate_pub) = match t.gate {
                    None => (0u8, 0u16),
                    Some((p, true)) => (1u8, p.index() as u16),
                    Some((p, false)) => (2u8, p.index() as u16),
                };
                dot_terms.push(DotTerm { src, br, gate, gate_pub });
            }
            let d = g.block(k as u16 + 1);
            g.push(Instr::Dots { d, k: k as u8, flags: 1, t: dot_terms });
            let s_open = d + k as u16;
            let mut errs = Vec::with_capacity(k);
            for (j, &cn) in col_nodes.iter().enumerate() {
                let col_r = g.node(cn);
                let prod = g.one();
                g.push(Instr::Mul { d: prod, a: s_open, b: col_r });
                let err = g.one();
                g.push(Instr::Sub { d: err, a: prod, b: d + j as u16 });
                errs.push(err);
            }
            let ls_reg = match dag.konst(*ls_node) {
                Some(1) => None,
                _ => Some(g.node(*ls_node)),
            };
            for ch in errs.chunks(4) {
                let r = if ch.len() == 1 {
                    match ls_reg {
                        None => ch[0],
                        Some(sv) => {
                            let out = g.one();
                            g.push(Instr::Mul { d: out, a: sv, b: ch[0] });
                            out
                        }
                    }
                } else {
                    let mut v = [ZERO; 4];
                    for (i, &x) in ch.iter().enumerate() {
                        v[i] = x;
                    }
                    let out = g.one();
                    match ls_reg {
                        None => g.push(Instr::Pack4 { d: out, v }),
                        Some(sv) => g.push(Instr::Pma { d: out, acc: ZERO, s: sv, v }),
                    }
                    out
                };
                g.push(Instr::Emit { a: r });
                emitted = true;
            }
        }
        if !emitted {
            g.push(Instr::Emit { a: ZERO });
        }
        if let Some(lanes) = &copy_lanes {
            copy_finish(&mut g, n, nb, lanes);
        }
        if g.ins.len() > 8192 {
            return Err(CompileError::Limit(format!("the program has {} instructions; the format allows 8192", g.ins.len())));
        }
        let n_regs = g.allocate(MAX_REGS).map_err(|e| CompileError::Limit(e.0))?;
        let program = std::mem::take(&mut g.ins);
        let lanes = program.iter().filter(|i| matches!(i, Instr::Emit { .. })).count();
        if lanes > 1024 {
            return Err(CompileError::Limit(format!("the circuit needs {lanes} constraint lanes; the format allows 1024")));
        }
        let poseidon = if self.poseidon.is_empty() {
            None
        } else {
            use solmath_stark_prover::poseidon24::{FINAL, INITIAL, INTERNAL, SHIFTS};
            Some(Poseidon2Params { rc_initial: INITIAL, rc_final: FINAL, rc_internal: INTERNAL, shifts: SHIFTS })
        };
        let has_lanes = program.iter().any(|i| matches!(i, Instr::Lanes { .. }));
        let has_tables = !tables.is_empty();
        let make_desc = |masked: bool, runs: bool, degree: u8, q: u8, ood: u8| -> Desc {
            let version = if masked || runs || has_lanes { 2 } else { 1 };
            let mut d = Desc {
                version,
                masked,
                declared: None,
                active: if masked { vec![(0, self.rows.count() as u32)] } else { vec![] },
                runs,
                log_rows: n,
                n_base: nb as u16,
                n_c2: n_c2 as u16,
                n_c1: 1,
                openings: openings.clone(),
                tau: (0..n / 2).collect(),
                protocol: protocol(n, 24 - n.min(20), q, ood, degree, mask),
                pub_types: pub_types.clone(),
                consts: consts.clone(),
                poseidon: poseidon.clone(),
                rowsets: vec![],
                tables: tables.clone(),
                n_regs: n_regs.max(2),
                program: program.clone(),
            };
            d.fill_counts();
            d
        };
        // First validate unmasked with degree 255 to determine the exact degree bound
        // and choose between v1 and v2 run-encoded copy tables by ceiling.
        let mut chosen_runs = false;
        let eval_candidate = |runs: bool| -> Result<(Desc, solmath_stark_air::Info, usize), CompileError> {
            let d0 = make_desc(false, runs, 255, 21, 2);
            let b0 = builder::encode(&d0);
            if b0.len() > 65536 {
                return Err(CompileError::Limit(format!("the description is {} bytes; the format allows 65536", b0.len())));
            }
            let i0 = match solmath_stark_air::validate(&b0) {
                Ok(i) => i,
                Err(solmath_stark_air::Error::Ceiling) => {
                    let c = crate::report::ceiling_of(&b0);
                    return Err(CompileError::CeilingOverBudget { ceiling: c, limit: crate::report::CU_LIMIT });
                }
                Err(e) => return Err(CompileError::Rejected(format!("the compiled description failed validation: {e:?}"))),
            };
            if !self.masked {
                return Ok((d0, i0, b0.len()));
            }
            let dm = make_desc(true, runs, i0.degree.max(2) as u8, 1, 1);
            if b0.len() + 4 > 65536 {
                return Err(CompileError::Limit("no space for the active endpoint".into()));
            }
            // Gate cost is the same for either table encoding. The layout
            // search validates the gated degree and the reserved columns.
            Ok((dm, i0, b0.len() + 4))
        };
        let (mut desc, mut info, len_v1) = eval_candidate(false)?;
        if has_tables {
            if let Ok((d_runs, i_runs, len_runs)) = eval_candidate(true) {
                if i_runs.cu_ceiling < info.cu_ceiling
                    || (i_runs.cu_ceiling == info.cu_ceiling && len_runs < len_v1)
                {
                    desc = d_runs;
                    info = i_runs;
                    chosen_runs = true;
                }
            }
        }
        let _ = chosen_runs;
        if info.degree > MAX_DEGREE {
            return Err(CompileError::DegreeTooHigh { degree: info.degree, limit: MAX_DEGREE });
        }
        desc.protocol.sumcheck_degree = info.degree.max(2) as u8;
        Ok(Shape { alignment: Some(1), desc, degree: info.degree.max(2), ceiling: info.cu_ceiling })
    }

    /// The LogUp copy table and its `LOGUP` instruction.
    fn copy_table(&self, g: &mut Gen, n: u8) -> Result<(Table, Vec<usize>), CompileError> {
        if n > 16 {
            return Err(CompileError::Unsupported(format!(
                "copy links at 2^{n} rows: the copy check reads row selectors over the high and low halves of the row index (2^{} registers each), which exceeds the format's 1024 registers above 2^16 rows",
                n - n / 2
            )));
        }
        let nl = n / 2;
        let total_links = self.copies.len() + self.copy_tuples.len();
        if 2 * total_links > 4096 {
            return Err(CompileError::Limit(format!("{total_links} copy links; the format's table holds 2048")));
        }

        // Start with sorted distinct columns so any consecutive column slice is
        // already contiguous in `lanes`; then append any non-contiguous tuple slice
        // with suffix-prefix overlap reuse.
        let mut lanes: Vec<usize> = Vec::new();
        for l in &self.copies {
            for c in [l.from.col.index(), l.to.col.index()] {
                if !lanes.contains(&c) {
                    lanes.push(c);
                }
            }
        }
        for l in &self.copy_tuples {
            for c in l.from_cols.iter().chain(l.to_cols.iter()) {
                let idx = c.index();
                if !lanes.contains(&idx) {
                    lanes.push(idx);
                }
            }
        }
        lanes.sort_unstable();

        let ensure_slice = |lanes: &mut Vec<usize>, slice: &[usize]| -> usize {
            if let Some(pos) = lanes.windows(slice.len()).position(|w| w == slice) {
                return pos;
            }
            // Reuse the longest suffix of `lanes` matching a prefix of `slice`.
            let max_ov = lanes.len().min(slice.len());
            let mut ov = 0usize;
            for k in (1..=max_ov).rev() {
                if lanes[lanes.len() - k..] == slice[..k] {
                    ov = k;
                    break;
                }
            }
            let pos = lanes.len() - ov;
            lanes.extend_from_slice(&slice[ov..]);
            pos
        };

        let mut tuple_spans: Vec<(usize, usize, usize)> = Vec::with_capacity(self.copy_tuples.len());
        for l in &self.copy_tuples {
            let from_idx: Vec<usize> = l.from_cols.iter().map(|c| c.index()).collect();
            let to_idx: Vec<usize> = l.to_cols.iter().map(|c| c.index()).collect();
            let fs = ensure_slice(&mut lanes, &from_idx);
            let ts = ensure_slice(&mut lanes, &to_idx);
            tuple_spans.push((fs, ts, from_idx.len()));
        }

        if lanes.len() > 64 {
            return Err(CompileError::Unsupported(format!(
                "copy links need {} lane slots; the format's copy table carries at most 64",
                lanes.len()
            )));
        }

        // Collect all unique (start, len) windows needed, sorted shortest first
        // so longer windows can use `Window::Concat` when both halves already exist.
        let mut needed: Vec<(u8, u8)> = Vec::new();
        for l in &self.copies {
            for c in [l.from.col.index(), l.to.col.index()] {
                let s = lanes.iter().position(|&x| x == c).unwrap() as u8;
                needed.push((s, 1));
            }
        }
        for &(fs, ts, len) in &tuple_spans {
            needed.push((fs as u8, len as u8));
            needed.push((ts as u8, len as u8));
        }
        needed.sort_unstable_by_key(|&(s, len)| (len, s));
        needed.dedup();
        if needed.len() > 64 {
            return Err(CompileError::Unsupported(format!(
                "copy links need {} windows; the format's copy table carries at most 64",
                needed.len()
            )));
        }
        let mut windows: Vec<Window> = Vec::with_capacity(needed.len());
        let mut win_of: HashMap<(u8, u8), u8> = HashMap::with_capacity(needed.len());
        for &(start, len) in &needed {
            let mut concat = None;
            if len > 1 {
                for mid in 1..len {
                    if let (Some(&a), Some(&b)) = (win_of.get(&(start, mid)), win_of.get(&(start + mid, len - mid))) {
                        concat = Some((a, b));
                        break;
                    }
                }
            }
            let idx = windows.len() as u8;
            match concat {
                Some((a, b)) => windows.push(Window::Concat { a, b }),
                None => windows.push(Window::Direct { start, len }),
            }
            win_of.insert((start, len), idx);
        }

        // Side assignment: a row appears at most once per side.
        let mut used: HashMap<(bool, usize), u8> = HashMap::new();
        // (prod, side_offset, row, tag, window, cond, cond_pub)
        let mut raw: Vec<(bool, u8, usize, u32, u8, u8, u16)> = Vec::with_capacity(2 * total_links);
        for (k, l) in self.copies.iter().enumerate() {
            for (prod, cell) in [(true, l.from), (false, l.to)] {
                if cell.row >= self.rows.count() {
                    return Err(CompileError::Limit(format!("{}: row {} is outside the trace", l.name, cell.row)));
                }
                let s = used.entry((prod, cell.row)).or_insert(0);
                if *s >= 4 {
                    return Err(CompileError::Unsupported(format!(
                        "{}: row {} is the {} of more than four copy links; the format's copy table has at most four sides of each kind",
                        l.name,
                        cell.row,
                        if prod { "source" } else { "target" }
                    )));
                }
                let start = lanes.iter().position(|&x| x == cell.col.index()).unwrap() as u8;
                let w = win_of[&(start, 1)];
                raw.push((prod, *s, cell.row, k as u32 + 1, w, 0, 0));
                *s += 1;
            }
        }
        let base_tag = self.copies.len() as u32;
        for (k, (l, &(fs, ts, len))) in self.copy_tuples.iter().zip(tuple_spans.iter()).enumerate() {
            let (cond, cond_pub) = match l.gate {
                None => (0u8, 0u16),
                Some((p, true)) => (1u8, p.index() as u16),
                Some((p, false)) => (2u8, p.index() as u16),
            };
            for (prod, row, start) in [(true, l.from_row, fs), (false, l.to_row, ts)] {
                if row >= self.rows.count() {
                    return Err(CompileError::Limit(format!("{}: row {} is outside the trace", l.name, row)));
                }
                let s = used.entry((prod, row)).or_insert(0);
                if *s >= 4 {
                    return Err(CompileError::Unsupported(format!(
                        "{}: row {} is the {} of more than four copy links; the format's copy table has at most four sides of each kind",
                        l.name,
                        row,
                        if prod { "source" } else { "target" }
                    )));
                }
                let w = win_of[&(start as u8, len as u8)];
                raw.push((prod, *s, row, base_tag + k as u32 + 1, w, cond, cond_pub));
                *s += 1;
            }
        }
        let n_p = raw.iter().filter(|r| r.0).map(|r| r.1).max().unwrap() + 1;
        let n_c = raw.iter().filter(|r| !r.0).map(|r| r.1).max().unwrap() + 1;
        let mask = (1usize << nl) - 1;
        let mut entries: Vec<Entry> = raw
            .iter()
            .map(|&(prod, s, row, tag, win, cond, cond_pub)| Entry {
                side: if prod { s } else { n_p + s },
                block: (row >> nl) as u16,
                lo: (row & mask) as u8,
                tag_delta: tag,
                window: win,
                cond,
                cond_pub,
            })
            .collect();
        entries.sort_by_key(|e| (e.side, e.lo, e.block));
        let mut per: HashMap<(u8, u8), usize> = HashMap::new();
        for e in &entries {
            let c = per.entry((e.side, e.lo)).or_insert(0);
            *c += 1;
            if *c > 256 {
                return Err(CompileError::Limit("more than 256 copy-link cells share one side and one low row index".into()));
            }
        }
        // Program.
        let hi = g.block(1 << (n - nl));
        g.push(Instr::SelProd { d: hi, first: 0, len: n - nl });
        let lo = g.block(1 << nl);
        g.push(Instr::SelProd { d: lo, first: n - nl, len: nl });
        g.hilo = Some((hi, lo, nl));
        Ok((Table { n_p, n_c, nl, n_lanes: lanes.len() as u8, tag_base: 0, windows, entries }, lanes))
    }
}

/// The copy check at the end of the program (registration rules S8 to S10):
/// `LOGUP` with `act = 1` over the fixed `SELPROD` pair, its two outputs as
/// the last two `EMIT`s, then the sum term of the payment AIR's tail,
/// `mu h_1 + mu^2 (1 - act) h_1 + mu^3 h_2 + mu^4 (1 - act) h_2`.
fn copy_finish(g: &mut Gen, n: u8, nb: usize, lanes: &[usize]) {
    let (hi, lo, _) = g.hilo.expect("copy table prepared");
    let ch = g.block(4);
    g.push(Instr::LdChs { d: ch, i: 0, m: 4 });
    let h = g.ldcols(nb as u16, 2, 0);
    let z = g.block(lanes.len() as u16);
    let mut i = 0usize;
    while i < lanes.len() {
        let c0 = lanes[i];
        let mut j = i + 1;
        while j < lanes.len() && lanes[j] == c0 + (j - i) {
            j += 1;
        }
        let m = (j - i) as u16;
        if m == 1 {
            g.push(Instr::LdCol { d: z + i as u16, col: c0 as u16, open: 0 });
        } else {
            g.push(Instr::LdCols { d: z + i as u16, col: c0 as u16, m, open: 0 });
        }
        i = j;
    }
    let d = g.block(2);
    g.push(Instr::LogUp { d, tbl: 0, z, hi, lo, act: ONE, lch: vec![(ch, ch + 1, h), (ch + 2, ch + 3, h + 1)] });
    g.push(Instr::Emit { a: d });
    g.push(Instr::Emit { a: d + 1 });
    let mu = g.one();
    g.push(Instr::LdCh { d: mu, i: n as u16 + 5 });
    let mu2 = g.one();
    g.push(Instr::Sqr { d: mu2, a: mu });
    let na = g.one();
    g.push(Instr::Sub { d: na, a: ONE, b: ONE });
    let coeff = g.one();
    g.push(Instr::Fma { d: coeff, a: mu2, b: na, c: mu });
    let hc = g.one();
    g.push(Instr::Fma { d: hc, a: mu2, b: h + 1, c: h });
    let s = g.one();
    g.push(Instr::Mul { d: s, a: coeff, b: hc });
    g.push(Instr::EmitSum { a: s });
}

/// Model parameters of `desc` for `config_ok128` with the given protocol choice.
pub(crate) fn model(desc: &Desc, b: u8, q: u8, ood: u8, degree: u8) -> ok128::Params {
    let p = &desc.protocol;
    ok128::Params {
        n: desc.log_rows as u32,
        log_blowup: b as u32,
        queries: q as u32,
        sumcheck_degree: degree as u32,
        cols: (desc.n_base + desc.n_c2 + desc.n_c1) as u32,
        base: desc.n_base as u32,
        lanes: p.lanes as u32,
        helpers: p.helpers as u32,
        links: p.links as u32,
        link_degree: p.link_degree as u32,
        openings: desc.openings.len() as u32 + 1,
        ood_points: ood as u32,
    }
}

pub(crate) fn with_protocol(desc: &Desc, b: u8, q: u8, ood: u8) -> Desc {
    let mut d = desc.clone();
    d.protocol = protocol(d.log_rows, b, q, ood, desc.protocol.sumcheck_degree, desc.protocol.zk.unwrap());
    d.fill_counts();
    d
}

/// Sound over-approximation of the Boolean rows where a selector DAG node can be nonzero.
/// `exact01` is true only when the node is guaranteed to take value `1` on every bit in `bits`
/// and `0` on every other Boolean row (enabling exact set subtraction for `a - b`).
#[derive(Clone)]
struct RowSupport {
    bits: Vec<u64>,
    exact01: bool,
}

impl RowSupport {
    fn empty(words: usize) -> Self {
        RowSupport { bits: vec![0u64; words], exact01: true }
    }
    fn full(words: usize, exact01: bool) -> Self {
        RowSupport { bits: vec![u64::MAX; words], exact01 }
    }
    fn popcount(&self) -> u32 {
        self.bits.iter().map(|w| w.count_ones()).sum()
    }
    fn is_full(&self) -> bool {
        self.bits.iter().all(|&w| w == u64::MAX)
    }
    fn is_disjoint(&self, other: &[u64]) -> bool {
        self.bits.iter().zip(other.iter()).all(|(&a, &b)| (a & b) == 0)
    }
    fn is_subset_of(&self, sup: &[u64]) -> bool {
        self.bits.iter().zip(sup.iter()).all(|(&a, &b)| (a & !b) == 0)
    }
}

fn node_support(dag: &Dag, i: u32, words: usize, memo: &mut HashMap<u32, RowSupport>) -> RowSupport {
    if let Some(s) = memo.get(&i) {
        return s.clone();
    }
    let res = match dag.nodes[i as usize] {
        D::Const(0) => RowSupport::empty(words),
        D::Const(1) => RowSupport::full(words, true),
        D::Const(_) | D::Cell(_, _) | D::Public(_) => RowSupport::full(words, false),
        D::Sel(Sel::Row(r)) => {
            let mut s = RowSupport::empty(words);
            let r = r as usize;
            s.bits[r / 64] |= 1u64 << (r % 64);
            s
        }
        D::Sel(Sel::Periodic { k, residue }) => {
            let mut s = RowSupport::empty(words);
            let rows = words * 64;
            let step = 1usize << k;
            let mut r = residue as usize;
            while r < rows {
                s.bits[r / 64] |= 1u64 << (r % 64);
                r += step;
            }
            s
        }
        D::Sel(Sel::BitZero(bit)) => {
            let mut s = RowSupport::empty(words);
            let rows = words * 64;
            let shift = dag.log_rows as usize - 1 - bit as usize;
            for r in 0..rows {
                if ((r >> shift) & 1) == 0 {
                    s.bits[r / 64] |= 1u64 << (r % 64);
                }
            }
            s
        }
        D::Add(a, b) => {
            let sa = node_support(dag, a, words, memo);
            let sb = node_support(dag, b, words, memo);
            let exact01 = sa.exact01 && sb.exact01 && sa.is_disjoint(&sb.bits);
            let bits = sa.bits.iter().zip(sb.bits.iter()).map(|(&x, &y)| x | y).collect();
            RowSupport { bits, exact01 }
        }
        D::Sub(a, b) => {
            let sa = node_support(dag, a, words, memo);
            let sb = node_support(dag, b, words, memo);
            if sa.exact01 && sb.exact01 && sb.is_subset_of(&sa.bits) {
                let bits = sa.bits.iter().zip(sb.bits.iter()).map(|(&x, &y)| x & !y).collect();
                RowSupport { bits, exact01: true }
            } else {
                let bits = sa.bits.iter().zip(sb.bits.iter()).map(|(&x, &y)| x | y).collect();
                RowSupport { bits, exact01: false }
            }
        }
        D::Mul(a, b) => {
            let sa = node_support(dag, a, words, memo);
            let sb = node_support(dag, b, words, memo);
            let exact01 = sa.exact01 && sb.exact01;
            let bits = sa.bits.iter().zip(sb.bits.iter()).map(|(&x, &y)| x & y).collect();
            RowSupport { bits, exact01 }
        }
    };
    memo.insert(i, res.clone());
    res
}

/// Pack `(selector, constraint_chunk)` pairs into lanes where all chunks in one lane
/// have pairwise disjoint Boolean-row supports.
fn pack_disjoint_chunks(dag: &Dag, log_rows: u8, chunks: Vec<(u32, Vec<u32>)>) -> Vec<Vec<(u32, Vec<u32>)>> {
    if chunks.len() <= 1 || log_rows > 16 {
        return chunks.into_iter().map(|c| vec![c]).collect();
    }
    let words = (1usize << log_rows) / 64;
    let mut memo: HashMap<u32, RowSupport> = HashMap::new();
    let mut items: Vec<(usize, u32, RowSupport, (u32, Vec<u32>))> = chunks
        .into_iter()
        .enumerate()
        .map(|(ord, c)| {
            let sup = node_support(dag, c.0, words, &mut memo);
            let pop = sup.popcount();
            (ord, pop, sup, c)
        })
        .collect();
    // First-Fit Decreasing by support size (tie-break by original declaration order).
    items.sort_by(|a, b| b.1.cmp(&a.1).then_with(|| a.0.cmp(&b.0)));

    let mut lanes: Vec<(Vec<u64>, Vec<(u32, Vec<u32>)>)> = Vec::new();
    for (_, _, sup, chunk) in items {
        if sup.is_full() {
            lanes.push((sup.bits, vec![chunk]));
            continue;
        }
        if let Some((used, list)) = lanes.iter_mut().find(|(u, _)| sup.is_disjoint(u)) {
            for (u, &b) in used.iter_mut().zip(sup.bits.iter()) {
                *u |= b;
            }
            list.push(chunk);
        } else {
            lanes.push((sup.bits, vec![chunk]));
        }
    }
    lanes.into_iter().map(|(_, list)| list).collect()
}

mod free_cells;
