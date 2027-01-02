//! Verifier configuration: trace shape, protocol parameters and domain separation.
//!
//! Every size the verifier uses is a field of [`Config`] (or derived from one by
//! [`Layout::new`](crate::layout::Layout::new)); nothing is a const generic. A
//! `Config` is plain data so that an AIR description parsed from an account can
//! produce one at run time.

use crate::error::Error;

/// Largest number of opening points (row offsets) a configuration may declare.
pub const MAX_POINTS: usize = 4;
/// Largest number of out-of-domain points.
pub const MAX_OOD: usize = 4;
/// Largest `log_rows`.
pub const MAX_LOG_ROWS: u32 = 20;
/// Largest number of sumcheck digit pairs (`log_rows / 2`).
pub const MAX_DIGITS: usize = (MAX_LOG_ROWS / 2) as usize;
/// Largest number of queries.
pub const MAX_QUERIES: usize = 64;
/// Largest number of semantic transcript rows (challenge rows + rounds + claims row).
/// Semantic rows `n_ch + n + 1` (row tags `0xa0 + row` in the semantic chain, at most
/// `0xdf`). The opening transcript is a separate chain started from
/// `H(opening_domain || variant || semantic_state)`, so its row numbers (30.., 49, 50..) may
/// coincide with semantic row numbers. 64 covers `n = 20` with a mask column and up to 43
/// challenges.
pub const MAX_SEMANTIC_ROWS: usize = 64;
/// Largest committed domain `2^(n + b)` (fibre indices below `2^26`; see `domain`).
pub const MAX_LOG_DOMAIN: u32 = 28;
/// Largest total column count (`base_cols + c2_ext_cols + c1_ext_cols`); the
/// batching sampler encodes the column index in one byte.
pub const MAX_COLS: usize = 255;
/// Largest sumcheck round-polynomial degree (matches the 1-byte AIR wire field).
pub const MAX_SUMCHECK_DEGREE: usize = 255;
/// Largest Merkle multiproof slot capacity in 32-byte nodes (matches the 2-byte AIR wire field).
pub const MAX_SLOT_NODES: usize = u16::MAX as usize;

/// A row offset read by the constraints, as an opening point derived from the
/// sumcheck point `alpha` (coordinate 0 is the most significant row bit).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum RowOffset {
    /// The row itself: the opening point is `alpha`.
    Current,
    /// The next row (`row + 1 mod 2^log_rows`), through the carry-chain
    /// multilinear extension of the successor map.
    Next,
    /// The row whose index is `row XOR mask`; `mask < 2^log_rows`.
    Xor(u32),
}

/// Whether the AIR/configuration hash is absorbed into the transcript seed.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum AirBinding {
    /// V2-compatible seed: `H(seed_domain || 0x00 || len32(public) || public || c1_root)`.
    None,
    /// Bound seed: `H(seed_domain || 0x01 || air_hash || len32(public) || public || c1_root)`.
    Hash([u8; 32]),
}

/// Layout of the mask sum, boundary and mask claims.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ZkLayout {
    /// Column index of the sumcheck mask column `D`.
    pub mask_col: usize,
}

/// Full verifier configuration.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Config<'a> {
    // ---------------------------------------------------------------- trace shape
    /// `n`: the trace has `2^n` rows; the sumcheck has `n` rounds. Even, `8..=MAX_LOG_ROWS`.
    pub log_rows: u32,
    /// M31 columns committed in tree C1 (claim columns `0..base_cols`).
    pub base_cols: usize,
    /// Quintic columns committed in tree C2 (claim columns `base_cols..base_cols+c2_ext_cols`). At least 1.
    pub c2_ext_cols: usize,
    /// Quintic columns committed in tree C1 after the base lanes (claim columns after the C2 columns).
    pub c1_ext_cols: usize,
    /// Opening points the constraints read, in claim-set order.
    pub points: [RowOffset; MAX_POINTS],
    /// Number of used entries of `points` (at least 1; `points[0]` must be `Current`).
    pub num_points: usize,
    /// Row-bit permutation between coefficient digits and row digits
    /// (`row |= digit_d(j) << 2*tau[d]`); a permutation of `0..log_rows/2`.
    pub tau: [u8; MAX_DIGITS],

    // ---------------------------------------------------------------- transcript schedule
    /// Challenge rows before the C2 root row (payment: 4, the copy challenges).
    pub pre_c2_challenges: usize,
    /// Challenge rows from the C2 root row (inclusive) to the rounds (payment: 12).
    pub post_c2_challenges: usize,
    /// Optional mask slots. The AIR selects the actual weights.
    pub zk: Option<ZkLayout>,
    /// Sumcheck round-polynomial degree; each round sends `sumcheck_degree`
    /// coefficients (the linear one is implied). Payment: 27.
    pub sumcheck_degree: usize,

    // ---------------------------------------------------------------- protocol
    /// `b`: rate `2^-b`; the committed domain has `2^(n+b)` points. `n + b <= MAX_LOG_DOMAIN` (28).
    pub log_blowup: u32,
    /// Number of query fibres.
    pub queries: usize,
    /// Query sampler: SHA-256 blocks drawn at most (payment: 8).
    pub query_blocks: usize,
    /// Query sampler: candidate draws at most (payment: 64; at most `8 * query_blocks`).
    pub query_draws: usize,
    /// Number of out-of-domain circle points.
    pub ood_points: usize,
    /// Attempts per out-of-domain point (payment: 16).
    pub ood_max_attempts: u8,
    /// Merkle node capacities of the three multiproof slots (C1, C2, folded), in 32-byte nodes.
    pub slot_nodes: [usize; 3],
    /// log2 arities of the two folds. Only `[2, 2]` is implemented.
    pub fold_log_arity: [u32; 2],

    // ---------------------------------------------------------------- domain separation
    /// Proof header magic (8 bytes) and variant byte at offset 8.
    pub magic: [u8; 8],
    pub variant: u8,
    /// Seed domain bytes (payment: `r1_wire::DOMAIN || DOMAIN_TAG`).
    pub seed_domain: &'a [u8],
    /// Opening-transcript domain bytes (payment: `UNPROVED:V2:F5G:PRIVATE-SALTED:P3`).
    pub opening_domain: &'a [u8],
    /// AIR hash binding.
    pub air_binding: AirBinding,
}

/// Borrow-free configuration metadata (`Copy`, no borrowed domain slices).
/// Passing `&ConfigMeta` into loop helpers avoids shared-loan-containing-borrows
/// diagnostics in Charon/Aeneas while carrying every scalar verifier parameter.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ConfigMeta {
    pub log_rows: u32,
    pub base_cols: usize,
    pub c2_ext_cols: usize,
    pub c1_ext_cols: usize,
    pub p0: RowOffset,
    pub p1: RowOffset,
    pub p2: RowOffset,
    pub p3: RowOffset,
    pub num_points: usize,
    pub tau: [u8; MAX_DIGITS],
    pub pre_c2_challenges: usize,
    pub post_c2_challenges: usize,
    pub zk: Option<ZkLayout>,
    pub sumcheck_degree: usize,
    pub log_blowup: u32,
    pub queries: usize,
    pub query_blocks: usize,
    pub query_draws: usize,
    pub ood_points: usize,
    pub ood_max_attempts: u8,
    pub slot_nodes: [usize; 3],
    pub fold_log_arity: [u32; 2],
    pub magic: [u8; 8],
    pub variant: u8,
    pub air_binding: AirBinding,
}

#[inline(always)]
fn point_xor_ok(pt: RowOffset, limit: u32) -> bool {
    match pt {
        RowOffset::Xor(m) => m != 0 && m < limit,
        RowOffset::Current | RowOffset::Next => true,
    }
}

#[inline(always)]
fn check_points_xor(p0: RowOffset, p1: RowOffset, p2: RowOffset, p3: RowOffset, num_points: usize, limit: u32) -> bool {
    let ok0 = num_points == 0 || point_xor_ok(p0, limit);
    let ok1 = num_points <= 1 || point_xor_ok(p1, limit);
    let ok2 = num_points <= 2 || point_xor_ok(p2, limit);
    let ok3 = num_points <= 3 || point_xor_ok(p3, limit);
    ok0 && ok1 && ok2 && ok3
}

#[inline(always)]
fn check_tau_perm(tau: &[u8; MAX_DIGITS], d: usize) -> bool {
    let mut seen = 0u32;
    let mut ok = true;
    let mut k = 0usize;
    while k < d {
        let t = tau[k] as usize;
        if t >= d {
            ok = false;
        } else {
            let bit = 1u32 << (t as u32);
            if (seen & bit) != 0 {
                ok = false;
            }
            seen |= bit;
        }
        k += 1;
    }
    ok
}

#[inline(always)]
fn encode_point(pt: RowOffset) -> (u32, u32) {
    match pt {
        RowOffset::Current => (1, 0),
        RowOffset::Next => (2, 0),
        RowOffset::Xor(m) => (3, m),
    }
}

#[inline(always)]
fn put_u8(out: &mut [u8; CONFIG_BYTES], at: usize, v: u8) -> usize {
    out[at] = v;
    at + 1
}

#[inline(always)]
fn put_u32(out: &mut [u8; CONFIG_BYTES], at: usize, v: u32) -> usize {
    let b = v.to_le_bytes();
    out[at] = b[0];
    out[at + 1] = b[1];
    out[at + 2] = b[2];
    out[at + 3] = b[3];
    at + 4
}

#[inline(always)]
fn put_bytes(out: &mut [u8; CONFIG_BYTES], at: usize, b: &[u8]) -> usize {
    let mut i = 0usize;
    while i < b.len() {
        out[at + i] = b[i];
        i += 1;
    }
    at + b.len()
}

fn put_one_point(out: &mut [u8; CONFIG_BYTES], at: usize, active: bool, pt: RowOffset) -> usize {
    if active {
        let (tag, m) = encode_point(pt);
        let at1 = put_u32(out, at, tag);
        put_u32(out, at1, m)
    } else {
        let at1 = put_u32(out, at, 0);
        put_u32(out, at1, 0)
    }
}

fn put_points(out: &mut [u8; CONFIG_BYTES], mut at: usize, meta: &ConfigMeta) -> usize {
    at = put_one_point(out, at, 0 < meta.num_points, meta.p0);
    at = put_one_point(out, at, 1 < meta.num_points, meta.p1);
    at = put_one_point(out, at, 2 < meta.num_points, meta.p2);
    put_one_point(out, at, 3 < meta.num_points, meta.p3)
}

fn put_tau(out: &mut [u8; CONFIG_BYTES], mut at: usize, tau: &[u8; MAX_DIGITS], digits: usize) -> usize {
    let mut k = 0usize;
    while k < MAX_DIGITS {
        let v = if k < digits { tau[k] } else { 0xff };
        at = put_u8(out, at, v);
        k += 1;
    }
    at
}

impl ConfigMeta {
    #[inline(always)]
    pub fn point(&self, i: usize) -> RowOffset {
        match i {
            0 => self.p0,
            1 => self.p1,
            2 => self.p2,
            _ => self.p3,
        }
    }
    #[inline(always)]
    pub fn cols(&self) -> usize {
        self.base_cols + self.c2_ext_cols + self.c1_ext_cols
    }
    #[inline(always)]
    pub fn digits(&self) -> usize {
        (self.log_rows / 2) as usize
    }
    #[inline(always)]
    pub fn final_rounds(&self) -> usize {
        (self.log_rows - 4) as usize
    }
    #[inline(always)]
    pub fn final_len(&self) -> usize {
        1usize << (self.log_rows - 4)
    }
    #[inline(always)]
    pub fn tree_levels(&self) -> usize {
        (self.log_rows + self.log_blowup - 2) as usize
    }
    #[inline(always)]
    pub fn claim_sets(&self) -> usize {
        self.num_points + if self.zk.is_some() { 1 } else { 0 }
    }
    #[inline(always)]
    pub fn num_challenges(&self) -> usize {
        self.pre_c2_challenges + self.post_c2_challenges + if self.zk.is_some() { 1 } else { 0 }
    }
    #[inline(always)]
    pub fn semantic_rows(&self) -> usize {
        self.num_challenges() + self.log_rows as usize + 1
    }
    #[inline(always)]
    pub fn kinds(&self) -> usize {
        1 + self.claim_sets() + self.ood_points
    }

    pub fn validate(&self) -> Result<(), Error> {
        let n = self.log_rows;
        if n < 8 || n > MAX_LOG_ROWS || n % 2 != 0 {
            return Err(Error::Config);
        }
        let log_dom_bad = match n.checked_add(self.log_blowup) {
            Some(s) => s > MAX_LOG_DOMAIN,
            None => true,
        };
        if self.log_blowup < 1 || log_dom_bad {
            return Err(Error::Config);
        }
        if self.fold_log_arity[0] != 2 || self.fold_log_arity[1] != 2 {
            return Err(Error::Config);
        }
        if self.base_cols == 0
            || self.c2_ext_cols == 0
            || self.base_cols > MAX_COLS
            || self.c2_ext_cols > MAX_COLS
            || self.c1_ext_cols > MAX_COLS
            || self.cols() > MAX_COLS
        {
            return Err(Error::Config);
        }
        let first_not_cur = match self.p0 {
            RowOffset::Current => false,
            RowOffset::Next | RowOffset::Xor(_) => true,
        };
        if self.num_points == 0 || self.num_points > MAX_POINTS || first_not_cur {
            return Err(Error::Config);
        }
        if !check_points_xor(self.p0, self.p1, self.p2, self.p3, self.num_points, 1u32 << n) {
            return Err(Error::Config);
        }
        if !check_tau_perm(&self.tau, self.digits()) {
            return Err(Error::Config);
        }
        if self.post_c2_challenges == 0
            || self.pre_c2_challenges > MAX_SEMANTIC_ROWS
            || self.post_c2_challenges > MAX_SEMANTIC_ROWS
            || self.semantic_rows() > MAX_SEMANTIC_ROWS
        {
            return Err(Error::Config);
        }
        if let Some(zk) = self.zk {
            if zk.mask_col >= self.cols() {
                return Err(Error::Config);
            }
        }
        if self.sumcheck_degree < 2 || self.sumcheck_degree > MAX_SUMCHECK_DEGREE {
            return Err(Error::Config);
        }
        if self.slot_nodes[0] > MAX_SLOT_NODES
            || self.slot_nodes[1] > MAX_SLOT_NODES
            || self.slot_nodes[2] > MAX_SLOT_NODES
        {
            return Err(Error::Config);
        }
        if self.queries == 0 || self.queries > MAX_QUERIES {
            return Err(Error::Config);
        }
        if self.query_blocks == 0
            || self.query_draws > self.query_blocks.saturating_mul(8)
            || self.query_draws < self.queries
        {
            return Err(Error::Config);
        }
        if self.ood_points == 0 || self.ood_points > MAX_OOD || self.ood_max_attempts == 0 {
            return Err(Error::Config);
        }
        if 50 + self.final_rounds() > 95 {
            return Err(Error::Config);
        }
        Ok(())
    }

    pub fn encode_into(&self, out: &mut [u8; CONFIG_BYTES]) -> usize {
        let mut at = 0usize;
        at = put_bytes(out, at, b"ASPIS-STARK-CFG1");
        at = put_u32(out, at, self.log_rows);
        at = put_u32(out, at, self.base_cols as u32);
        at = put_u32(out, at, self.c2_ext_cols as u32);
        at = put_u32(out, at, self.c1_ext_cols as u32);
        at = put_u32(out, at, self.num_points as u32);
        at = put_points(out, at, self);
        at = put_tau(out, at, &self.tau, self.digits());
        at = put_u32(out, at, self.pre_c2_challenges as u32);
        at = put_u32(out, at, self.post_c2_challenges as u32);
        match self.zk {
            Some(z) => {
                at = put_u8(out, at, 1);
                at = put_u32(out, at, z.mask_col as u32);
            }
            None => {
                at = put_u8(out, at, 0);
                at = put_u32(out, at, 0);
            }
        }
        at = put_u32(out, at, self.sumcheck_degree as u32);
        at = put_u32(out, at, self.log_blowup);
        at = put_u32(out, at, self.queries as u32);
        at = put_u32(out, at, self.query_blocks as u32);
        at = put_u32(out, at, self.query_draws as u32);
        at = put_u32(out, at, self.ood_points as u32);
        at = put_u8(out, at, self.ood_max_attempts);
        at = put_u32(out, at, self.slot_nodes[0] as u32);
        at = put_u32(out, at, self.slot_nodes[1] as u32);
        at = put_u32(out, at, self.slot_nodes[2] as u32);
        at = put_u32(out, at, self.fold_log_arity[0]);
        at = put_u32(out, at, self.fold_log_arity[1]);
        at = put_bytes(out, at, &self.magic);
        at = put_u8(out, at, self.variant);
        at
    }
}

impl<'a> Config<'a> {
    /// Extracts the borrow-free scalar metadata of this configuration.
    #[inline(always)]
    pub fn meta(&self) -> ConfigMeta {
        ConfigMeta {
            log_rows: self.log_rows,
            base_cols: self.base_cols,
            c2_ext_cols: self.c2_ext_cols,
            c1_ext_cols: self.c1_ext_cols,
            p0: self.points[0],
            p1: self.points[1],
            p2: self.points[2],
            p3: self.points[3],
            num_points: self.num_points,
            tau: self.tau,
            pre_c2_challenges: self.pre_c2_challenges,
            post_c2_challenges: self.post_c2_challenges,
            zk: self.zk,
            sumcheck_degree: self.sumcheck_degree,
            log_blowup: self.log_blowup,
            queries: self.queries,
            query_blocks: self.query_blocks,
            query_draws: self.query_draws,
            ood_points: self.ood_points,
            ood_max_attempts: self.ood_max_attempts,
            slot_nodes: self.slot_nodes,
            fold_log_arity: self.fold_log_arity,
            magic: self.magic,
            variant: self.variant,
            air_binding: self.air_binding,
        }
    }

    #[inline(always)]
    pub fn cols(&self) -> usize {
        self.base_cols + self.c2_ext_cols + self.c1_ext_cols
    }
    #[inline(always)]
    pub fn digits(&self) -> usize {
        (self.log_rows / 2) as usize
    }
    /// Number of final-sumcheck rounds (`n - 4`).
    #[inline(always)]
    pub fn final_rounds(&self) -> usize {
        (self.log_rows - 4) as usize
    }
    /// Final message length in G elements (`2^(n-4)`).
    #[inline(always)]
    pub fn final_len(&self) -> usize {
        1usize << (self.log_rows - 4)
    }
    /// Merkle depth of every tree (`n + b - 2`, fibre index bits).
    #[inline(always)]
    pub fn tree_levels(&self) -> usize {
        (self.log_rows + self.log_blowup - 2) as usize
    }
    /// Claim sets on the claims row: one per opening point, plus the mask point with ZK.
    #[inline(always)]
    pub fn claim_sets(&self) -> usize {
        self.num_points + if self.zk.is_some() { 1 } else { 0 }
    }
    /// Challenges handed to the evaluator (transcript order).
    #[inline(always)]
    pub fn num_challenges(&self) -> usize {
        self.pre_c2_challenges + self.post_c2_challenges + if self.zk.is_some() { 1 } else { 0 }
    }
    /// Semantic transcript rows: challenge rows, one row per sumcheck round, the claims row.
    #[inline(always)]
    pub fn semantic_rows(&self) -> usize {
        self.num_challenges() + self.log_rows as usize + 1
    }
    /// Batching kinds: boundary (kappa^0), claim sets (kappa^(1+p)), OOD points
    /// (kappa^(1+claim_sets+k)); the same exponents with and without ZK.
    #[inline(always)]
    pub fn kinds(&self) -> usize {
        1 + self.claim_sets() + self.ood_points
    }

    /// Checks every structural restriction; the verifier calls it first. Besides the
    /// limits of this implementation it enforces the structural conditions of the Lean
    /// model `StarkGen.Config.WF` that the Rust fields determine: `rows = 2^n` (by type),
    /// two four-to-one folds (`fold_log_arity == [2, 2]`, so `N0 = 4 N1`, `N1 = 4 N2`,
    /// `d1 + 1 = 2^n / 4`, `d2 + 1 = 2^n / 16`), `1 <= cols` and `1 <= q`. The lane count
    /// (`1 <= lanes`) belongs to the circuit and is checked by the evaluator's loader.
    pub fn validate(&self) -> Result<(), Error> {
        self.meta().validate()
    }

    /// Canonical byte encoding of the configuration (used for the configuration
    /// hash of hand-written circuits; an AIR account hashes its own description).
    pub fn encode_into(&self, out: &mut [u8; CONFIG_BYTES]) -> usize {
        self.meta().encode_into(out)
    }
}

/// Size of the buffer [`Config::encode_into`] writes (domain strings are not included;
/// they are bound through the seed itself).
pub const CONFIG_BYTES: usize = 16 + 5 * 4 + MAX_POINTS * 8 + MAX_DIGITS + 2 * 4 + 5 + 4 * 6 + 1 + 3 * 4 + 2 * 4 + 8 + 1;

/// The circuit counts of the soundness model that a `Config` does not carry
/// (`StarkGen.Config` fields `lanes`, `helpers`, `links`, `dLink`; for an AIR
/// description they are the four counts of its Protocol section).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct CircuitCounts {
    pub lanes: u32,
    pub helpers: u32,
    pub links: u32,
    pub link_degree: u32,
}

#[inline(always)]
fn usize_to_u32(x: usize) -> Option<u32> {
    if x > u32::MAX as usize {
        None
    } else {
        Some(x as u32)
    }
}

fn config_meta_ok128_checked(cfg: &ConfigMeta, counts: &CircuitCounts) -> Option<bool> {
    let cols = cfg
        .base_cols
        .checked_add(cfg.c2_ext_cols)?
        .checked_add(cfg.c1_ext_cols)?;
    let openings = cfg
        .num_points
        .checked_add(if cfg.zk.is_some() { 1 } else { 0 })?;
    let p = crate::ok128::Params {
        n: cfg.log_rows,
        log_blowup: cfg.log_blowup,
        queries: usize_to_u32(cfg.queries)?,
        sumcheck_degree: usize_to_u32(cfg.sumcheck_degree)?,
        cols: usize_to_u32(cols)?,
        base: usize_to_u32(cfg.base_cols)?,
        lanes: counts.lanes,
        helpers: counts.helpers,
        links: counts.links,
        link_degree: counts.link_degree,
        openings: usize_to_u32(openings)?,
        ood_points: usize_to_u32(cfg.ood_points)?,
    };
    let query_blocks = usize_to_u32(cfg.query_blocks)?;
    let s0 = usize_to_u32(cfg.slot_nodes[0])?;
    let s1 = usize_to_u32(cfg.slot_nodes[1])?;
    let s2 = usize_to_u32(cfg.slot_nodes[2])?;
    let c = crate::ok128::derive(&p)?;
    Some(crate::ok128::fits128_ok(
        &c,
        cfg.ood_max_attempts as u32,
        query_blocks,
        [s0, s1, s2],
    ))
}

/// Registration-time check on borrow-free [`ConfigMeta`] + [`CircuitCounts`].
pub fn config_meta_ok128(cfg: &ConfigMeta, counts: &CircuitCounts) -> bool {
    match config_meta_ok128_checked(cfg, counts) {
        Some(v) => v,
        None => false,
    }
}

/// Registration-time check that `cfg` with the circuit counts `counts` meets the
/// 128-bit per-submission soundness inequality (`fits128Int` of
/// `StarkGen/FiatShamir/Discharge/FitsInteger.lean`), computed exactly by
/// [`crate::ok128`] (`derive`, `Config.WF`, `side`, and `fits128`).
/// `solmath_stark_air::config_ok128` evaluates the same predicate on the model
/// parameters read from an AIR description.
pub fn config_ok128(cfg: &Config, counts: &CircuitCounts) -> bool {
    config_meta_ok128(&cfg.meta(), counts)
}
