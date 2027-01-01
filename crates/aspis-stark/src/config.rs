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

/// Zero-knowledge layout switches (the payment trace uses all three).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ZkLayout {
    /// Column index of the sumcheck mask column `D`.
    pub mask_col: usize,
}

/// Full verifier configuration.
#[derive(Clone, Copy, Debug)]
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
    /// Zero-knowledge layout; `None` for circuits without hiding.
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

impl<'a> Config<'a> {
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
        let n = self.log_rows;
        if n < 8 || n > MAX_LOG_ROWS || n % 2 != 0 {
            return Err(Error::Config);
        }
        if self.log_blowup < 1 || n + self.log_blowup > MAX_LOG_DOMAIN {
            return Err(Error::Config);
        }
        if self.fold_log_arity != [2, 2] {
            return Err(Error::Config);
        }
        if self.base_cols == 0 || self.c2_ext_cols == 0 || self.cols() > MAX_COLS {
            return Err(Error::Config);
        }
        if self.num_points == 0 || self.num_points > MAX_POINTS || self.points[0] != RowOffset::Current {
            return Err(Error::Config);
        }
        let mut i = 0;
        while i < self.num_points {
            if let RowOffset::Xor(m) = self.points[i] {
                if m == 0 || m >= (1u32 << n) {
                    return Err(Error::Config);
                }
            }
            i += 1;
        }
        // tau must be a permutation of 0..digits.
        let d = self.digits();
        let mut seen = 0u32;
        let mut k = 0;
        while k < d {
            let t = self.tau[k] as usize;
            if t >= d || seen & (1 << t) != 0 {
                return Err(Error::Config);
            }
            seen |= 1 << t;
            k += 1;
        }
        if self.post_c2_challenges == 0 || self.semantic_rows() > MAX_SEMANTIC_ROWS {
            return Err(Error::Config);
        }
        if let Some(zk) = self.zk {
            if zk.mask_col >= self.cols() {
                return Err(Error::Config);
            }
        }
        if self.sumcheck_degree < 2 {
            return Err(Error::Config);
        }
        if self.queries == 0 || self.queries > MAX_QUERIES {
            return Err(Error::Config);
        }
        if self.query_blocks == 0 || self.query_draws > 8 * self.query_blocks || self.query_draws < self.queries {
            return Err(Error::Config);
        }
        if self.ood_points == 0 || self.ood_points > MAX_OOD || self.ood_max_attempts == 0 {
            return Err(Error::Config);
        }
        // Final-sumcheck row tags 50.. must stay below 0xff - 0xa0.
        if 50 + self.final_rounds() > 95 {
            return Err(Error::Config);
        }
        Ok(())
    }

    /// Canonical byte encoding of the configuration (used for the configuration
    /// hash of hand-written circuits; an AIR account hashes its own description).
    pub fn encode_into(&self, out: &mut [u8; CONFIG_BYTES]) -> usize {
        let mut w = Writer { out, at: 0 };
        w.bytes(b"ASPIS-STARK-CFG1");
        w.u32(self.log_rows);
        w.u32(self.base_cols as u32);
        w.u32(self.c2_ext_cols as u32);
        w.u32(self.c1_ext_cols as u32);
        w.u32(self.num_points as u32);
        let mut i = 0;
        while i < MAX_POINTS {
            let (tag, m) = if i < self.num_points {
                match self.points[i] {
                    RowOffset::Current => (1u32, 0u32),
                    RowOffset::Next => (2, 0),
                    RowOffset::Xor(m) => (3, m),
                }
            } else {
                (0, 0)
            };
            w.u32(tag);
            w.u32(m);
            i += 1;
        }
        let mut k = 0;
        while k < MAX_DIGITS {
            w.u8(if k < self.digits() { self.tau[k] } else { 0xff });
            k += 1;
        }
        w.u32(self.pre_c2_challenges as u32);
        w.u32(self.post_c2_challenges as u32);
        match self.zk {
            Some(z) => {
                w.u8(1);
                w.u32(z.mask_col as u32);
            }
            None => {
                w.u8(0);
                w.u32(0);
            }
        }
        w.u32(self.sumcheck_degree as u32);
        w.u32(self.log_blowup);
        w.u32(self.queries as u32);
        w.u32(self.query_blocks as u32);
        w.u32(self.query_draws as u32);
        w.u32(self.ood_points as u32);
        w.u8(self.ood_max_attempts);
        w.u32(self.slot_nodes[0] as u32);
        w.u32(self.slot_nodes[1] as u32);
        w.u32(self.slot_nodes[2] as u32);
        w.u32(self.fold_log_arity[0]);
        w.u32(self.fold_log_arity[1]);
        w.bytes(&self.magic);
        w.u8(self.variant);
        w.at
    }
}

/// Size of the buffer [`Config::encode_into`] writes (domain strings are not included;
/// they are bound through the seed itself).
pub const CONFIG_BYTES: usize = 16 + 5 * 4 + MAX_POINTS * 8 + MAX_DIGITS + 2 * 4 + 5 + 4 * 6 + 1 + 3 * 4 + 2 * 4 + 8 + 1;

struct Writer<'b> {
    out: &'b mut [u8; CONFIG_BYTES],
    at: usize,
}

impl<'b> Writer<'b> {
    fn u8(&mut self, v: u8) {
        self.out[self.at] = v;
        self.at += 1;
    }
    fn u32(&mut self, v: u32) {
        self.bytes(&v.to_le_bytes());
    }
    fn bytes(&mut self, b: &[u8]) {
        self.out[self.at..self.at + b.len()].copy_from_slice(b);
        self.at += b.len();
    }
}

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

/// Registration-time check that `cfg` with the circuit counts `counts` meets the
/// 128-bit soundness target: `Config.ok128 (Config.withM31 cfg)` of
/// `StarkGen/Registration.lean`, computed exactly by [`crate::ok128`] (the numeric
/// conditions of `Config.WF`, the side conditions of the query bound and
/// `upper cfg <= 2^-128`). Registration calls this after [`Config::validate`].
/// `aspis_stark_air::config_ok128` evaluates the same function on the model
/// parameters read from an AIR description.
pub fn config_ok128(cfg: &Config, counts: &CircuitCounts) -> bool {
    let p = crate::ok128::Params {
        n: cfg.log_rows,
        log_blowup: cfg.log_blowup,
        queries: cfg.queries as u32,
        sumcheck_degree: cfg.sumcheck_degree as u32,
        cols: cfg.cols() as u32,
        base: cfg.base_cols as u32,
        lanes: counts.lanes,
        helpers: counts.helpers,
        links: counts.links,
        link_degree: counts.link_degree,
        openings: cfg.claim_sets() as u32,
        ood_points: cfg.ood_points as u32,
    };
    match crate::ok128::derive(&p) {
        Some(c) => crate::ok128::ok(&c),
        None => false,
    }
}
