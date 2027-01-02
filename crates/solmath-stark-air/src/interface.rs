//! The connection to the solmath-stark verifier core
//! (`crates/solmath-stark/INTERFACE.md`, version 2).
//!
//! [`config_params`] reads every field of the core's `Config` from a
//! registered description, and [`evaluate_pieces`] has the argument
//! convention of `ConstraintEvaluator::evaluate`: public-input pieces,
//! point-major claims, the sumcheck point and the challenges in transcript
//! order. The trait implementation itself is a field-by-field copy of these
//! values into the core's types:
//!
//! ```text
//! impl ConstraintEvaluator for AirEvaluator<'_> {
//!     fn evaluate(&self, _cfg, public, claims, point, challenges) -> Result<F, EvalError> {
//!         solmath_stark_air::interface::evaluate_pieces(&self.air, public, claims, point, challenges)
//!             .map_err(|_| EvalError)
//!     }
//! }
//! ```
//!
//! with `Config { air_binding: AirBinding::Hash(sha256(description)), ..from config_params }`.

use crate::air::{public_buffer_len, Air, Error};
use crate::eval::evaluate;
use crate::field::F;
use crate::format::*;
use alloc::vec::Vec;

/// A row offset, as the core's `RowOffset`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum RowOffset {
    Current,
    Next,
    Xor(u32),
}

/// Every field of the core's `Config` except `air_binding`, which is
/// `AirBinding::Hash(SHA-256 of the description)` for a registered AIR.
#[derive(Clone, Copy, Debug)]
pub struct ConfigParams<'a> {
    pub log_rows: u32,
    pub base_cols: usize,
    pub c2_ext_cols: usize,
    pub c1_ext_cols: usize,
    pub points: [RowOffset; MAX_OPEN],
    pub num_points: usize,
    /// `tau[..log_rows / 2]` is the permutation; the rest is zero.
    pub tau: [u8; (MAX_LOG_ROWS / 2) as usize],
    pub pre_c2_challenges: usize,
    pub post_c2_challenges: usize,
    /// `Some(mask_col)` when the description uses mask slots. Obtain weights from `Air::weights()`.
    pub zk_mask_col: Option<usize>,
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
    pub seed_domain: &'a [u8],
    pub opening_domain: &'a [u8],
}

fn read_open_points(b: &[u8], at: usize, n_open: usize) -> [RowOffset; MAX_OPEN] {
    let mut points = [RowOffset::Current; MAX_OPEN];
    let mut o = 0usize;
    while o < n_open {
        let kind = rd_u8(b, at + 5 * o);
        let param = rd_u32(b, at + 1 + 5 * o);
        points[o] = match kind {
            OPEN_SUCCESSOR => RowOffset::Next,
            OPEN_XOR => RowOffset::Xor(param),
            _ => RowOffset::Current,
        };
        o += 1;
    }
    points
}

fn read_tau(b: &[u8], at: usize, n_digits: usize) -> [u8; (MAX_LOG_ROWS / 2) as usize] {
    let mut tau = [0u8; (MAX_LOG_ROWS / 2) as usize];
    let mut k = 0usize;
    while k < n_digits {
        tau[k] = rd_u8(b, at + k);
        k += 1;
    }
    tau
}

fn read_magic(b: &[u8], at: usize) -> [u8; 8] {
    [
        b[at],
        b[at + 1],
        b[at + 2],
        b[at + 3],
        b[at + 4],
        b[at + 5],
        b[at + 6],
        b[at + 7],
    ]
}

fn read_stark_points(
    b: &[u8],
    at: usize,
    n_open: usize,
) -> [solmath_stark::RowOffset; solmath_stark::config::MAX_POINTS] {
    let limit = if n_open < solmath_stark::config::MAX_POINTS {
        n_open
    } else {
        solmath_stark::config::MAX_POINTS
    };
    let mut points = [solmath_stark::RowOffset::Current; solmath_stark::config::MAX_POINTS];
    let mut i = 0usize;
    while i < limit {
        let kind = rd_u8(b, at + 5 * i);
        let param = rd_u32(b, at + 1 + 5 * i);
        points[i] = match kind {
            OPEN_SUCCESSOR => solmath_stark::RowOffset::Next,
            OPEN_XOR => solmath_stark::RowOffset::Xor(param),
            _ => solmath_stark::RowOffset::Current,
        };
        i += 1;
    }
    points
}

fn copy_stark_tau(
    src: &[u8; (MAX_LOG_ROWS / 2) as usize],
) -> [u8; solmath_stark::config::MAX_DIGITS] {
    let mut tau = [0u8; solmath_stark::config::MAX_DIGITS];
    let mut i = 0usize;
    while i < solmath_stark::config::MAX_DIGITS {
        tau[i] = src[i];
        i += 1;
    }
    tau
}

/// The verifier parameters of a description that passed `validate`.
pub fn config_params<'a>(air: &Air<'a>) -> ConfigParams<'a> {
    let b = air.bytes;
    let sh = air.sec_start[SEC_SHAPE];
    let pr = air.sec_start[SEC_PROTOCOL];
    let n_open = air.n_open as usize;
    let n_digits = (air.log_rows / 2) as usize;
    let points = read_open_points(b, sh + SHAPE_FIXED, n_open);
    let tau = read_tau(b, sh + SHAPE_FIXED + 5 * n_open, n_digits);
    let magic = read_magic(b, pr + 25);
    ConfigParams {
        log_rows: air.log_rows,
        base_cols: air.n_base as usize,
        c2_ext_cols: air.n_c2 as usize,
        c1_ext_cols: air.n_c1 as usize,
        points,
        num_points: n_open,
        tau,
        pre_c2_challenges: air.pre_c2 as usize,
        post_c2_challenges: air.post_c2 as usize,
        zk_mask_col: if air.zk { Some(air.mask_col as usize) } else { None },
        sumcheck_degree: air.sumcheck_degree as usize,
        log_blowup: rd_u8(b, pr) as u32,
        queries: rd_u8(b, pr + 1) as usize,
        query_blocks: rd_u8(b, pr + 2) as usize,
        query_draws: rd_u16(b, pr + 3) as usize,
        ood_points: rd_u8(b, pr + 5) as usize,
        ood_max_attempts: rd_u8(b, pr + 6),
        slot_nodes: [
            rd_u16(b, pr + 17) as usize,
            rd_u16(b, pr + 19) as usize,
            rd_u16(b, pr + 21) as usize,
        ],
        fold_log_arity: [rd_u8(b, pr + 23) as u32, rd_u8(b, pr + 24) as u32],
        magic,
        variant: rd_u8(b, pr + 33),
        seed_domain: &b[air.seed_at..air.seed_at + air.seed_len],
        opening_domain: &b[air.opening_at..air.opening_at + air.opening_len],
    }
}

/// Flat-buffer entry point equivalent to [`evaluate_pieces`] on pre-concatenated public inputs.
pub fn evaluate_flat(
    air: &Air,
    public: &[u8],
    claims: &[F],
    point: &[F],
    challenges: &[F],
) -> Result<F, Error> {
    evaluate(air, public, claims, point, challenges)
}

/// `ConstraintEvaluator::evaluate` for a registered description: the public
/// input is the concatenation of `public` (section 2 of `AIR-FORMAT.md`).
pub fn evaluate_pieces(air: &Air, public: &[&[u8]], claims: &[F], point: &[F], challenges: &[F]) -> Result<F, Error> {
    if public.len() == 1 {
        return evaluate(air, public[0], claims, point, challenges);
    }
    let mut total = 0usize;
    let mut i = 0usize;
    while i < public.len() {
        total += public[i].len();
        i += 1;
    }
    if total != public_buffer_len(air) {
        return Err(Error::Input);
    }
    let mut buf: Vec<u8> = Vec::with_capacity(total);
    i = 0;
    while i < public.len() {
        buf.extend_from_slice(public[i]);
        i += 1;
    }
    evaluate(air, &buf, claims, point, challenges)
}

fn read_stark_point_at(
    b: &[u8],
    at: usize,
    n_open: usize,
    idx: usize,
) -> solmath_stark::RowOffset {
    if idx < n_open {
        let kind = rd_u8(b, at + 5 * idx);
        let param = rd_u32(b, at + 1 + 5 * idx);
        match kind {
            OPEN_SUCCESSOR => solmath_stark::RowOffset::Next,
            OPEN_XOR => solmath_stark::RowOffset::Xor(param),
            _ => solmath_stark::RowOffset::Current,
        }
    } else {
        solmath_stark::RowOffset::Current
    }
}

fn read_stark_tau(
    b: &[u8],
    at: usize,
    n_digits: usize,
) -> [u8; solmath_stark::config::MAX_DIGITS] {
    let mut tau = [0u8; solmath_stark::config::MAX_DIGITS];
    let limit = if n_digits < solmath_stark::config::MAX_DIGITS {
        n_digits
    } else {
        solmath_stark::config::MAX_DIGITS
    };
    let mut k = 0usize;
    while k < limit {
        tau[k] = rd_u8(b, at + k);
        k += 1;
    }
    tau
}

/// The seed and opening domain byte slices of a valid description.
#[inline(always)]
pub fn air_domains<'a>(air: &Air<'a>) -> (&'a [u8], &'a [u8]) {
    let b = air.bytes;
    (
        &b[air.seed_at..air.seed_at + air.seed_len],
        &b[air.opening_at..air.opening_at + air.opening_len],
    )
}

/// Borrow-free verifier configuration metadata of a valid description,
/// constructed directly without building `ConfigParams` or `Config`.
pub fn stark_config_meta(
    air: &Air,
    air_binding: solmath_stark::AirBinding,
) -> solmath_stark::ConfigMeta {
    let b = air.bytes;
    let sh = air.sec_start[SEC_SHAPE];
    let pr = air.sec_start[SEC_PROTOCOL];
    let n_open = air.n_open as usize;
    let n_digits = (air.log_rows / 2) as usize;
    let pts_at = sh + SHAPE_FIXED;
    let p0 = read_stark_point_at(b, pts_at, n_open, 0);
    let p1 = read_stark_point_at(b, pts_at, n_open, 1);
    let p2 = read_stark_point_at(b, pts_at, n_open, 2);
    let p3 = read_stark_point_at(b, pts_at, n_open, 3);
    let tau = read_stark_tau(b, pts_at + 5 * n_open, n_digits);
    let magic = read_magic(b, pr + 25);
    let zk = if air.zk {
        Some(solmath_stark::ZkLayout { mask_col: air.mask_col as usize })
    } else {
        None
    };
    solmath_stark::ConfigMeta {
        log_rows: air.log_rows,
        base_cols: air.n_base as usize,
        c2_ext_cols: air.n_c2 as usize,
        c1_ext_cols: air.n_c1 as usize,
        p0,
        p1,
        p2,
        p3,
        num_points: n_open,
        tau,
        pre_c2_challenges: air.pre_c2 as usize,
        post_c2_challenges: air.post_c2 as usize,
        zk,
        sumcheck_degree: air.sumcheck_degree as usize,
        log_blowup: rd_u8(b, pr) as u32,
        queries: rd_u8(b, pr + 1) as usize,
        query_blocks: rd_u8(b, pr + 2) as usize,
        query_draws: rd_u16(b, pr + 3) as usize,
        ood_points: rd_u8(b, pr + 5) as usize,
        ood_max_attempts: rd_u8(b, pr + 6),
        slot_nodes: [
            rd_u16(b, pr + 17) as usize,
            rd_u16(b, pr + 19) as usize,
            rd_u16(b, pr + 21) as usize,
        ],
        fold_log_arity: [rd_u8(b, pr + 23) as u32, rd_u8(b, pr + 24) as u32],
        magic,
        variant: rd_u8(b, pr + 33),
        air_binding,
    }
}

/// The core's verifier configuration of a valid description, with the
/// binding mode chosen by the caller (`AirBinding::Hash(sha256(description))`
/// on chain, `AirBinding::None` for the V2-compatible seed). This is the one
/// conversion from a description to `solmath_stark::Config`; the verifier
/// program and the prover both use it.
pub fn stark_config<'a>(air: &Air<'a>, air_binding: solmath_stark::AirBinding) -> solmath_stark::Config<'a> {
    let b = air.bytes;
    let sh = air.sec_start[SEC_SHAPE];
    let n_open = air.n_open as usize;
    let p = config_params(air);
    let points = read_stark_points(b, sh + SHAPE_FIXED, n_open);
    let tau = copy_stark_tau(&p.tau);
    let zk = match p.zk_mask_col {
        Some(mask_col) => Some(solmath_stark::ZkLayout { mask_col }),
        None => None,
    };
    solmath_stark::Config {
        log_rows: p.log_rows,
        base_cols: p.base_cols,
        c2_ext_cols: p.c2_ext_cols,
        c1_ext_cols: p.c1_ext_cols,
        points,
        num_points: p.num_points,
        tau,
        pre_c2_challenges: p.pre_c2_challenges,
        post_c2_challenges: p.post_c2_challenges,
        zk,
        sumcheck_degree: p.sumcheck_degree,
        log_blowup: p.log_blowup,
        queries: p.queries,
        query_blocks: p.query_blocks,
        query_draws: p.query_draws,
        ood_points: p.ood_points,
        ood_max_attempts: p.ood_max_attempts,
        slot_nodes: p.slot_nodes,
        fold_log_arity: p.fold_log_arity,
        magic: p.magic,
        variant: p.variant,
        seed_domain: p.seed_domain,
        opening_domain: p.opening_domain,
        air_binding,
    }
}
