//! Seed, semantic rows, sumcheck rounds, claims and the constraint check
//! (V2 `read_state_f5_with_slices`, `read_rows`, `read_row`, `wide_round_f5`).

use crate::config::{AirBinding, Config, ConfigMeta};
use crate::error::Error;
use crate::evaluator::{ConstraintEvaluator, FlatEvaluator};
use crate::field::{ordinary_sample_f, red_u64, Prepared, F, P_U32};
use crate::heap::filled;
use crate::layout::{Layout, F_BYTES, RECORD_HEADER};
use alloc::vec::Vec;
use crate::hash::Digest32;

/// Most public-input pieces hashed in one seed call.
pub const MAX_PUBLIC_PIECES: usize = 12;

#[inline(always)]
pub fn field_f(bytes: &[u8], i: usize) -> F {
    let b = &bytes[20 * i..20 * i + 20];
    F([
        u32::from_le_bytes([b[0], b[1], b[2], b[3]]),
        u32::from_le_bytes([b[4], b[5], b[6], b[7]]),
        u32::from_le_bytes([b[8], b[9], b[10], b[11]]),
        u32::from_le_bytes([b[12], b[13], b[14], b[15]]),
        u32::from_le_bytes([b[16], b[17], b[18], b[19]]),
    ])
}

/// The transcript seed on flat pre-concatenated public bytes (nested-borrow-free).
#[inline(never)]
pub fn seed_flat<H: Digest32>(
    air_binding: AirBinding,
    seed_domain: &[u8],
    public: &[u8],
    c1_root: &[u8],
    hash: H,
) -> Result<[u8; 32], Error> {
    if seed_domain.len() > 160 {
        return Err(Error::Config);
    }
    let total = public.len();
    let mut hdr = [0u8; 160 + 1 + 32 + 4];
    let mut hlen = seed_domain.len();
    hdr[..hlen].copy_from_slice(seed_domain);
    match air_binding {
        AirBinding::None => {
            hdr[hlen] = 0;
            hlen += 1;
        }
        AirBinding::Hash(h) => {
            hdr[hlen] = 1;
            hlen += 1;
            hdr[hlen..hlen + 32].copy_from_slice(&h);
            hlen += 32;
        }
    }
    hdr[hlen..hlen + 4].copy_from_slice(&(total as u32).to_le_bytes());
    hlen += 4;
    Ok(hash.digest(&[&hdr[..hlen], public, c1_root]))
}

/// The transcript seed (INTERFACE.md section (c)).
#[inline(never)]
pub fn seed<H: Digest32>(cfg: &Config, public: &[&[u8]], c1_root: &[u8], hash: H) -> Result<[u8; 32], Error> {
    if public.len() > MAX_PUBLIC_PIECES || cfg.seed_domain.len() > 160 {
        return Err(Error::Config);
    }
    let mut total = 0usize;
    let mut i = 0;
    while i < public.len() {
        total += public[i].len();
        i += 1;
    }
    let mut hdr = [0u8; 160 + 1 + 32 + 4];
    let mut hlen = cfg.seed_domain.len();
    hdr[..hlen].copy_from_slice(cfg.seed_domain);
    match cfg.air_binding {
        AirBinding::None => {
            hdr[hlen] = 0;
            hlen += 1;
        }
        AirBinding::Hash(h) => {
            hdr[hlen] = 1;
            hlen += 1;
            hdr[hlen..hlen + 32].copy_from_slice(&h);
            hlen += 32;
        }
    }
    hdr[hlen..hlen + 4].copy_from_slice(&(total as u32).to_le_bytes());
    hlen += 4;
    let mut parts: [&[u8]; MAX_PUBLIC_PIECES + 2] = [&[]; MAX_PUBLIC_PIECES + 2];
    parts[0] = &hdr[..hlen];
    let mut k = 0;
    while k < public.len() {
        parts[1 + k] = public[k];
        k += 1;
    }
    parts[1 + k] = c1_root;
    Ok(hash.digest(&parts[..2 + k]))
}

#[inline(always)]
pub fn parse_record_zk<'b>(lay: &Layout, has_zk: bool, row: usize, record: &'b [u8]) -> Result<&'b [u8], Error> {
    let (tag, size) = match lay.row_shape_zk(has_zk, row) {
        Some(v) => v,
        None => return Err(Error::Semantic),
    };
    if record.len() != RECORD_HEADER + size || record[0] != tag || record[1..5] != (size as u32).to_le_bytes() {
        return Err(Error::Semantic);
    }
    Ok(&record[RECORD_HEADER..])
}

#[inline(always)]
pub fn parse_record<'b>(lay: &Layout, cfg: &Config, row: usize, record: &'b [u8]) -> Result<&'b [u8], Error> {
    parse_record_zk(lay, cfg.zk.is_some(), row, record)
}

#[inline(never)]
pub fn decode_f_slice(bytes: &[u8], count: usize) -> Result<Vec<F>, Error> {
    if bytes.len() != count * F_BYTES {
        return Err(Error::Semantic);
    }
    let mut out = filled(count, F::ZERO)?;
    let mut bad = 0u32;
    let mut rest = bytes;
    let mut i = 0usize;
    while rest.len() >= F_BYTES && i < count {
        let (b, next) = rest.split_at(F_BYTES);
        rest = next;
        out[i] = read_f_and_check(b, &mut bad);
        i += 1;
    }
    if bad & 0x8000_0000 != 0 {
        return Err(Error::Semantic);
    }
    Ok(out)
}

#[inline(always)]
fn read_f_and_check(b: &[u8], bad: &mut u32) -> F {
    let l0 = u32::from_le_bytes([b[0], b[1], b[2], b[3]]);
    let l1 = u32::from_le_bytes([b[4], b[5], b[6], b[7]]);
    let l2 = u32::from_le_bytes([b[8], b[9], b[10], b[11]]);
    let l3 = u32::from_le_bytes([b[12], b[13], b[14], b[15]]);
    let l4 = u32::from_le_bytes([b[16], b[17], b[18], b[19]]);
    *bad |= (l0 | l0.wrapping_add(1))
        | (l1 | l1.wrapping_add(1))
        | (l2 | l2.wrapping_add(1))
        | (l3 | l3.wrapping_add(1))
        | (l4 | l4.wrapping_add(1));
    F([l0, l1, l2, l3, l4])
}

#[inline(never)]
fn horner_round_bytes(bytes: &[u8], c0: F, c1: F, alpha: F) -> F {
    let p_alpha = Prepared::new(alpha);
    let (mut rest, last) = bytes.split_at(bytes.len() - F_BYTES);
    let mut acc = F([
        u32::from_le_bytes([last[0], last[1], last[2], last[3]]),
        u32::from_le_bytes([last[4], last[5], last[6], last[7]]),
        u32::from_le_bytes([last[8], last[9], last[10], last[11]]),
        u32::from_le_bytes([last[12], last[13], last[14], last[15]]),
        u32::from_le_bytes([last[16], last[17], last[18], last[19]]),
    ]);
    while rest.len() >= 2 * F_BYTES {
        let (head, tail) = rest.split_at(rest.len() - F_BYTES);
        rest = head;
        let v = F([
            u32::from_le_bytes([tail[0], tail[1], tail[2], tail[3]]),
            u32::from_le_bytes([tail[4], tail[5], tail[6], tail[7]]),
            u32::from_le_bytes([tail[8], tail[9], tail[10], tail[11]]),
            u32::from_le_bytes([tail[12], tail[13], tail[14], tail[15]]),
            u32::from_le_bytes([tail[16], tail[17], tail[18], tail[19]]),
        ]);
        acc = p_alpha.mul_add(acc, v);
    }
    acc = p_alpha.mul_add(acc, c1);
    p_alpha.mul_add(acc, c0)
}

/// One sumcheck round: `bytes` holds `c0, c2, .., c_deg`; `c1 = running - 2 c0 - sum c_{>=2}`;
/// returns the round polynomial at `alpha`.
#[inline(never)]
pub fn round_eval(bytes: &[u8], deg: usize, running: F, alpha: F) -> Result<F, Error> {
    if deg == 0 || bytes.len() != deg * F_BYTES {
        return Err(Error::Semantic);
    }
    let mut bad = 0u32;
    let (b0, mut rest) = bytes.split_at(F_BYTES);
    let c0 = read_f_and_check(b0, &mut bad);
    let (mut s0, mut s1, mut s2, mut s3, mut s4) = (
        2 * c0.0[0] as u64,
        2 * c0.0[1] as u64,
        2 * c0.0[2] as u64,
        2 * c0.0[3] as u64,
        2 * c0.0[4] as u64,
    );
    while rest.len() >= F_BYTES {
        let (b, next) = rest.split_at(F_BYTES);
        rest = next;
        let v = read_f_and_check(b, &mut bad);
        s0 += v.0[0] as u64;
        s1 += v.0[1] as u64;
        s2 += v.0[2] as u64;
        s3 += v.0[3] as u64;
        s4 += v.0[4] as u64;
    }
    if bad & 0x8000_0000 != 0 {
        return Err(Error::Semantic);
    }
    let sums = [red_u64(s0), red_u64(s1), red_u64(s2), red_u64(s3), red_u64(s4)];
    let mut c1_limbs = [0u32; 5];
    let mut k = 0;
    while k < 5 {
        c1_limbs[k] = if running.0[k] >= sums[k] {
            running.0[k] - sums[k]
        } else {
            running.0[k] + P_U32 - sums[k]
        };
        k += 1;
    }
    Ok(horner_round_bytes(bytes, c0, F(c1_limbs), alpha))
}

/// Result of the semantic phase.
pub struct SemanticOut {
    /// Sumcheck point (`log_rows` values).
    pub alpha: Vec<F>,
    /// All claims-row values (`claim_sets * cols`, set-major).
    pub values: Vec<F>,
    /// Transcript challenges in row order.
    pub challenges: Vec<F>,
    /// State after the last round row (the claims row is absorbed by the OOD sampler).
    pub state: [u8; 32],
}

/// Reads one semantic row (borrow-free scalar parameters).
#[inline(always)]
pub fn read_row_meta<H: Digest32>(
    lay: &Layout,
    has_zk: bool,
    sumcheck_degree: usize,
    row: usize,
    sem: &[u8],
    at: usize,
    hash: H,
    mut state: [u8; 32],
    running: F,
) -> Result<(usize, [u8; 32], F, F), Error> {
    let size = match lay.row_shape_zk(has_zk, row) {
        Some(v) => v.1,
        None => return Err(Error::Semantic),
    };
    let end = at + RECORD_HEADER + size;
    let record = match sem.get(at..end) {
        Some(v) => v,
        None => return Err(Error::Semantic),
    };
    let payload = parse_record_zk(lay, has_zk, row, record)?;
    let mut hdr = [0u8; 39];
    let mut sbuf = [0u8; 33];
    let mut block = [0u8; 32];
    hdr[..32].copy_from_slice(&state);
    hdr[32] = 0;
    hdr[33] = 0xa0 + row as u8;
    let absorbed_out: &mut [u8; 32] = (&mut sbuf[..32]).try_into().unwrap();
    if size == 0 {
        hdr[34..39].copy_from_slice(record);
        hash.digest_into(&[&hdr], absorbed_out);
    } else {
        hash.digest_into(&[&hdr[..34], record], absorbed_out);
    }
    sbuf[32] = 1;
    hash.digest_into(&[&sbuf], &mut block);
    let sample = ordinary_sample_f(&block);
    sbuf[32] = 2;
    hash.digest_into(&[&sbuf], &mut state);
    let sum = if row < lay.first_round_row {
        if has_zk && row + 1 == lay.first_round_row {
            match F::from_le_bytes(payload) {
                Some(v) => v,
                None => return Err(Error::Semantic),
            }
        } else {
            running
        }
    } else {
        round_eval(payload, sumcheck_degree, running, sample)?
    };
    Ok((end, state, sample, sum))
}

/// Reads one semantic row: parses and absorbs the record, draws the row sample and
/// advances the running sum. Returns `(end, state, sample, running)`.
#[inline(always)]
pub fn read_row<H: Digest32>(
    lay: &Layout,
    cfg: &Config,
    row: usize,
    sem: &[u8],
    at: usize,
    hash: H,
    state: [u8; 32],
    running: F,
) -> Result<(usize, [u8; 32], F, F), Error> {
    read_row_meta(lay, cfg.zk.is_some(), cfg.sumcheck_degree, row, sem, at, hash, state, running)
}

#[inline(always)]
fn read_semantic_rows<H: Digest32>(
    lay: &Layout,
    has_zk: bool,
    sumcheck_degree: usize,
    nch: usize,
    sem: &[u8],
    hash: H,
    mut state: [u8; 32],
    challenges: &mut [F],
    alpha: &mut [F],
) -> Result<(usize, [u8; 32], F), Error> {
    let mut running = F::ZERO;
    let mut at = 32usize;
    let mut row = 0usize;
    let mut ok = true;
    let mut err = Error::Semantic;
    while row < lay.claims_row && ok {
        match read_row_meta(lay, has_zk, sumcheck_degree, row, sem, at, hash, state, running) {
            Ok((end, next, sample, sum)) => {
                at = end;
                state = next;
                running = sum;
                if row < nch {
                    challenges[row] = sample;
                } else {
                    alpha[row - nch] = sample;
                }
                row += 1;
            }
            Err(e) => {
                err = e;
                ok = false;
            }
        }
    }
    if ok {
        Ok((at, state, running))
    } else {
        Err(err)
    }
}

/// The semantic phase on flat public bytes and borrow-free [`ConfigMeta`].
#[inline(never)]
pub fn read_semantic_flat<H: Digest32, E: FlatEvaluator>(
    lay: &Layout,
    meta: &ConfigMeta,
    seed_domain: &[u8],
    public: &[u8],
    sem: &[u8],
    eval: &E,
    hash: H,
) -> Result<SemanticOut, Error> {
    if sem.len() != lay.semantic_bytes {
        return Err(Error::Semantic);
    }
    let state = seed_flat(meta.air_binding, seed_domain, public, &sem[..32], hash)?;
    let has_zk = meta.zk.is_some();
    let nch = meta.num_challenges();
    let n = meta.log_rows as usize;
    let mut challenges = filled(nch, F::ZERO)?;
    let mut alpha = filled(n, F::ZERO)?;
    let (at, state, running) = read_semantic_rows(
        lay,
        has_zk,
        meta.sumcheck_degree,
        nch,
        sem,
        hash,
        state,
        &mut challenges,
        &mut alpha,
    )?;
    let tail = &sem[at..];
    let payload = parse_record_zk(lay, has_zk, lay.claims_row, tail)?;
    let cols = lay.cols;
    let values = decode_f_slice(payload, meta.claim_sets() * cols)?;
    let c = match eval.evaluate_flat(public, &values[..meta.num_points * cols], &alpha, &challenges) {
        Ok(v) => v,
        Err(_) => return Err(Error::Semantic),
    };
    let expected = match meta.zk {
        Some(zk) => values[meta.num_points * cols + zk.mask_col].add(challenges[nch - 1].mul(c)),
        None => c,
    };
    if running != expected {
        return Err(Error::Semantic);
    }
    Ok(SemanticOut { alpha, values, challenges, state })
}

/// The semantic phase: seed, challenge rows, rounds, claims, constraint check.
#[inline(never)]
pub fn read_semantic<H: Digest32, E: ConstraintEvaluator>(
    lay: &Layout,
    cfg: &Config,
    public: &[&[u8]],
    sem: &[u8],
    eval: &E,
    hash: H,
) -> Result<SemanticOut, Error> {
    if sem.len() != lay.semantic_bytes {
        return Err(Error::Semantic);
    }
    let state = seed(cfg, public, &sem[..32], hash)?;
    let has_zk = cfg.zk.is_some();
    let nch = cfg.num_challenges();
    let n = cfg.log_rows as usize;
    let mut challenges = filled(nch, F::ZERO)?;
    let mut alpha = filled(n, F::ZERO)?;
    let (at, state, running) = read_semantic_rows(
        lay,
        has_zk,
        cfg.sumcheck_degree,
        nch,
        sem,
        hash,
        state,
        &mut challenges,
        &mut alpha,
    )?;
    let tail = &sem[at..];
    let payload = parse_record_zk(lay, has_zk, lay.claims_row, tail)?;
    let cols = lay.cols;
    let values = decode_f_slice(payload, cfg.claim_sets() * cols)?;
    let c = match eval.evaluate(cfg, public, &values[..cfg.num_points * cols], &alpha, &challenges) {
        Ok(v) => v,
        Err(_) => return Err(Error::Semantic),
    };
    let expected = match cfg.zk {
        Some(zk) => values[cfg.num_points * cols + zk.mask_col].add(challenges[nch - 1].mul(c)),
        None => c,
    };
    if running != expected {
        return Err(Error::Semantic);
    }
    Ok(SemanticOut { alpha, values, challenges, state })
}
