//! Seed, semantic rows, sumcheck rounds, claims and the constraint check
//! (V2 `read_state_f5_with_slices`, `read_rows`, `read_row`, `wide_round_f5`).

use crate::config::{AirBinding, Config};
use crate::error::Error;
use crate::evaluator::ConstraintEvaluator;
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
pub fn parse_record<'b>(lay: &Layout, cfg: &Config, row: usize, record: &'b [u8]) -> Result<&'b [u8], Error> {
    let Some((tag, size)) = lay.row_shape(cfg, row) else {
        return Err(Error::Semantic);
    };
    if record.len() != RECORD_HEADER + size || record[0] != tag || record[1..5] != (size as u32).to_le_bytes() {
        return Err(Error::Semantic);
    }
    Ok(&record[RECORD_HEADER..])
}

#[inline(never)]
pub fn decode_f_slice(bytes: &[u8], count: usize) -> Result<Vec<F>, Error> {
    if bytes.len() != count * F_BYTES {
        return Err(Error::Semantic);
    }
    let mut out = filled(count, F::ZERO)?;
    let mut bad = 0u32;
    for (i, b) in bytes.chunks_exact(20).enumerate() {
        let l0 = u32::from_le_bytes([b[0], b[1], b[2], b[3]]);
        let l1 = u32::from_le_bytes([b[4], b[5], b[6], b[7]]);
        let l2 = u32::from_le_bytes([b[8], b[9], b[10], b[11]]);
        let l3 = u32::from_le_bytes([b[12], b[13], b[14], b[15]]);
        let l4 = u32::from_le_bytes([b[16], b[17], b[18], b[19]]);
        bad |= (l0 | l0.wrapping_add(1))
            | (l1 | l1.wrapping_add(1))
            | (l2 | l2.wrapping_add(1))
            | (l3 | l3.wrapping_add(1))
            | (l4 | l4.wrapping_add(1));
        out[i] = F([l0, l1, l2, l3, l4]);
    }
    if bad & 0x8000_0000 != 0 {
        return Err(Error::Semantic);
    }
    Ok(out)
}

/// One sumcheck round: `bytes` holds `c0, c2, .., c_deg`; `c1 = running - 2 c0 - sum c_{>=2}`;
/// returns the round polynomial at `alpha`.
#[inline(never)]
pub fn round_eval(bytes: &[u8], deg: usize, running: F, alpha: F) -> Result<F, Error> {
    if bytes.len() != deg * F_BYTES {
        return Err(Error::Semantic);
    }
    let c0 = field_f(bytes, 0);
    let mut bad = (c0.0[0] | c0.0[0].wrapping_add(1))
        | (c0.0[1] | c0.0[1].wrapping_add(1))
        | (c0.0[2] | c0.0[2].wrapping_add(1))
        | (c0.0[3] | c0.0[3].wrapping_add(1))
        | (c0.0[4] | c0.0[4].wrapping_add(1));
    let mut s0 = 2 * c0.0[0] as u64;
    let mut s1 = 2 * c0.0[1] as u64;
    let mut s2 = 2 * c0.0[2] as u64;
    let mut s3 = 2 * c0.0[3] as u64;
    let mut s4 = 2 * c0.0[4] as u64;
    let mut idx = 1usize;
    while idx < deg {
        let v = field_f(bytes, idx);
        let l0 = v.0[0];
        let l1 = v.0[1];
        let l2 = v.0[2];
        let l3 = v.0[3];
        let l4 = v.0[4];
        bad |= (l0 | l0.wrapping_add(1))
            | (l1 | l1.wrapping_add(1))
            | (l2 | l2.wrapping_add(1))
            | (l3 | l3.wrapping_add(1))
            | (l4 | l4.wrapping_add(1));
        s0 += l0 as u64;
        s1 += l1 as u64;
        s2 += l2 as u64;
        s3 += l3 as u64;
        s4 += l4 as u64;
        idx += 1;
    }
    if bad & 0x8000_0000 != 0 {
        return Err(Error::Semantic);
    }
    let sums = [red_u64(s0), red_u64(s1), red_u64(s2), red_u64(s3), red_u64(s4)];
    let mut c1_limbs = [0u32; 5];
    let mut k = 0;
    while k < 5 {
        c1_limbs[k] = if running.0[k] >= sums[k] { running.0[k] - sums[k] } else { running.0[k] + P_U32 - sums[k] };
        k += 1;
    }
    let c1 = F(c1_limbs);
    let p_alpha = Prepared::new(alpha);
    let mut acc = field_f(bytes, deg - 1);
    let mut j = deg - 1;
    while j > 1 {
        j -= 1;
        acc = p_alpha.mul_add(acc, field_f(bytes, j));
    }
    acc = p_alpha.mul_add(acc, c1);
    acc = p_alpha.mul_add(acc, c0);
    Ok(acc)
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
    mut state: [u8; 32],
    running: F,
) -> Result<(usize, [u8; 32], F, F), Error> {
    let size = match lay.row_shape(cfg, row) {
        Some(v) => v.1,
        None => return Err(Error::Semantic),
    };
    let end = at + RECORD_HEADER + size;
    let record = match sem.get(at..end) {
        Some(v) => v,
        None => return Err(Error::Semantic),
    };
    let payload = parse_record(lay, cfg, row, record)?;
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
        if cfg.zk.is_some() && row + 1 == lay.first_round_row {
            match F::from_le_bytes(payload) {
                Some(v) => v,
                None => return Err(Error::Semantic),
            }
        } else {
            running
        }
    } else {
        round_eval(payload, cfg.sumcheck_degree, running, sample)?
    };
    Ok((end, state, sample, sum))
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
    let mut state = seed(cfg, public, &sem[..32], hash)?;
    let nch = cfg.num_challenges();
    let n = cfg.log_rows as usize;
    let mut challenges = filled(nch, F::ZERO)?;
    let mut alpha = filled(n, F::ZERO)?;
    let mut running = F::ZERO;
    let mut at = 32usize;
    let mut row = 0usize;
    while row < lay.claims_row {
        let (end, next, sample, sum) = read_row(lay, cfg, row, sem, at, hash, state, running)?;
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
    let tail = &sem[at..];
    let payload = parse_record(lay, cfg, lay.claims_row, tail)?;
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
