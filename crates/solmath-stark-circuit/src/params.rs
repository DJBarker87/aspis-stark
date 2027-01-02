//! Automatic choice of the protocol parameters.
//!
//! For every blowup `b` with `n + b` at most the domain bound and every
//! number of out-of-domain points, the smallest query count that passes
//! `config_ok128` is found; among these the configuration with the lowest
//! `VERIFY` ceiling is chosen (ties: smaller proof).

use crate::compile::{model, with_protocol, CompileError, Params, Shape, DEFAULT_MAX_LOG_DOMAIN};
use crate::compile::Chosen;
use solmath_stark_air::ok128;

pub(crate) fn secure(shape: &Shape, b: u8, q: u8, ood: u8) -> bool {
    let d = with_protocol(&shape.desc, b, q, ood);
    match ok128::derive(&model(&d, b, q, ood, shape.desc.protocol.sumcheck_degree)) {
        Some(c) => ok128::fits128_ok(
            &c,
            d.protocol.ood_max_attempts as u32,
            d.protocol.query_blocks as u32,
            [
                d.protocol.slot_nodes[0] as u32,
                d.protocol.slot_nodes[1] as u32,
                d.protocol.slot_nodes[2] as u32,
            ],
        ),
        None => false,
    }
}

/// Largest `e` with `upper <= 2^-e` (0 if the model configuration is not well formed).
pub(crate) fn bits(shape: &Shape, b: u8, q: u8, ood: u8) -> u32 {
    let d = with_protocol(&shape.desc, b, q, ood);
    let c = match ok128::derive(&model(&d, b, q, ood, shape.desc.protocol.sumcheck_degree)) {
        Some(c) if ok128::wf(&c) => c,
        _ => return 0,
    };
    ok128::bits(&c)
}

/// `(verify ceiling, proof bytes)` of a configuration.
pub(crate) fn cost(shape: &Shape, b: u8, q: u8, ood: u8) -> (u64, usize) {
    let d = with_protocol(&shape.desc, b, q, ood);
    let bytes = solmath_stark_air::builder::encode(&d);
    let air = solmath_stark_air::view(&bytes).expect("encoded description");
    let cfg = solmath_stark_air::stark_config(&air, solmath_stark::AirBinding::Hash([0u8; 32]));
    let proof = solmath_stark::layout::Layout::new(&cfg).proof_bytes;
    let ceil = solmath_stark_air::ceiling::air_verify_ceiling(&air, &cfg, shape.ceiling);
    (ceil, proof)
}

/// Identity tau spreads every suffix evenly across the four channels.
pub(crate) fn capacity(shape: &Shape, q: u8, ood: u8) -> Option<u32> {
    let d = &shape.desc;
    if !d.masked { return Some(0); }
    let n = d.log_rows as u32;
    let rows = 1u32 << n;
    let h = n * (d.protocol.sumcheck_degree as u32 + 1);
    let points = d.openings.len() as u32 + 1 + ood as u32;
    let fibres = 4 * q as u32;
    if rows < h + points - 1 + fibres { return None; }
    let Some(w) = shape.alignment else {
        let bytes = solmath_stark_air::builder::encode(d);
        let air = solmath_stark_air::view(&bytes).ok()?;
        return air.padding_fits(d.tau[0], q as u32, 5 * points + fibres)
            .then_some(air.active_rows() as u32);
    };
    let mut a = rows.checked_sub(5 * points + fibres)?;
    if d.openings.contains(&solmath_stark_air::builder::SUCCESSOR) || a == rows/2 {
        a = a.checked_sub(1)?;
    }
    a -= a % w;
    (a >= d.active[0].1).then_some(a)
}

pub(crate) fn choose(shape: &Shape, p: Params) -> Result<Chosen, CompileError> {
    let n = shape.desc.log_rows;
    let maxdom = p.max_log_domain.unwrap_or(DEFAULT_MAX_LOG_DOMAIN).min(28);
    if n >= maxdom && p.log_blowup.is_none() {
        return Err(CompileError::NoSecureConfig(format!("2^{n} rows leave no blowup under the prover domain bound 2^{maxdom}")));
    }
    let bs: Vec<u8> = match p.log_blowup {
        Some(b) => {
            if b == 0 || n + b > 28 {
                return Err(CompileError::Limit(format!("log_blowup {b} at 2^{n} rows: the format needs 1 <= log_blowup and log_rows + log_blowup <= 28")));
            }
            vec![b]
        }
        None => (1..=maxdom - n).collect(),
    };
    let oods: Vec<u8> = match p.ood_points {
        Some(k) if (1..=4).contains(&k) => vec![k],
        Some(k) => return Err(CompileError::Limit(format!("ood_points {k}: the format allows 1 to 4"))),
        None => (1..=4).collect(),
    };
    let mut best: Option<(u64, usize, Chosen)> = None;
    let mut best_key = None;
    let mut best_bits = 0u32;
    for &b in &bs {
        for &ood in &oods {
            let q = match p.queries {
                Some(q) => {
                    if !(1..=64).contains(&q) {
                        return Err(CompileError::Limit(format!("queries {q}: the format allows 1 to 64")));
                    }
                    if !secure(shape, b, q, ood) {
                        best_bits = best_bits.max(bits(shape, b, q, ood));
                        continue;
                    }
                    q
                }
                None => {
                    if !secure(shape, b, 64, ood) {
                        best_bits = best_bits.max(bits(shape, b, 64, ood));
                        continue;
                    }
                    let (mut lo, mut hi) = (1u8, 64u8);
                    while lo < hi {
                        let mid = (lo + hi) / 2;
                        if secure(shape, b, mid, ood) {
                            hi = mid
                        } else {
                            lo = mid + 1
                        }
                    }
                    lo
                }
            };
            let Some(cap) = capacity(shape, q, ood) else { continue; };
            let (c, pb) = cost(shape, b, q, ood);
            let ch = Chosen {
                log_rows: n,
                log_blowup: b,
                queries: q,
                ood_points: ood,
                sumcheck_degree: shape.desc.protocol.sumcheck_degree,
                security_bits: 0,
            };
            let key = (c > crate::ceiling::MAX_VERIFY_CEILING, u32::MAX - cap, c, pb);
            if best_key.is_none_or(|old| key < old) {
                best_key = Some(key);
                best = Some((c, pb, ch));
            }
        }
    }
    match best {
        Some((_, _, mut ch)) => {
            ch.security_bits = bits(shape, ch.log_blowup, ch.queries, ch.ood_points);
            Ok(ch)
        }
        None => Err(CompileError::NoSecureConfig(format!(
            "with log_rows + log_blowup at most {maxdom} and at most 64 queries the best registration bound is 2^-{best_bits}"
        ))),
    }
}
