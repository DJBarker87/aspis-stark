//! The opening transcript and the samplers (V2 `TranscriptF5`, `sample_ood_f_simul`).

use crate::config::Config;
use crate::error::Error;
use crate::field::{
    circle_point_from_param_f, gamma_sample_f, gamma_sample_g, ordinary_sample_f, ordinary_sample_g, QuinticCirclePoint,
    F, G,
};
use crate::heap::filled;
use alloc::vec::Vec;
use crate::hash::Digest32;

pub struct Transcript<H: Digest32> {
    pub state: [u8; 32],
    hash: H,
}

impl<H: Digest32> Transcript<H> {
    /// `H(domain || variant || semantic_state)`.
    pub fn new(hash: H, semantic_state: [u8; 32], domain: &[u8], variant: u8) -> Self {
        Self { state: hash.digest(&[domain, &[variant], &semantic_state]), hash }
    }

    pub fn resume(hash: H, state: [u8; 32]) -> Self {
        Self { state, hash }
    }

    #[inline(always)]
    pub fn absorb(&mut self, row: u8, payload: &[u8]) {
        let mut hdr = [0u8; 38];
        hdr[..32].copy_from_slice(&self.state);
        hdr[32] = 0;
        hdr[33] = 0xa0 + row;
        hdr[34..38].copy_from_slice(&(payload.len() as u32).to_le_bytes());
        let mut next = [0u8; 32];
        if payload.is_empty() {
            self.hash.digest_into(&[&hdr], &mut next);
        } else {
            self.hash.digest_into(&[&hdr, payload], &mut next);
        }
        self.state = next;
    }

    #[inline(always)]
    pub fn block(&mut self, row: u8, payload: &[u8]) -> [u8; 32] {
        self.absorb(row, payload);
        let mut buf = [0u8; 33];
        buf[..32].copy_from_slice(&self.state);
        let mut block = [0u8; 32];
        buf[32] = 1;
        self.hash.digest_into(&[&buf], &mut block);
        buf[32] = 2;
        self.hash.digest_into(&[&buf], &mut self.state);
        block
    }

    pub fn scalar_f(&mut self, row: u8, payload: &[u8], nonzero: bool) -> F {
        let block = self.block(row, payload);
        if nonzero {
            gamma_sample_f(&block)
        } else {
            ordinary_sample_f(&block)
        }
    }

    #[inline(never)]
    pub fn scalar_g(&mut self, row: u8, payload: &[u8], nonzero: bool) -> G {
        self.absorb(row, payload);
        let mut buf = [0u8; 34];
        buf[..32].copy_from_slice(&self.state);
        buf[32] = 1;
        let mut b0 = [0u8; 32];
        let mut b1 = [0u8; 32];
        buf[33] = 0;
        self.hash.digest_into(&[&buf], &mut b0);
        buf[33] = 1;
        self.hash.digest_into(&[&buf], &mut b1);
        buf[32] = 2;
        self.hash.digest_into(&[&buf[..33]], &mut self.state);
        if nonzero {
            gamma_sample_g(&b0, &b1)
        } else {
            ordinary_sample_g(&b0, &b1)
        }
    }

    /// Affine column-batching coefficients `g[0] = 1`, `g[1..cols]` in G.
    #[inline(never)]
    pub fn sample_affine_g(&mut self, row: u8, payload: &[u8], cols: usize) -> Result<Vec<G>, Error> {
        self.absorb(row, payload);
        let mut buf = [0u8; 35];
        buf[..32].copy_from_slice(&self.state);
        buf[32] = 1;
        let mut b0 = [0u8; 32];
        let mut b1 = [0u8; 32];
        let mut out = filled(cols, G::ZERO)?;
        out[0] = G::ONE;
        let mut j = 1usize;
        while j < cols {
            buf[33] = j as u8;
            buf[34] = 0;
            self.hash.digest_into(&[&buf], &mut b0);
            buf[34] = 1;
            self.hash.digest_into(&[&buf], &mut b1);
            out[j] = ordinary_sample_g(&b0, &b1);
            j += 1;
        }
        buf[32] = 2;
        self.hash.digest_into(&[&buf[..33]], &mut self.state);
        Ok(out)
    }
}

#[inline(always)]
fn contains_u32(accepted: &[u32], len: usize, cand: u32) -> bool {
    let mut seen = false;
    let mut k = 0usize;
    while k < len && !seen {
        if accepted[k] == cand {
            seen = true;
        }
        k += 1;
    }
    seen
}

#[inline(always)]
fn scan_query_block(
    block: &[u8; 32],
    mask: u32,
    nq: usize,
    query_draws: usize,
    accepted: &mut [u32],
    accepted_len: &mut usize,
    draws: &mut usize,
) -> bool {
    let mut done = false;
    let mut i = 0usize;
    while i < 8 && !done {
        if *accepted_len == nq || *draws == query_draws {
            done = true;
        } else {
            let j = 4 * i;
            let cand = u32::from_le_bytes([block[j], block[j + 1], block[j + 2], block[j + 3]]) & mask;
            *draws += 1;
            if !contains_u32(accepted, *accepted_len, cand) {
                accepted[*accepted_len] = cand;
                *accepted_len += 1;
            }
            i += 1;
        }
    }
    done
}

impl<H: Digest32> Transcript<H> {
    /// `nq` distinct fibre indices below `2^tree_levels` (borrow-free scalar parameters).
    #[inline(never)]
    pub fn queries_raw(
        &mut self,
        nq: usize,
        tree_levels: usize,
        query_blocks: usize,
        query_draws: usize,
        row: u8,
        payload: &[u8],
    ) -> Result<Vec<u32>, Error> {
        self.absorb(row, payload);
        let mask = (1u32 << (tree_levels as u32)) - 1;
        let mut accepted = filled(nq, 0u32)?;
        let mut accepted_len = 0usize;
        let mut draws = 0usize;
        let mut buf = [0u8; 33];
        let mut block = [0u8; 32];
        let mut state = self.state;
        let mut done = false;
        let mut iter = 0usize;
        while iter < query_blocks && !done {
            buf[..32].copy_from_slice(&state);
            buf[32] = 1;
            self.hash.digest_into(&[&buf], &mut block);
            buf[32] = 2;
            self.hash.digest_into(&[&buf], &mut state);
            done = scan_query_block(&block, mask, nq, query_draws, &mut accepted, &mut accepted_len, &mut draws);
            iter += 1;
        }
        self.state = state;
        if accepted_len == nq {
            Ok(accepted)
        } else {
            Err(Error::Transcript)
        }
    }

    /// `cfg.queries` distinct fibre indices below `2^tree_levels`.
    #[inline(never)]
    pub fn queries(&mut self, cfg: &Config, row: u8, payload: &[u8]) -> Result<Vec<u32>, Error> {
        self.queries_raw(cfg.queries, cfg.tree_levels(), cfg.query_blocks, cfg.query_draws, row, payload)
    }
}

#[inline(always)]
fn try_ood_attempt<H: Digest32>(
    hash: H,
    absorbed: &[u8; 32],
    draw: u8,
    c: u8,
) -> Option<QuinticCirclePoint> {
    let mut b35 = [0u8; 35];
    b35[..32].copy_from_slice(absorbed);
    b35[32] = 1;
    b35[33] = draw;
    b35[34] = c;
    let mut block = [0u8; 32];
    hash.digest_into(&[&b35], &mut block);
    let t = ordinary_sample_f(&block);
    circle_point_from_param_f(t)
}

#[inline(always)]
fn draw_one_ood<H: Digest32>(
    hash: H,
    absorbed: &[u8; 32],
    draw: u8,
    max_attempts: u8,
) -> Option<(QuinticCirclePoint, u8)> {
    let mut c = 0u8;
    while c < max_attempts {
        if let Some(pt) = try_ood_attempt(hash, absorbed, draw, c) {
            return Some((pt, c));
        }
        c += 1;
    }
    None
}

#[inline(always)]
fn draw_all_ood<H: Digest32>(
    hash: H,
    absorbed: &[u8; 32],
    npts: usize,
    max_attempts: u8,
    out: &mut [QuinticCirclePoint],
    counters: &mut [u8; crate::config::MAX_OOD],
) -> bool {
    let mut ok = true;
    let mut draw = 0usize;
    while draw < npts && ok {
        match draw_one_ood(hash, absorbed, draw as u8, max_attempts) {
            Some((pt, c)) => {
                out[draw] = pt;
                counters[draw] = c;
            }
            None => {
                ok = false;
            }
        }
        draw += 1;
    }
    ok
}

#[inline(always)]
fn ood_distinct_from(out: &[QuinticCirclePoint], a: usize, npts: usize) -> bool {
    let mut ok = true;
    let mut b = a + 1;
    while b < npts && ok {
        if out[a] == out[b] {
            ok = false;
        }
        b += 1;
    }
    ok
}

#[inline(always)]
fn ood_all_distinct(out: &[QuinticCirclePoint], npts: usize) -> bool {
    let mut ok = true;
    let mut a = 0usize;
    while a < npts && ok {
        if !ood_distinct_from(out, a, npts) {
            ok = false;
        }
        a += 1;
    }
    ok
}

/// Simultaneous out-of-domain sampler over `F \ M31` (borrow-free scalar parameters).
#[inline(never)]
pub fn sample_ood_raw<H: Digest32>(
    npts: usize,
    max_attempts: u8,
    state: [u8; 32],
    claims_row: u8,
    record: &[u8],
    hash: H,
    out: &mut [QuinticCirclePoint],
) -> Option<[u8; 32]> {
    let mut hdr = [0u8; 34];
    hdr[..32].copy_from_slice(&state);
    hdr[32] = 0;
    hdr[33] = 0xa0 + claims_row;
    let mut absorbed = [0u8; 32];
    hash.digest_into(&[&hdr, record], &mut absorbed);
    let mut counters = [0u8; crate::config::MAX_OOD];
    if !draw_all_ood(hash, &absorbed, npts, max_attempts, out, &mut counters) {
        return None;
    }
    if !ood_all_distinct(out, npts) {
        return None;
    }
    let mut buf = [0u8; 33 + crate::config::MAX_OOD];
    buf[..32].copy_from_slice(&absorbed);
    buf[32] = 2;
    let mut k = 0usize;
    while k < npts {
        buf[33 + k] = counters[k];
        k += 1;
    }
    let mut next = [0u8; 32];
    hash.digest_into(&[&buf[..33 + npts]], &mut next);
    Some(next)
}

/// Simultaneous out-of-domain sampler over `F \ M31`: absorbs the claims-row record once,
/// draws `cfg.ood_points` points with tags `[1, draw, counter]`, requires them pairwise
/// distinct, and advances once with `[2, c_0, .., c_{O-1}]`.
#[inline(never)]
pub fn sample_ood<H: Digest32>(
    cfg: &Config,
    state: [u8; 32],
    claims_row: u8,
    record: &[u8],
    hash: H,
    out: &mut [QuinticCirclePoint],
) -> Option<[u8; 32]> {
    sample_ood_raw(cfg.ood_points, cfg.ood_max_attempts, state, claims_row, record, hash, out)
}
