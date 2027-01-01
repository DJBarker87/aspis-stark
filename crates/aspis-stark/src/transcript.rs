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

    /// `cfg.queries` distinct fibre indices below `2^tree_levels`.
    #[inline(never)]
    pub fn queries(&mut self, cfg: &Config, row: u8, payload: &[u8]) -> Result<Vec<u32>, Error> {
        self.absorb(row, payload);
        let nq = cfg.queries;
        let mask = (1u32 << (cfg.tree_levels() as u32)) - 1;
        let mut accepted = filled(nq, 0u32)?;
        let mut accepted_len = 0usize;
        let mut draws = 0usize;
        let mut buf = [0u8; 33];
        let mut block = [0u8; 32];
        let mut state = self.state;
        let mut iter = 0usize;
        while iter < cfg.query_blocks {
            buf[..32].copy_from_slice(&state);
            buf[32] = 1;
            self.hash.digest_into(&[&buf], &mut block);
            buf[32] = 2;
            self.hash.digest_into(&[&buf], &mut state);
            let mut done = false;
            let mut i = 0usize;
            while i < 8 {
                if accepted_len == nq || draws == cfg.query_draws {
                    done = true;
                    break;
                }
                let j = 4 * i;
                let cand = u32::from_le_bytes([block[j], block[j + 1], block[j + 2], block[j + 3]]) & mask;
                draws += 1;
                let mut seen = false;
                let mut k = 0usize;
                while k < accepted_len {
                    if accepted[k] == cand {
                        seen = true;
                        break;
                    }
                    k += 1;
                }
                if !seen {
                    accepted[accepted_len] = cand;
                    accepted_len += 1;
                }
                i += 1;
            }
            if done {
                break;
            }
            iter += 1;
        }
        self.state = state;
        if accepted_len == nq {
            Ok(accepted)
        } else {
            Err(Error::Transcript)
        }
    }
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
    let npts = cfg.ood_points;
    let mut hdr = [0u8; 34];
    hdr[..32].copy_from_slice(&state);
    hdr[32] = 0;
    hdr[33] = 0xa0 + claims_row;
    let mut buf = [0u8; 33 + crate::config::MAX_OOD];
    let absorbed_out: &mut [u8; 32] = (&mut buf[..32]).try_into().unwrap();
    hash.digest_into(&[&hdr, record], absorbed_out);
    buf[32] = 1;
    let mut block = [0u8; 32];
    let mut counters = [0u8; crate::config::MAX_OOD];
    let mut draw = 0usize;
    while draw < npts {
        buf[33] = draw as u8;
        let mut c = 0u8;
        let mut found = false;
        while c < cfg.ood_max_attempts {
            buf[34] = c;
            hash.digest_into(&[&buf[..35]], &mut block);
            let t = ordinary_sample_f(&block);
            if let Some(pt) = circle_point_from_param_f(t) {
                out[draw] = pt;
                counters[draw] = c;
                found = true;
                break;
            }
            c += 1;
        }
        if !found {
            return None;
        }
        draw += 1;
    }
    let mut a = 0usize;
    while a < npts {
        let mut b = a + 1;
        while b < npts {
            if out[a] == out[b] {
                return None;
            }
            b += 1;
        }
        a += 1;
    }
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
