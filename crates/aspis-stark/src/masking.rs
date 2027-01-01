//! Mask functional for an AIR with a gated prefix. See ZK-DESIGN.md.
use crate::{field::F, Config, ZkWeights};

/// The disabled variant has the same zero functional as NoZk.
#[derive(Clone, Copy)]
pub enum AirWeights {
    Disabled,
    Prefix,
}

impl ZkWeights for AirWeights {
    #[inline(never)]
    fn accumulate(&self, cfg: &Config, m: &mut [[F; 4]; 4], alpha: &[F], eq: &[F], k_mask: F) {
        if matches!(self, Self::Disabled) {
            return;
        }
        // The active gate makes the boundary functional zero. Coefficients
        // of p_i are contiguous at the end of D in coefficient order.
        let width = cfg.sumcheck_degree + 1;
        let mut j = (1usize << cfg.log_rows) - width * alpha.len();
        for &x in alpha {
            let mut power = k_mask;
            for _ in 0..width {
                let slot = &mut m[j & 3][(j >> 2) & 3];
                *slot = power.mul_add(eq[j >> 4], *slot);
                power = power.mul(x);
                j += 1;
            }
        }
    }
}
