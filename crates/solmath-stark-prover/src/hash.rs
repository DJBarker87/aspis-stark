//! Native SHA-256 behind `solmath_stark::Digest32`.

use solmath_stark::Digest32;
use sha2::{Digest, Sha256 as Sha};

#[derive(Clone, Copy, Debug, Default)]
pub struct Sha256;

impl Digest32 for Sha256 {
    #[inline]
    fn digest(&self, parts: &[&[u8]]) -> [u8; 32] {
        let mut h = Sha::new();
        for p in parts {
            h.update(p);
        }
        h.finalize().into()
    }
}
