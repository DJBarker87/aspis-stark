//! Trace file format of `examples/prove_air.rs`.
//!
//! All integers little-endian:
//!
//! | bytes | field |
//! |---|---|
//! | 8 | magic `ASTRACE1` |
//! | 4 | `log_rows` |
//! | 4 | `n_base`, the number of base (M31) columns |
//! | 4 | `n_c1`, the number of C1 extension columns |
//! | `4 n_base 2^log_rows` | base columns, column after column, one canonical `u32` per row |
//! | `20 n_c1 2^log_rows` | C1 extension columns, column after column, five canonical `u32` limbs per row |
//!
//! The C2 columns are not in the file: the prover builds them from the description after
//! the first challenges. Values must be below `2^31 - 1`.

use crate::F;

pub const MAGIC: &[u8; 8] = b"ASTRACE1";
const P: u32 = 0x7fff_ffff;

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct TraceFile {
    pub log_rows: u32,
    pub base: Vec<Vec<u32>>,
    pub c1_ext: Vec<Vec<F>>,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum TraceError {
    Magic,
    Length,
    NonCanonical,
    TooLarge,
}

impl TraceFile {
    pub fn encode(&self) -> Vec<u8> {
        let mut out = Vec::new();
        out.extend_from_slice(MAGIC);
        out.extend_from_slice(&self.log_rows.to_le_bytes());
        out.extend_from_slice(&(self.base.len() as u32).to_le_bytes());
        out.extend_from_slice(&(self.c1_ext.len() as u32).to_le_bytes());
        for c in &self.base {
            for v in c {
                out.extend_from_slice(&v.to_le_bytes());
            }
        }
        for c in &self.c1_ext {
            for v in c {
                for l in v.0 {
                    out.extend_from_slice(&l.to_le_bytes());
                }
            }
        }
        out
    }

    pub fn decode(b: &[u8]) -> Result<TraceFile, TraceError> {
        if b.len() < 20 || &b[..8] != MAGIC {
            return Err(TraceError::Magic);
        }
        let u = |at: usize| u32::from_le_bytes(b[at..at + 4].try_into().unwrap());
        let (log_rows, n_base, n_c1) = (u(8), u(12) as usize, u(16) as usize);
        if log_rows > 24 || n_base > 255 || n_c1 > 255 {
            return Err(TraceError::TooLarge);
        }
        let rows = 1usize << log_rows;
        if b.len() != 20 + 4 * rows * (n_base + 5 * n_c1) {
            return Err(TraceError::Length);
        }
        let mut at = 20;
        let mut next = || {
            let v = u(at);
            at += 4;
            if v < P {
                Ok(v)
            } else {
                Err(TraceError::NonCanonical)
            }
        };
        let mut base = vec![vec![0u32; rows]; n_base];
        for c in base.iter_mut() {
            for v in c.iter_mut() {
                *v = next()?;
            }
        }
        let mut c1_ext = vec![vec![F::ZERO; rows]; n_c1];
        for c in c1_ext.iter_mut() {
            for v in c.iter_mut() {
                *v = F([next()?, next()?, next()?, next()?, next()?]);
            }
        }
        Ok(TraceFile { log_rows, base, c1_ext })
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn round_trip_and_rejections() {
        let t = TraceFile { log_rows: 2, base: vec![vec![1, 2, 3, 4]], c1_ext: vec![vec![F([5, 6, 7, 8, 9]); 4]] };
        let b = t.encode();
        assert_eq!(TraceFile::decode(&b), Ok(t));
        assert_eq!(TraceFile::decode(&b[..b.len() - 1]), Err(TraceError::Length));
        let mut bad = b.clone();
        bad[20..24].copy_from_slice(&P.to_le_bytes());
        assert_eq!(TraceFile::decode(&bad), Err(TraceError::NonCanonical));
    }
}
