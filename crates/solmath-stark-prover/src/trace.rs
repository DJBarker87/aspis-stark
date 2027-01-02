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

fn rd_u32_le(b: &[u8], at: usize) -> u32 {
    u32::from_le_bytes([b[at], b[at + 1], b[at + 2], b[at + 3]])
}

fn encode_u32_col(col: &[u32], out: &mut Vec<u8>) {
    let mut i = 0usize;
    while i < col.len() {
        out.extend_from_slice(&col[i].to_le_bytes());
        i += 1;
    }
}

fn encode_f_col(col: &[F], out: &mut Vec<u8>) {
    let mut i = 0usize;
    while i < col.len() {
        let v = col[i].0;
        out.extend_from_slice(&v[0].to_le_bytes());
        out.extend_from_slice(&v[1].to_le_bytes());
        out.extend_from_slice(&v[2].to_le_bytes());
        out.extend_from_slice(&v[3].to_le_bytes());
        out.extend_from_slice(&v[4].to_le_bytes());
        i += 1;
    }
}

fn magic_matches(b: &[u8]) -> bool {
    b[0] == MAGIC[0]
        && b[1] == MAGIC[1]
        && b[2] == MAGIC[2]
        && b[3] == MAGIC[3]
        && b[4] == MAGIC[4]
        && b[5] == MAGIC[5]
        && b[6] == MAGIC[6]
        && b[7] == MAGIC[7]
}

fn decode_u32_col(b: &[u8], at: &mut usize, rows: usize) -> Result<Vec<u32>, TraceError> {
    let mut col = Vec::with_capacity(rows);
    let mut ok = true;
    let mut r = 0usize;
    while r < rows && ok {
        let v = rd_u32_le(b, *at);
        *at += 4;
        if v < P {
            col.push(v);
        } else {
            ok = false;
        }
        r += 1;
    }
    if ok {
        Ok(col)
    } else {
        Err(TraceError::NonCanonical)
    }
}

fn decode_f_col(b: &[u8], at: &mut usize, rows: usize) -> Result<Vec<F>, TraceError> {
    let mut col = Vec::with_capacity(rows);
    let mut ok = true;
    let mut r = 0usize;
    while r < rows && ok {
        let v0 = rd_u32_le(b, *at);
        let v1 = rd_u32_le(b, *at + 4);
        let v2 = rd_u32_le(b, *at + 8);
        let v3 = rd_u32_le(b, *at + 12);
        let v4 = rd_u32_le(b, *at + 16);
        *at += 20;
        if v0 < P && v1 < P && v2 < P && v3 < P && v4 < P {
            col.push(F([v0, v1, v2, v3, v4]));
        } else {
            ok = false;
        }
        r += 1;
    }
    if ok {
        Ok(col)
    } else {
        Err(TraceError::NonCanonical)
    }
}

impl TraceFile {
    pub fn encode(&self) -> Vec<u8> {
        let mut out = Vec::new();
        out.extend_from_slice(MAGIC);
        out.extend_from_slice(&self.log_rows.to_le_bytes());
        out.extend_from_slice(&(self.base.len() as u32).to_le_bytes());
        out.extend_from_slice(&(self.c1_ext.len() as u32).to_le_bytes());
        let mut i = 0usize;
        while i < self.base.len() {
            encode_u32_col(&self.base[i], &mut out);
            i += 1;
        }
        let mut j = 0usize;
        while j < self.c1_ext.len() {
            encode_f_col(&self.c1_ext[j], &mut out);
            j += 1;
        }
        out
    }

    pub fn decode(b: &[u8]) -> Result<TraceFile, TraceError> {
        if b.len() < 20 || !magic_matches(b) {
            return Err(TraceError::Magic);
        }
        let log_rows = rd_u32_le(b, 8);
        let n_base = rd_u32_le(b, 12) as usize;
        let n_c1 = rd_u32_le(b, 16) as usize;
        if log_rows > 24 || n_base > 255 || n_c1 > 255 {
            return Err(TraceError::TooLarge);
        }
        let rows = 1usize << log_rows;
        if b.len() != 20 + 4 * rows * (n_base + 5 * n_c1) {
            return Err(TraceError::Length);
        }
        let mut at = 20usize;
        let mut base = Vec::with_capacity(n_base);
        let mut err: Option<TraceError> = None;
        let mut i = 0usize;
        while i < n_base && err.is_none() {
            match decode_u32_col(b, &mut at, rows) {
                Ok(c) => base.push(c),
                Err(e) => err = Some(e),
            }
            i += 1;
        }
        if let Some(e) = err {
            return Err(e);
        }
        let mut c1_ext = Vec::with_capacity(n_c1);
        let mut j = 0usize;
        while j < n_c1 && err.is_none() {
            match decode_f_col(b, &mut at, rows) {
                Ok(c) => c1_ext.push(c),
                Err(e) => err = Some(e),
            }
            j += 1;
        }
        match err {
            Some(e) => Err(e),
            None => Ok(TraceFile { log_rows, base, c1_ext }),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn round_trip_and_rejections() {
        let t = TraceFile {
            log_rows: 2,
            base: vec![vec![1, 2, 3, 4]],
            c1_ext: vec![vec![F([5, 6, 7, 8, 9]); 4]],
        };
        let b = t.encode();
        assert_eq!(TraceFile::decode(&b), Ok(t));
        assert_eq!(TraceFile::decode(&b[..b.len() - 1]), Err(TraceError::Length));
        let mut bad = b.clone();
        bad[20..24].copy_from_slice(&P.to_le_bytes());
        assert_eq!(TraceFile::decode(&bad), Err(TraceError::NonCanonical));
    }
}
