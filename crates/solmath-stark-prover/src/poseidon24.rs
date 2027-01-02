//! Reference Poseidon2-24 over M31 with the V2 sixteen-row block trace, for building traces
//! of AIRs that use the `POS2` macro-instruction.
//!
//! The constant tables are copied from solmath-fields 0.1.0 `src/poseidon2.rs` (`INITIAL`,
//! `FINAL`, `INTERNAL`; Plonky3 `default_mersenne31_poseidon2_24`); the internal shifts are
//! `0, 1, ..., 22` (AIR-FORMAT.md section 3.6).

pub const INITIAL: [[u32; 24]; 4] = [
    [
        0x1feaba61, 0x53224454, 0x6bceb9e2, 0x5019f9b4, 0x48726592, 0x2b22d0a8, 0x6151bbf9,
        0x2f474b21, 0x2eb5f337, 0x3b645d87, 0x0942cef0, 0x65228c52, 0x78ffb30f, 0x4d2837c8,
        0x0e17ac4f, 0x05546686, 0x046c06cc, 0x0b51c3b6, 0x568db763, 0x38b334e4, 0x57f5acf0,
        0x19d32611, 0x77d02f4b, 0x6c82e9b8,
    ],
    [
        0x7148c1b6, 0x08067c75, 0x46d1e8c9, 0x30973b07, 0x20614f3b, 0x5c3ff851, 0x30503329,
        0x4972e7cc, 0x02d1d8bc, 0x09d5bfa6, 0x097104c0, 0x7ba49a34, 0x4a07c2fc, 0x24c1ee69,
        0x28a6ab41, 0x5d9108a0, 0x3a7851c7, 0x1dd495f9, 0x12b49ff4, 0x7bad5760, 0x5fed64c2,
        0x66f5c96c, 0x7eafbd02, 0x39b3593b,
    ],
    [
        0x4a653b49, 0x75091dc1, 0x56e488e0, 0x1704a355, 0x745e4ff3, 0x392ef16e, 0x31e33fdf,
        0x02c28c66, 0x36c3083a, 0x3104d1fa, 0x5b03cda3, 0x6641e1af, 0x37754b56, 0x396f5af9,
        0x1a1a461a, 0x688e26f2, 0x6f829784, 0x1bb91d69, 0x5b788016, 0x704aa5c5, 0x0181869c,
        0x41211e56, 0x0ce803a0, 0x23bff3a0,
    ],
    [
        0x17fb7064, 0x47317220, 0x76914b53, 0x219c1905, 0x16655528, 0x4df35544, 0x60808465,
        0x3350f833, 0x03bccdc7, 0x0a87180a, 0x017a99f5, 0x6e945726, 0x15445504, 0x780533b1,
        0x3b91bf38, 0x3fc77eb1, 0x4b4d960e, 0x3cd93d2e, 0x0ea4e976, 0x1d5306cc, 0x3a7ac284,
        0x0ec22934, 0x4d979713, 0x51a41c65,
    ],
];

pub const FINAL: [[u32; 24]; 4] = [
    [
        0x1c662299, 0x057c955a, 0x7ab6c0f2, 0x25a6ad0a, 0x75850b58, 0x48fd3793, 0x0b4366b1,
        0x0fdd0d49, 0x7db419f9, 0x49b9cc0f, 0x48949716, 0x29c35890, 0x76445485, 0x1c27d30c,
        0x10aa7a3b, 0x30f34fb6, 0x6fe06435, 0x02135ecd, 0x6caaba96, 0x3eb290d0, 0x22fd8d3b,
        0x768b1525, 0x5be95814, 0x523d7fe9,
    ],
    [
        0x55e94cec, 0x47c42e1f, 0x1aa53b5e, 0x2fd1fe7e, 0x59230e91, 0x7472da66, 0x6443f2df,
        0x2d9de19d, 0x6f7f6a84, 0x77800430, 0x0f014bc8, 0x7bf3d095, 0x26afd318, 0x582561f7,
        0x5ee3198c, 0x6acc0000, 0x2f315e26, 0x27cac040, 0x2595081e, 0x5963b7da, 0x7e073565,
        0x6cf3f5f1, 0x09f8a3a4, 0x0da8ccfe,
    ],
    [
        0x60be2365, 0x7ed742f5, 0x668b8031, 0x4bb03494, 0x59019333, 0x700e2878, 0x1cc45856,
        0x1d1617f7, 0x7b988da6, 0x4eb4936c, 0x78c9f87e, 0x63ce3e94, 0x7178341b, 0x45bc2f86,
        0x05b775bc, 0x704b0244, 0x29eed278, 0x47f43032, 0x2127b2e5, 0x1997903f, 0x24b3ce03,
        0x0c32298c, 0x7d2b6f3a, 0x17fcaa81,
    ],
    [
        0x72f37fef, 0x3028e7a9, 0x5edd4d96, 0x1f96583b, 0x4cd6918a, 0x14880f0e, 0x69170359,
        0x173cbd33, 0x0969e7f4, 0x6e7f23ab, 0x6182ea87, 0x4dcb1f5c, 0x585fa113, 0x729cb3b6,
        0x01b3a27a, 0x1ba173e7, 0x4b33bcea, 0x63d93bbb, 0x6b3fbf99, 0x6f17e9d1, 0x0c3dd8ba,
        0x0bc1f9a8, 0x64d3f370, 0x465a6a18,
    ],
];

pub const INTERNAL: [u32; 22] = [
    0x22776a11, 0x5fa34268, 0x1415528d, 0x563fbd14, 0x34f45244, 0x120ea1b6, 0x261368a5, 0x27665ec1,
    0x36be2805, 0x345c4784, 0x17efdcc1, 0x393e6530, 0x6da0b4b8, 0x31e5ded3, 0x675b27ac, 0x0ae88c30,
    0x577841cc, 0x5fe06dec, 0x56b0691a, 0x7242de1f, 0x3c377529, 0x339b7523,
];

pub const SHIFTS: [u8; 23] = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22];

const P: u64 = 0x7fff_ffff;

/// Round constants and internal shifts of a `POS2` description.
#[derive(Clone, Debug)]
pub struct Params {
    pub rc_initial: [[u32; 24]; 4],
    pub rc_final: [[u32; 24]; 4],
    pub rc_internal: [u32; 22],
    pub shifts: [u8; 23],
}

impl Params {
    pub fn plonky3() -> Params {
        Params { rc_initial: INITIAL, rc_final: FINAL, rc_internal: INTERNAL, shifts: SHIFTS }
    }
}

fn sb(x: u64) -> u64 {
    let x2 = x * x % P;
    let x4 = x2 * x2 % P;
    x4 * x % P
}

/// External layer `E`: circulant `M4` per group of four, then the sum over groups.
pub fn external(s: &mut [u64; 24]) {
    let mut t = [0u64; 24];
    for g in 0..6 {
        let (a, b, c, d) = (s[4 * g], s[4 * g + 1], s[4 * g + 2], s[4 * g + 3]);
        t[4 * g] = (2 * a + 3 * b + c + d) % P;
        t[4 * g + 1] = (a + 2 * b + 3 * c + d) % P;
        t[4 * g + 2] = (a + b + 2 * c + 3 * d) % P;
        t[4 * g + 3] = (3 * a + b + c + 2 * d) % P;
    }
    let mut col = [0u64; 4];
    for i in 0..24 {
        col[i % 4] = (col[i % 4] + t[i]) % P;
    }
    for i in 0..24 {
        s[i] = (t[i] + col[i % 4]) % P;
    }
}

/// Internal layer `I`: `s0' = S - 2 s0`, `si' = S + 2^shift[i-1] si`.
pub fn internal(s: &mut [u64; 24], shifts: &[u8; 23]) {
    let sum = s.iter().fold(0u64, |a, v| (a + v) % P);
    s[0] = (sum + 2 * P - 2 * s[0]) % P;
    for i in 1..24 {
        let m = (1u64 << shifts[i - 1]) % P;
        s[i] = (sum + m * s[i] % P) % P;
    }
}

fn full(s: &mut [u64; 24], rc: &[u32; 24]) {
    for i in 0..24 {
        s[i] = sb((s[i] + rc[i] as u64) % P);
    }
    external(s);
}

fn partial(s: &mut [u64; 24], rc: u32, shifts: &[u8; 23]) {
    s[0] = sb((s[0] + rc as u64) % P);
    internal(s, shifts);
}

/// Permutes `state` and returns the twelve block rows (local rows 0..=11: input, then the
/// state after each row's rounds) and the partial-round witnesses of local rows 2..=5.
pub fn permute_block(state: &[u32; 24], pp: &Params) -> ([[u32; 24]; 12], [[u32; 3]; 4]) {
    let mut s: [u64; 24] = core::array::from_fn(|i| state[i] as u64);
    let mut rows = [[0u32; 24]; 12];
    let mut aux = [[0u32; 3]; 4];
    let snap = |s: &[u64; 24]| -> [u32; 24] { core::array::from_fn(|i| s[i] as u32) };
    rows[0] = snap(&s);
    external(&mut s);
    full(&mut s, &pp.rc_initial[0]);
    full(&mut s, &pp.rc_initial[1]);
    rows[1] = snap(&s);
    full(&mut s, &pp.rc_initial[2]);
    full(&mut s, &pp.rc_initial[3]);
    rows[2] = snap(&s);
    for q in 0..4 {
        for j in 0..4 {
            partial(&mut s, pp.rc_internal[4 * q + j], &pp.shifts);
            if j < 3 {
                aux[q][j] = s[0] as u32;
            }
        }
        rows[3 + q] = snap(&s);
    }
    for m in 0..3 {
        partial(&mut s, pp.rc_internal[16 + 2 * m], &pp.shifts);
        partial(&mut s, pp.rc_internal[17 + 2 * m], &pp.shifts);
        rows[7 + m] = snap(&s);
    }
    full(&mut s, &pp.rc_final[0]);
    full(&mut s, &pp.rc_final[1]);
    rows[10] = snap(&s);
    full(&mut s, &pp.rc_final[2]);
    full(&mut s, &pp.rc_final[3]);
    rows[11] = snap(&s);
    (rows, aux)
}

#[cfg(test)]
mod tests {
    use super::*;
    use solmath_fields::M31;

    #[test]
    fn block_output_is_the_solmath_permutation() {
        let input: [u32; 24] = core::array::from_fn(|i| 12345 + 777 * i as u32);
        let (rows, _) = permute_block(&input, &Params::plonky3());
        let mut st: [M31; 24] = core::array::from_fn(|i| M31::new(input[i]).unwrap());
        solmath_fields::poseidon2::permute(&mut st);
        assert_eq!(rows[11], core::array::from_fn(|i| st[i].get()));
    }
}
