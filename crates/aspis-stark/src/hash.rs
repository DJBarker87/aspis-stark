//! The hash interface of the verifier: SHA-256 over a list of byte slices (the Solana
//! `sol_sha256` syscall on chain, any SHA-256 implementation on a host).

/// SHA-256 of the concatenation of `parts`.
pub trait Digest32: Copy {
    fn digest(&self, parts: &[&[u8]]) -> [u8; 32];

    /// The same digest written into a caller-owned buffer. Must equal `digest`.
    #[inline(always)]
    fn digest_into(&self, parts: &[&[u8]], out: &mut [u8; 32]) {
        *out = self.digest(parts);
    }
}
